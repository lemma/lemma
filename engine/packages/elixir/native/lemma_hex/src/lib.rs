mod install;

use lemma_cli::{
    catalog, evaluation,
    mcp::{
        self,
        error::{ResourceError, ToolError},
        quality, tools,
    },
    openapi,
};
use lemma_engine::{formatting, parsing::source::SourceType, Engine, Error, SpecName};
use rustler::types::{atom, MapIterator};
use rustler::{Encoder, Env, NifResult, Resource, ResourceArc, Term, TermType};
use serde_json::{json, Value};
use std::sync::Mutex;

#[derive(Default)]
struct Workspace {
    engine: Engine,
    documents: catalog::DocumentOrder,
}

pub struct LemmaEngineResource(Mutex<Workspace>);
impl Resource for LemmaEngineResource {}
type Handle = ResourceArc<LemmaEngineResource>;

fn load(env: Env, _: Term) -> bool {
    env.register::<LemmaEngineResource>().is_ok()
}
rustler::init!("Elixir.Lemma.Native", load = load);

impl LemmaEngineResource {
    fn snapshot(&self) -> Engine {
        self.0
            .lock()
            .expect("BUG: engine lock poisoned")
            .engine
            .clone()
    }
}

fn failure(env: Env, error: Value) -> Term {
    (atom::error(), error.to_string()).encode(env)
}
fn result(env: Env, output: Result<Value, Error>) -> Term {
    match output {
        Ok(value) => (atom::ok(), value.to_string()).encode(env),
        Err(error) => failure(env, json!(error)),
    }
}
#[rustler::nif]
fn lemma_version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}

#[rustler::nif]
fn lemma_new() -> (rustler::Atom, Handle) {
    (
        atom::ok(),
        ResourceArc::new(LemmaEngineResource(Mutex::new(Workspace::default()))),
    )
}

#[rustler::nif(schedule = "DirtyCpu")]
fn lemma_load<'a>(env: Env<'a>, resource: Handle, sources: Term<'a>) -> Term<'a> {
    let mut workspace = resource.0.lock().expect("BUG: engine lock poisoned");
    let Workspace {
        engine,
        documents: order,
    } = &mut *workspace;
    if let Ok(code) = sources.decode::<String>() {
        return change_result(env, order.load(engine, None, &code));
    }
    let documents = if let Some(iter) = MapIterator::new(sources) {
        let pairs: NifResult<Vec<_>> = iter
            .map(|(key, value)| Ok((map_key_string(key)?, value.decode::<String>()?)))
            .collect();
        pairs.map(|mut docs| {
            docs.sort();
            docs
        })
    } else {
        sources.decode::<Vec<(String, String)>>()
    };
    let change = documents
        .map_err(|_| evaluation::invalid_option("sources"))
        .and_then(|sources| order.load_many(engine, sources));
    change_result(env, change)
}

fn change_result(env: Env, change: Result<(), Error>) -> Term {
    match change {
        Ok(()) => atom::ok().encode(env),
        Err(error) => failure(env, json!(error)),
    }
}

#[rustler::nif(schedule = "DirtyCpu")]
fn lemma_update(env: Env, resource: Handle, label: String, code: String) -> Term {
    let mut workspace = resource.0.lock().expect("BUG: engine lock poisoned");
    let Workspace { engine, documents } = &mut *workspace;
    let change = if documents.contains(&label) {
        engine.replace(&label, &code)
    } else {
        documents.load(engine, Some(&label), &code)
    };
    change_result(env, change)
}

#[rustler::nif(schedule = "DirtyCpu")]
fn lemma_remove(env: Env, resource: Handle, label: String) -> Term {
    let mut workspace = resource.0.lock().expect("BUG: engine lock poisoned");
    match workspace.engine.remove(&label) {
        Ok(()) => {
            workspace.documents.remove(&label);
            atom::ok().encode(env)
        }
        Err(error) => failure(env, json!(error)),
    }
}

#[rustler::nif(schedule = "DirtyCpu")]
fn lemma_specs(env: Env, resource: Handle) -> Term {
    let workspace = resource.0.lock().expect("BUG: engine lock poisoned");
    result(
        env,
        Ok(json!(catalog::in_document_order(
            &workspace.engine,
            &workspace.documents
        ))),
    )
}
#[rustler::nif(schedule = "DirtyCpu")]
fn lemma_quality(env: Env, resource: Handle) -> Term {
    result(
        env,
        Ok(json!(quality::recommendations(&resource.snapshot()))),
    )
}

fn selected<'a>(book: Option<&'a str>, spec: &'a str) -> SpecName<'a> {
    match book {
        Some(name) => (name, spec).into(),
        None => spec.into(),
    }
}
#[rustler::nif(schedule = "DirtyCpu")]
fn lemma_show(
    env: Env,
    resource: Handle,
    book: Option<String>,
    spec: String,
    effective: Option<String>,
) -> Term {
    let engine = resource.snapshot();
    result(
        env,
        evaluation::effective_date(effective.as_deref())
            .and_then(|at| {
                evaluation::Target::new(&engine, selected(book.as_deref(), &spec), &at.to_string())
            })
            .map(|p| openapi::request_document(&p)),
    )
}
#[rustler::nif(schedule = "DirtyCpu")]
fn lemma_source(
    env: Env,
    resource: Handle,
    book: Option<String>,
    spec: Option<String>,
    effective: Option<String>,
) -> Term {
    let engine = resource.snapshot();
    if let Some(name) = spec {
        return match evaluation::effective_date(effective.as_deref())
            .and_then(|at| engine.declaration(selected(book.as_deref(), &name), &at))
        {
            Ok(s) => (atom::ok(), formatting::format_spec_refs(&[&s.declaration])).encode(env),
            Err(e) => failure(env, json!(e)),
        };
    }
    let specs: Vec<_> = match book.as_deref() {
        Some(name) => engine.specs_in(name).map(|s| &s.declaration).collect(),
        None => engine
            .specs()
            .filter(|s| s.book.is_none())
            .map(|s| &s.declaration)
            .collect(),
    };
    let source = formatting::format_spec_refs(&specs);
    match book {
        Some(name) if specs.is_empty() => failure(env, json!(evaluation::unknown_book(&name))),
        Some(name) => (atom::ok(), format!("book {name}\n\n{source}")).encode(env),
        None => (atom::ok(), source).encode(env),
    }
}
#[rustler::nif(schedule = "DirtyCpu")]
fn lemma_format(env: Env, code: String) -> Term {
    match formatting::format_source(&code, SourceType::Volatile) {
        Ok(text) => (atom::ok(), text).encode(env),
        Err(e) => failure(env, json!(Error::Parse(Box::new(e)))),
    }
}
#[rustler::nif(schedule = "DirtyCpu")]
fn lemma_generate_openapi(
    env: Env,
    resource: Handle,
    explain: bool,
    effective: Option<String>,
) -> Term {
    result(
        env,
        evaluation::effective_date(effective.as_deref()).and_then(|at| {
            openapi::try_generate_openapi_effective(&resource.snapshot(), explain, &at)
        }),
    )
}
#[rustler::nif(schedule = "DirtyCpu")]
fn lemma_temporal_api_sources(env: Env, resource: Handle) -> Term {
    let rows: Vec<_> = openapi::temporal_api_sources(&resource.snapshot())
        .into_iter()
        .map(|s| json!({"title":s.title,"slug":s.slug}))
        .collect();
    result(env, Ok(json!(rows)))
}
fn map_key_string(term: Term) -> Result<String, rustler::Error> {
    if let Ok(s) = term.atom_to_string() {
        return Ok(s);
    }
    term.decode::<String>().map_err(|_| rustler::Error::BadArg)
}

fn decode_evaluate_target(term: Term) -> Result<(Option<String>, String, Option<String>), Error> {
    let iter = MapIterator::new(term).ok_or_else(|| evaluation::invalid_option("spec"))?;
    let mut book = None;
    let mut spec = None;
    let mut effective = None;
    for (key, value) in iter {
        let field = map_key_string(key)
            .map_err(|_| Error::invalid_argument("Expected a field name.", None))?;
        let decoded = || {
            value
                .decode::<Option<String>>()
                .map_err(|_| evaluation::invalid_option(&field))
        };
        match field.as_str() {
            "spec" => spec = decoded()?,
            "book" => book = decoded()?,
            "effective" => effective = decoded()?,
            _ => {
                return Err(Error::invalid_argument(
                    "Unknown evaluation option.",
                    Some(&field),
                ))
            }
        }
    }
    let spec = spec
        .filter(|name| !name.trim().is_empty())
        .ok_or_else(|| evaluation::invalid_option("spec"))?;
    Ok((book, spec, effective))
}

struct EvaluateOptions<'a> {
    data: Option<Term<'a>>,
    rules: Vec<String>,
    explain: evaluation::Explain,
}

fn decode_evaluate_options(term: Term) -> Result<EvaluateOptions, Error> {
    let mut data = None;
    let mut rules = None;
    let mut explain = false;
    let mut levels = None;
    if term.as_c_arg() != atom::nil().as_c_arg() {
        let iter = MapIterator::new(term)
            .ok_or_else(|| Error::invalid_argument("Expected evaluation options.", None))?;
        for (key, value) in iter {
            let field = map_key_string(key)
                .map_err(|_| Error::invalid_argument("Expected a field name.", None))?;
            let invalid = |_| evaluation::invalid_option(&field);
            match field.as_str() {
                "data" => data = value.decode::<Option<Term>>().map_err(invalid)?,
                "rules" => {
                    rules = if let Ok(name) = value.decode::<String>() {
                        Some(vec![name])
                    } else {
                        value.decode().map_err(invalid)?
                    }
                }
                "explain" => {
                    explain = value
                        .decode::<Option<bool>>()
                        .map_err(invalid)?
                        .unwrap_or(false)
                }
                "explain_levels" => levels = value.decode().map_err(invalid)?,
                _ => {
                    return Err(Error::invalid_argument(
                        "Unknown evaluation option.",
                        Some(&field),
                    ))
                }
            }
        }
    }
    Ok(EvaluateOptions {
        data,
        rules: evaluation::selected_rules(rules)?,
        explain: evaluation::Explain::from_options(explain, levels)?,
    })
}

fn mcp_args(json: &str) -> Result<serde_json::Value, rustler::Error> {
    serde_json::from_str(json).map_err(|error| {
        rustler::Error::RaiseTerm(Box::new(format!("mcp args must be JSON: {error}")))
    })
}

fn mcp_tool_result<'a>(env: Env<'a>, result: Result<String, ToolError>) -> NifResult<Term<'a>> {
    match result {
        Ok(text) => Ok((atom::ok(), text).encode(env)),
        Err(ToolError::InvalidArguments(message)) => Ok((
            atom::error(),
            rustler::Atom::from_str(env, "invalid_arguments")?,
            message,
        )
            .encode(env)),
        Err(ToolError::Diagnostics { report, .. }) => Ok((
            atom::error(),
            rustler::Atom::from_str(env, "diagnostics")?,
            serde_json::to_string(&report.diagnostics)
                .expect("BUG: MCP diagnostics must serialize"),
        )
            .encode(env)),
    }
}

#[rustler::nif]
fn mcp_list_tools<'a>(env: Env<'a>) -> NifResult<Term<'a>> {
    let json = serde_json::to_string(&mcp::catalog::list_tools())
        .unwrap_or_else(|error| panic!("BUG: MCP tool catalog must serialize: {error}"));
    Ok((atom::ok(), json).encode(env))
}

#[rustler::nif]
fn mcp_list_resources<'a>(env: Env<'a>) -> NifResult<Term<'a>> {
    let json = serde_json::to_string(&mcp::catalog::list_resources())
        .unwrap_or_else(|error| panic!("BUG: MCP resource catalog must serialize: {error}"));
    Ok((atom::ok(), json).encode(env))
}

#[rustler::nif]
fn mcp_read_resource<'a>(env: Env<'a>, uri: String) -> NifResult<Term<'a>> {
    match mcp::catalog::read_resource(&uri) {
        Ok(text) => Ok((atom::ok(), text).encode(env)),
        Err(ResourceError::UnknownUri(message)) => Ok((
            atom::error(),
            rustler::Atom::from_str(env, "unknown_uri")?,
            message,
        )
            .encode(env)),
    }
}

fn mcp_run_impl<'a>(
    env: Env<'a>,
    resource: ResourceArc<LemmaEngineResource>,
    args_json: String,
) -> NifResult<Term<'a>> {
    let args = mcp_args(&args_json)?;
    let engine = resource.snapshot();
    mcp_tool_result(env, tools::evaluate(&engine, &args))
}

#[rustler::nif(schedule = "DirtyCpu")]
fn mcp_run<'a>(
    env: Env<'a>,
    resource: ResourceArc<LemmaEngineResource>,
    args_json: String,
) -> NifResult<Term<'a>> {
    mcp_run_impl(env, resource, args_json)
}

#[rustler::nif(schedule = "DirtyCpu")]
fn mcp_evaluate<'a>(
    env: Env<'a>,
    resource: ResourceArc<LemmaEngineResource>,
    args_json: String,
) -> NifResult<Term<'a>> {
    mcp_run_impl(env, resource, args_json)
}

#[rustler::nif(schedule = "DirtyCpu")]
fn mcp_specs<'a>(
    env: Env<'a>,
    resource: ResourceArc<LemmaEngineResource>,
    args_json: String,
) -> NifResult<Term<'a>> {
    let args = mcp_args(&args_json)?;
    let engine = resource.snapshot();
    mcp_tool_result(env, tools::specs(&engine, &args))
}

#[rustler::nif(schedule = "DirtyCpu")]
fn mcp_show<'a>(
    env: Env<'a>,
    resource: ResourceArc<LemmaEngineResource>,
    args_json: String,
) -> NifResult<Term<'a>> {
    let args = mcp_args(&args_json)?;
    let engine = resource.snapshot();
    mcp_tool_result(env, tools::show(&engine, &args))
}

#[rustler::nif(schedule = "DirtyCpu")]
fn mcp_source<'a>(
    env: Env<'a>,
    resource: ResourceArc<LemmaEngineResource>,
    args_json: String,
) -> NifResult<Term<'a>> {
    let args = mcp_args(&args_json)?;
    let engine = resource.snapshot();
    mcp_tool_result(env, tools::source(&engine, &args))
}

#[rustler::nif(schedule = "DirtyCpu")]
fn mcp_check<'a>(env: Env<'a>, args_json: String) -> NifResult<Term<'a>> {
    let args = mcp_args(&args_json)?;
    mcp_tool_result(env, tools::check(&args))
}

#[rustler::nif]
fn mcp_guide<'a>(env: Env<'a>, args_json: String) -> NifResult<Term<'a>> {
    let args = mcp_args(&args_json)?;
    mcp_tool_result(env, tools::guide(&args))
}

fn input_error(path: &str, message: impl std::fmt::Display) -> Error {
    Error::invalid_argument(message, Some(path))
}

fn payload(data: Term) -> Result<Value, Error> {
    if data.get_type() != TermType::Map {
        return Err(evaluation::invalid_option("data"));
    }
    enum Visit<'a> {
        Input(Term<'a>, String, usize),
        List(usize),
        Map(Vec<String>),
    }
    let mut work = vec![Visit::Input(data, String::new(), 0)];
    let mut values = Vec::<Value>::new();
    while let Some(step) = work.pop() {
        let value = match step {
            Visit::List(len) => Value::Array(values.split_off(values.len() - len)),
            Visit::Map(names) => {
                let items = values.split_off(values.len() - names.len());
                Value::Object(names.into_iter().zip(items).collect())
            }
            // Bound nesting before constructing recursively owned JSON containers.
            Visit::Input(_, path, 128) => {
                return Err(input_error(
                    path.split('.').next().expect("BUG: missing field"),
                    "Data exceeds JSON nesting depth",
                ))
            }
            Visit::Input(term, path, depth) => match term.get_type() {
                TermType::Map => {
                    let mut fields = std::collections::BTreeMap::new();
                    for (key, value) in MapIterator::new(term).expect("BUG: map must be iterable") {
                        let name = map_key_string(key)
                            .map_err(|_| input_error(&path, "Expected a string or atom key."))?;
                        if fields.insert(name.clone(), value).is_some() {
                            return Err(evaluation::duplicate_input(&if path.is_empty() {
                                name
                            } else {
                                format!("{path}.{name}")
                            }));
                        }
                    }
                    work.push(Visit::Map(fields.keys().cloned().collect()));
                    for (key, value) in fields.into_iter().rev() {
                        let field = if path.is_empty() {
                            key
                        } else {
                            format!("{path}.{key}")
                        };
                        work.push(Visit::Input(value, field, depth + 1));
                    }
                    continue;
                }
                TermType::List => {
                    let list = term
                        .decode::<Vec<Term>>()
                        .map_err(|_| input_error(&path, "Expected a list."))?;
                    work.push(Visit::List(list.len()));
                    for (index, item) in list.into_iter().enumerate().rev() {
                        let key = format!("{path}.{}", index + 1);
                        work.push(Visit::Input(item, key, depth + 1));
                    }
                    continue;
                }
                TermType::Atom if term.as_c_arg() == atom::nil().as_c_arg() => Value::Null,
                TermType::Atom => Value::Bool(
                    term.decode()
                        .map_err(|_| input_error(&path, "Expected a boolean atom."))?,
                ),
                TermType::Integer => Value::String(
                    term.decode::<rustler::BigInt>()
                        .expect("BUG: expected integer")
                        .to_string(),
                ),
                TermType::Binary => Value::String(
                    term.decode()
                        .map_err(|_| input_error(&path, "Expected UTF-8 data."))?,
                ),
                TermType::Float => return Err(input_error(&path, evaluation::DECIMAL_INPUT)),
                _ => {
                    return Err(input_error(
                        &path,
                        "Expected a string, integer, boolean, list or map.",
                    ))
                }
            },
        };
        values.push(value);
    }
    Ok(values.pop().expect("BUG: input must produce a value"))
}

#[rustler::nif(schedule = "DirtyCpu")]
fn lemma_run<'a>(env: Env<'a>, resource: Handle, target: Term<'a>, options: Term<'a>) -> Term<'a> {
    let run = || -> Result<Value, Error> {
        let (book, spec, effective) = decode_evaluate_target(target)?;
        let opts = decode_evaluate_options(options)?;
        let engine = resource.snapshot();
        let at = evaluation::effective_date(effective.as_deref())?;
        let plan =
            evaluation::Target::new(&engine, selected(book.as_deref(), &spec), &at.to_string())?;
        let data = opts
            .data
            .map(payload)
            .transpose()?
            .unwrap_or_else(|| json!({}));
        let inputs = evaluation::bind(&plan, data, &[]).map_err(evaluation::request_error)?;
        let response = evaluation::Evaluation::run(&plan, inputs, &opts.rules)
            .map_err(evaluation::request_error)?;
        Ok(response.json(opts.explain))
    };
    result(env, run())
}
