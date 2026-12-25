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
use lemma_engine::{
    formatting,
    parsing::{parser::selection_date, source::SourceType, DateTimeValue},
    Engine, Error, SpecName,
};
use rustler::types::{atom, MapIterator};
use rustler::{Encoder, Env, NifResult, Resource, ResourceArc, Term, TermType};
use serde_json::{json, Value};
use std::sync::Mutex;

#[derive(Clone, Default)]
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
fn request(message: impl std::fmt::Display) -> Value {
    json!({"kind":"request","message":message.to_string()})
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

impl Workspace {
    fn load(&mut self, label: Option<&str>, code: &str) -> Result<(), Value> {
        self.documents
            .load(&mut self.engine, label, code)
            .map_err(|error| match error {
                catalog::LoadError::Label(message) => request(message),
                catalog::LoadError::Engine(error) => json!(error),
            })
    }
}

#[rustler::nif(schedule = "DirtyCpu")]
fn lemma_load<'a>(env: Env<'a>, resource: Handle, sources: Term<'a>) -> Term<'a> {
    let mut workspace = resource.0.lock().expect("BUG: engine lock poisoned");
    if let Ok(code) = sources.decode::<String>() {
        return match workspace.load(None, &code) {
            Ok(()) => atom::ok().encode(env),
            Err(error) => failure(env, json!([error])),
        };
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
    let Ok(documents) = documents else {
        return failure(env, json!([request("Expected labeled source text")]));
    };
    let mut updated = workspace.clone();
    let errors: Vec<_> = documents
        .iter()
        .filter_map(|(label, code)| updated.load(Some(label), code).err())
        .collect();
    if errors.is_empty() {
        *workspace = updated;
        atom::ok().encode(env)
    } else {
        failure(env, json!(errors))
    }
}

#[rustler::nif(schedule = "DirtyCpu")]
fn lemma_update(env: Env, resource: Handle, label: String, code: String) -> Term {
    let mut workspace = resource.0.lock().expect("BUG: engine lock poisoned");
    let change = if workspace.documents.contains(&label) {
        workspace
            .engine
            .replace(&label, &code)
            .map_err(|e| json!(e))
    } else {
        workspace.load(Some(&label), &code)
    };
    match change {
        Ok(()) => atom::ok().encode(env),
        Err(error) => failure(env, error),
    }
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

fn instant(date: Option<&str>) -> Result<DateTimeValue, Error> {
    match date {
        Some(at) => selection_date(at).map_err(|e| Error::Parse(Box::new(e))),
        None => Ok(openapi::now()),
    }
}
fn selected<'a>(repo: Option<&'a str>, spec: &'a str) -> SpecName<'a> {
    match repo {
        Some(name) => (name, spec).into(),
        None => spec.into(),
    }
}
#[rustler::nif(schedule = "DirtyCpu")]
fn lemma_show(
    env: Env,
    resource: Handle,
    repo: Option<String>,
    spec: String,
    effective: Option<String>,
) -> Term {
    let engine = resource.snapshot();
    result(
        env,
        instant(effective.as_deref())
            .and_then(|at| {
                evaluation::Target::new(&engine, selected(repo.as_deref(), &spec), &at.to_string())
            })
            .map(|p| openapi::request_document(&p)),
    )
}
#[rustler::nif(schedule = "DirtyCpu")]
fn lemma_source(
    env: Env,
    resource: Handle,
    repo: Option<String>,
    spec: Option<String>,
    effective: Option<String>,
) -> Term {
    let engine = resource.snapshot();
    if let Some(name) = spec {
        return match instant(effective.as_deref())
            .and_then(|at| engine.declaration(selected(repo.as_deref(), &name), &at))
        {
            Ok(s) => (atom::ok(), formatting::format_spec_refs(&[&s.declaration])).encode(env),
            Err(e) => failure(env, json!(e)),
        };
    }
    let specs: Vec<_> = match repo.as_deref() {
        Some(name) => engine.specs_in(name).map(|s| &s.declaration).collect(),
        None => engine
            .specs()
            .filter(|s| s.repository.is_none())
            .map(|s| &s.declaration)
            .collect(),
    };
    let source = formatting::format_spec_refs(&specs);
    match repo {
        Some(name) if specs.is_empty() => {
            failure(env, request(format!("unknown repository {name}")))
        }
        Some(name) => (atom::ok(), format!("repo {name}\n\n{source}")).encode(env),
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
        instant(effective.as_deref()).and_then(|at| {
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

fn optional_string(term: Term) -> Result<Option<String>, rustler::Error> {
    if term.as_c_arg() == atom::nil().as_c_arg() {
        return Ok(None);
    }
    Ok(Some(
        term.decode::<String>()
            .map_err(|_| rustler::Error::BadArg)?,
    ))
}

fn decode_evaluate_target(
    term: Term,
) -> Result<(Option<String>, String, Option<String>), rustler::Error> {
    let iter = MapIterator::new(term).ok_or(rustler::Error::BadArg)?;
    let mut repository = None;
    let mut spec = None;
    let mut effective = None;
    for (key, value) in iter {
        let key_str = map_key_string(key)?;
        match key_str.as_str() {
            "repo" | "repository" => repository = optional_string(value)?,
            "spec" => {
                spec = Some(
                    value
                        .decode::<String>()
                        .map_err(|_| rustler::Error::BadArg)?,
                )
            }
            "effective" => effective = optional_string(value)?,
            other => {
                return Err(rustler::Error::RaiseTerm(Box::new(format!(
                    "unknown evaluate target key: '{other}'"
                ))));
            }
        }
    }
    let spec = spec.ok_or(rustler::Error::RaiseTerm(Box::new(
        "evaluate target must include :spec".to_string(),
    )))?;
    Ok((repository, spec, effective))
}

struct EvaluateOptions<'a> {
    data: Option<Term<'a>>,
    rules: Option<Vec<String>>,
    explain: evaluation::Explain,
}

fn decode_evaluate_options(term: Term) -> Result<EvaluateOptions, rustler::Error> {
    if term.as_c_arg() == atom::nil().as_c_arg() {
        return Ok(EvaluateOptions {
            data: None,
            rules: None,
            explain: evaluation::Explain::Nothing,
        });
    }
    let iter = MapIterator::new(term).ok_or(rustler::Error::BadArg)?;
    let mut data = None;
    let mut rules = None;
    let mut explain = false;
    let mut levels = None;
    for (key, value) in iter {
        let key_str = map_key_string(key)?;
        match key_str.as_str() {
            "data" => data = Some(value),
            "rules" => {
                if value.as_c_arg() == atom::nil().as_c_arg() {
                    rules = None;
                } else {
                    rules = Some(
                        value
                            .decode::<Vec<String>>()
                            .map_err(|_| rustler::Error::BadArg)?,
                    );
                }
            }
            "explain" => explain = value.decode::<bool>().map_err(|_| rustler::Error::BadArg)?,
            "explain_levels" => {
                let number = value
                    .decode::<Option<usize>>()
                    .map_err(|_| rustler::Error::BadArg)?;
                levels = number
                    .map(|number| std::num::NonZeroUsize::new(number).ok_or(rustler::Error::BadArg))
                    .transpose()?;
            }
            other => {
                return Err(rustler::Error::RaiseTerm(Box::new(format!(
                    "unknown evaluate options key: '{other}'"
                ))));
            }
        }
    }
    Ok(EvaluateOptions {
        data,
        rules,
        explain: evaluation::Explain::new(explain, levels).map_err(|_| rustler::Error::BadArg)?,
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
        Err(ToolError::NotFound(message)) => Ok((
            atom::error(),
            rustler::Atom::from_str(env, "not_found")?,
            message,
        )
            .encode(env)),
        Err(ToolError::Diagnostics(message)) => Ok((
            atom::error(),
            rustler::Atom::from_str(env, "diagnostics")?,
            message,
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

fn input_error(path: &str, message: impl std::fmt::Display) -> Value {
    json!({"kind":"request","path":path,"message":message.to_string()})
}

fn payload(data: Term) -> Result<Value, Value> {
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
                            .map_err(|_| input_error(&path, "Expected a string or atom key"))?;
                        if fields.insert(name.clone(), value).is_some() {
                            return Err(input_error(&path, format!("Duplicate data key '{name}'")));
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
                        .map_err(|_| input_error(&path, "Expected a list"))?;
                    work.push(Visit::List(list.len()));
                    for (index, item) in list.into_iter().enumerate().rev() {
                        let key = format!("{path}.{}", index + 1);
                        if item.as_c_arg() == atom::nil().as_c_arg() {
                            return Err(input_error(&key, "Expected a list item, got nil"));
                        }
                        work.push(Visit::Input(item, key, depth + 1));
                    }
                    continue;
                }
                TermType::Atom if term.as_c_arg() == atom::nil().as_c_arg() => Value::Null,
                TermType::Atom => Value::Bool(
                    term.decode()
                        .map_err(|_| input_error(&path, "Expected a boolean atom"))?,
                ),
                TermType::Integer => Value::String(
                    term.decode::<rustler::BigInt>()
                        .expect("BUG: expected integer")
                        .to_string(),
                ),
                TermType::Binary => Value::String(
                    term.decode()
                        .map_err(|_| input_error(&path, "Expected UTF-8 data"))?,
                ),
                TermType::Float => {
                    return Err(input_error(
                        &path,
                        "Pass an exact decimal string instead of a float",
                    ))
                }
                _ => {
                    return Err(input_error(
                        &path,
                        "Expected a string, integer, boolean, list or map",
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
    let Ok((repo, spec, effective)) = decode_evaluate_target(target) else {
        return failure(env, request("Invalid evaluation target"));
    };
    let Ok(opts) = decode_evaluate_options(options) else {
        return failure(env, request("Invalid evaluation options"));
    };
    let engine = resource.snapshot();
    let plan = match instant(effective.as_deref()).and_then(|at| {
        evaluation::Target::new(&engine, selected(repo.as_deref(), &spec), &at.to_string())
    }) {
        Ok(plan) => plan,
        Err(error) => return failure(env, json!(error)),
    };
    let data = match opts.data.map(payload).transpose() {
        Ok(Some(data)) => data,
        Ok(None) => json!({}),
        Err(error) => return failure(env, error),
    };
    match evaluation::bind(&plan, data, &[]).and_then(|data| {
        evaluation::Evaluation::run(&plan, data, opts.rules.as_deref().unwrap_or_default())
    }) {
        Ok(response) => result(env, Ok(response.json(opts.explain))),
        Err(error) => failure(
            env,
            match error.downcast::<Error>() {
                Ok(error) => json!(error),
                Err(error) => {
                    let text = error.to_string();
                    match text.split_once(": ") {
                        Some((path, message)) => input_error(path, message),
                        None => request(text),
                    }
                }
            },
        ),
    }
}
