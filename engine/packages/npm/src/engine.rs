use crate::{catalog, evaluation, openapi};
use js_sys::{Array, BigInt, Object, Reflect, JSON};
use lemma_engine::{
    formatting, parsing::source::SourceType, Effective, Engine as Catalog, Error, SpecName,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use wasm_bindgen::prelude::*;

#[wasm_bindgen]
#[derive(Default)]
pub struct Engine {
    inner: Catalog,
    documents: catalog::DocumentOrder,
}

#[derive(Deserialize)]
struct Options {
    spec: String,
    repository: Option<String>,
    effective: Option<String>,
    rules: Option<Rules>,
    explain: Option<bool>,
    explain_levels: Option<std::num::NonZeroUsize>,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Rules {
    Single(String),
    Multiple(Vec<String>),
}

fn encode(value: &impl Serialize) -> Result<JsValue, JsValue> {
    value
        .serialize(&serde_wasm_bindgen::Serializer::json_compatible())
        .map_err(Into::into)
}

fn diagnostic(mut error: Value) -> JsValue {
    for name in [
        "related_data",
        "spec",
        "related_spec",
        "source",
        "suggestion",
        "repository",
        "registry_kind",
        "request_kind",
        "limit_name",
        "limit_value",
        "actual_value",
    ] {
        error
            .as_object_mut()
            .expect("BUG: diagnostic object")
            .entry(name)
            .or_insert(Value::Null);
    }
    encode(&error).expect("BUG: serializable diagnostic")
}

fn engine_error(error: Error) -> JsValue {
    if let Error::Multiple(errors) = error {
        return errors
            .into_iter()
            .map(engine_error)
            .collect::<Array>()
            .into();
    }
    let mut value = json!(error);
    if let Some(path) = value.get("path") {
        value["related_data"] = path.clone();
    }
    diagnostic(value)
}

fn request(message: impl std::fmt::Display, field: Option<&str>) -> JsValue {
    diagnostic(json!({
        "kind": "request", "request_kind": "invalid_request",
        "message": message.to_string(), "related_data": field,
    }))
}

fn input_error(error: anyhow::Error) -> JsValue {
    match error.downcast::<Error>() {
        Ok(error) => engine_error(error),
        Err(error) => {
            let text = error.to_string();
            match text.split_once(": ") {
                Some((path, message)) => request(message, Some(path)),
                None => request(text, None),
            }
        }
    }
}

fn batch(error: JsValue) -> JsValue {
    if Array::is_array(&error) {
        error
    } else {
        Array::of1(&error).into()
    }
}

fn repository(name: Option<&str>) -> Option<&str> {
    name.map(str::trim).filter(|s| !s.is_empty())
}

fn selected<'a>(repo: Option<&'a str>, spec: &'a str) -> SpecName<'a> {
    match repository(repo) {
        Some(name) => (name, spec).into(),
        None => spec.into(),
    }
}

fn load_error(error: catalog::LoadError) -> JsValue {
    match error {
        catalog::LoadError::Label(message) => request(message, None),
        catalog::LoadError::Engine(error) => engine_error(error),
    }
}

fn load_sources(
    engine: &mut Catalog,
    documents: &mut catalog::DocumentOrder,
    sources: JsValue,
) -> Result<(), JsValue> {
    if let Some(text) = sources.as_string() {
        return documents.load(engine, None, &text).map_err(load_error);
    }
    let pairs = if Array::is_array(&sources) {
        Array::from(&sources)
    } else if let Some(object) = sources.dyn_ref::<Object>() {
        Object::entries(object)
    } else {
        return Err(request("expected source text or labeled documents", None));
    };
    let errors = Array::new();
    for pair in pairs {
        let result = serde_wasm_bindgen::from_value::<(String, String)>(pair)
            .map_err(|e| request(e, None))
            .and_then(|(label, text)| {
                documents
                    .load(engine, Some(&label), &text)
                    .map_err(load_error)
            });
        if let Err(error) = result {
            if let Some(batch) = error.dyn_ref::<Array>() {
                for item in batch.iter() {
                    errors.push(&item);
                }
            } else {
                errors.push(&error);
            }
        }
    }
    if errors.length() == 0 {
        Ok(())
    } else {
        Err(errors.into())
    }
}

fn payload(options: &JsValue) -> Result<Value, JsValue> {
    let data = Reflect::get(options, &"data".into())?;
    if data.is_null() || data.is_undefined() {
        return Ok(json!({}));
    }
    let object = data
        .dyn_ref::<Object>()
        .filter(|_| !Array::is_array(&data))
        .ok_or_else(|| request("data must be an object", None))?;
    // Convert bigint before JSON serialization. A JavaScript number has already
    // lost the distinction between the user's decimal and a rounded double.
    let convert = |_: String, value: JsValue| -> Result<JsValue, JsValue> {
        if value.is_bigint() {
            Ok(BigInt::new(&value)?.to_string(10)?.into())
        } else if value.is_function() || value.is_symbol() {
            Err("expected a data value".into())
        } else if let Some(number) = value.as_f64() {
            Err(format!("pass as string: \"{number}\"").into())
        } else {
            Ok(value)
        }
    };
    let decimal = ScopedClosure::borrow(&convert);
    let mut fields = serde_json::Map::new();
    for key in Object::keys(object) {
        let name = key.as_string().expect("BUG: object keys are strings");
        let value = Reflect::get(object, &key)?;
        if value.is_null() || value.is_undefined() {
            continue;
        }
        let text = JSON::stringify_with_replacer(&value, decimal.as_ref()).map_err(|e| {
            request(
                e.as_string().unwrap_or_else(|| "invalid input data".into()),
                Some(&name),
            )
        })?;
        let item =
            serde_json::from_str(&String::from(text)).map_err(|e| request(e, Some(&name)))?;
        fields.insert(name, item);
    }
    Ok(Value::Object(fields))
}

impl Engine {
    fn plan(
        &self,
        repo: Option<&str>,
        spec: &str,
        effective: Option<&str>,
    ) -> Result<evaluation::Target, JsValue> {
        let instant = match effective {
            Some(date) => Effective::Literal(date),
            None => Effective::from(chrono::SubsecRound::trunc_subsecs(chrono::Utc::now(), 6)),
        };
        evaluation::Target::new(&self.inner, selected(repo, spec), instant).map_err(engine_error)
    }
}

#[wasm_bindgen]
impl Engine {
    #[wasm_bindgen(constructor)]
    pub fn new() -> Self {
        console_error_panic_hook::set_once();
        Self::default()
    }

    #[wasm_bindgen(getter)]
    pub fn version(&self) -> String {
        env!("CARGO_PKG_VERSION").into()
    }

    pub fn load(&mut self, sources: JsValue) -> Result<(), JsValue> {
        let mut next = self.inner.clone();
        let mut documents = self.documents.clone();
        load_sources(&mut next, &mut documents, sources).map_err(batch)?;
        self.documents = documents;
        self.inner = next;
        Ok(())
    }

    pub fn evaluate(&self, options: JsValue) -> Result<JsValue, JsValue> {
        let opts: Options =
            serde_wasm_bindgen::from_value(options.clone()).map_err(|e| request(e, None))?;
        let plan = self.plan(
            opts.repository.as_deref(),
            &opts.spec,
            opts.effective.as_deref(),
        )?;
        let explain = evaluation::Explain::new(opts.explain == Some(true), opts.explain_levels)
            .map_err(input_error)?;
        let data = evaluation::bind(&plan, payload(&options)?, &[]).map_err(input_error)?;
        let rules = match opts.rules {
            None => Vec::new(),
            Some(Rules::Single(rule)) => vec![rule],
            Some(Rules::Multiple(rules)) => rules,
        };
        let response = evaluation::Evaluation::run(&plan, data, &rules).map_err(input_error)?;
        encode(&response.json(explain))
    }

    pub fn run(&self, options: JsValue) -> Result<JsValue, JsValue> {
        self.evaluate(options)
    }

    /// Fetch and validate a dependency without changing the catalog.
    pub fn install(&self, name: String) -> js_sys::Promise {
        wasm_bindgen_futures::future_to_promise(async move { download(name).await.map_err(batch) })
    }

    pub fn specs(&self) -> Result<JsValue, JsValue> {
        encode(&catalog::in_document_order(&self.inner, &self.documents))
    }

    pub fn show(
        &self,
        repo: Option<String>,
        spec: &str,
        effective: Option<String>,
    ) -> Result<JsValue, JsValue> {
        let plan = self.plan(repo.as_deref(), spec, effective.as_deref())?;
        encode(&openapi::request_document(&plan))
    }

    pub fn source(
        &self,
        repo: Option<String>,
        spec: Option<String>,
        effective: Option<String>,
    ) -> Result<String, JsValue> {
        let repo = repository(repo.as_deref());
        if let Some(spec) = spec {
            let instant = match effective {
                Some(at) => lemma_engine::parsing::parser::selection_date(&at)
                    .map_err(|e| engine_error(Error::Parse(Box::new(e))))?,
                None => openapi::now(),
            };
            let source = self
                .inner
                .declaration(selected(repo, &spec), &instant)
                .map_err(engine_error)?;
            return Ok(formatting::format_spec_refs(&[&source.declaration]));
        }
        let specs: Vec<_> = match repo {
            Some(name) => self.inner.specs_in(name).map(|s| &s.declaration).collect(),
            None => self
                .inner
                .specs()
                .filter(|s| s.repository.is_none())
                .map(|s| &s.declaration)
                .collect(),
        };
        if let Some(name) = repo {
            if specs.is_empty() {
                return Err(request(format!("unknown repository {name}"), None));
            }
        }
        let source = formatting::format_spec_refs(&specs);
        Ok(match repo {
            Some(name) => format!("repo {name}\n\n{source}"),
            None => source,
        })
    }

    pub fn quality(&self) -> Result<JsValue, JsValue> {
        encode(&crate::quality::recommendations(&self.inner))
    }

    pub fn update(
        &mut self,
        repo: Option<String>,
        code: &str,
        attribute: Option<String>,
    ) -> Result<(), JsValue> {
        let label = attribute
            .as_deref()
            .ok_or_else(|| batch(request("update requires a document label", None)))?;
        if let Some(name) = repository(repo.as_deref()) {
            if !self.inner.specs_in(name).any(|s| s.location.file == label) {
                return Err(batch(request(
                    "document does not belong to this repository",
                    None,
                )));
            }
        }
        if self.documents.contains(label) {
            self.inner
                .replace(label, code)
                .map_err(engine_error)
                .map_err(batch)
        } else {
            self.documents
                .load(&mut self.inner, Some(label), code)
                .map_err(load_error)
                .map_err(batch)
        }
    }

    pub fn format(&self, code: &str, attribute: Option<String>) -> Result<String, JsValue> {
        let origin = match attribute {
            Some(label) => SourceType::from_binding_label(&label).map_err(|e| request(e, None))?,
            None => SourceType::Volatile,
        };
        formatting::format_source(code, origin).map_err(|e| engine_error(Error::Parse(Box::new(e))))
    }
}

async fn download(name: String) -> Result<JsValue, JsValue> {
    use crate::deps::{
        check_bundle, registry_id, registry_url, BundleError, REGISTRY_TIMEOUT_SECONDS,
    };
    use lemma_engine::RegistryErrorKind;
    use wasm_bindgen_futures::JsFuture;
    use web_sys::{AbortSignal, Request, RequestInit, Response};

    let failure = |kind: RegistryErrorKind, message: String| {
        diagnostic(json!({
            "kind": "registry", "repository": name.trim(), "registry_kind": kind,
            "message": message,
        }))
    };
    let network = |error: JsValue| {
        let message = error
            .dyn_ref::<js_sys::Error>()
            .map(|e| String::from(e.message()))
            .or_else(|| error.as_string())
            .unwrap_or_else(|| format!("Failed to fetch {name}"));
        failure(RegistryErrorKind::NetworkError, message)
    };
    let id = registry_id(&name).map_err(|message| failure(RegistryErrorKind::Other, message))?;
    let init = RequestInit::new();
    init.set_signal(Some(&AbortSignal::timeout_with_u32(
        REGISTRY_TIMEOUT_SECONDS * 1000,
    )));
    let request = Request::new_with_str_and_init(&registry_url(&id), &init).map_err(network)?;
    let host = js_sys::global();
    let fetch = Reflect::get(&host, &"fetch".into())
        .map_err(network)?
        .dyn_into::<js_sys::Function>()
        .map_err(network)?;
    let result = fetch.call1(&host, &request).map_err(network)?;
    let response = JsFuture::from(js_sys::Promise::resolve(&result))
        .await
        .map_err(network)?
        .dyn_into::<Response>()
        .map_err(network)?;
    if !response.ok() {
        let status = response.status();
        let kind = match status {
            404 => RegistryErrorKind::NotFound,
            401 | 403 => RegistryErrorKind::Unauthorized,
            500..=599 => RegistryErrorKind::ServerError,
            _ => RegistryErrorKind::Other,
        };
        return Err(failure(
            kind,
            format!("LemmaBase returned HTTP {status} for '{id}'"),
        ));
    }
    let body = JsFuture::from(response.text().map_err(network)?)
        .await
        .map_err(network)?;
    let source = body
        .as_string()
        .expect("BUG: Response.text resolves to a string");
    check_bundle(&id, &source).map_err(|error| match error {
        BundleError::Parse(parse) => engine_error(Error::Parse(Box::new(parse))),
        BundleError::Repository(message) => failure(RegistryErrorKind::Other, message),
    })?;
    encode(&json!({"source": source, "id": id}))
}
