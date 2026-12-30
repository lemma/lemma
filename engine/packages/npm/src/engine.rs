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

fn diagnostic(error: Error) -> JsValue {
    encode(&error).expect("BUG: serializable diagnostic")
}

fn request(message: impl std::fmt::Display, field: Option<&str>) -> JsValue {
    diagnostic(Error::invalid_argument(message, field))
}

fn input_error(error: anyhow::Error) -> JsValue {
    diagnostic(evaluation::request_error(error))
}

fn option<T: serde::de::DeserializeOwned>(options: &JsValue, field: &str) -> Result<T, JsValue> {
    let value = Reflect::get(options, &field.into())
        .map_err(|_| diagnostic(evaluation::invalid_option(field)))?;
    serde_wasm_bindgen::from_value(value).map_err(|_| diagnostic(evaluation::invalid_option(field)))
}

fn named_book(name: Option<&str>) -> Option<&str> {
    name.map(str::trim).filter(|s| !s.is_empty())
}

fn selected<'a>(book: Option<&'a str>, spec: &'a str) -> SpecName<'a> {
    match named_book(book) {
        Some(name) => (name, spec).into(),
        None => spec.into(),
    }
}

fn payload(options: &JsValue) -> Result<Value, JsValue> {
    let data = Reflect::get(options, &"data".into())
        .map_err(|_| diagnostic(evaluation::invalid_option("data")))?;
    if data.is_null() || data.is_undefined() {
        return Ok(json!({}));
    }
    let object = data
        .dyn_ref::<Object>()
        .filter(|_| !Array::is_array(&data))
        .ok_or_else(|| diagnostic(evaluation::invalid_option("data")))?;
    // Convert bigint before JSON serialization. A JavaScript number has already
    // lost the distinction between the user's decimal and a rounded double.
    let convert = |_: String, value: JsValue| -> Result<JsValue, JsValue> {
        if value.is_bigint() {
            Ok(BigInt::new(&value)?.to_string(10)?.into())
        } else if value.is_function() || value.is_symbol() {
            Err("Expected a data value.".into())
        } else if value.as_f64().is_some_and(|number| !number.is_finite()) {
            Err(evaluation::DECIMAL_INPUT.into())
        } else {
            Ok(value)
        }
    };
    let decimal = ScopedClosure::borrow(&convert);
    let mut fields = serde_json::Map::new();
    for key in Object::keys(object) {
        let name = key.as_string().expect("BUG: object keys are strings");
        let value = Reflect::get(object, &key)
            .map_err(|_| request("Could not read the input value.", Some(&name)))?;
        if value.is_null() || value.is_undefined() {
            continue;
        }
        let text = JSON::stringify_with_replacer(&value, decimal.as_ref()).map_err(|e| {
            request(
                e.as_string()
                    .unwrap_or_else(|| "Could not read the input data.".into()),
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
        book: Option<&str>,
        spec: &str,
        effective: Option<&str>,
    ) -> Result<evaluation::Target, JsValue> {
        let instant = match effective {
            Some(date) => Effective::Literal(date),
            None => Effective::from(crate::evaluation::now()),
        };
        evaluation::Target::new(&self.inner, selected(book, spec), instant).map_err(diagnostic)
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
        if let Some(code) = sources.as_string() {
            return self
                .documents
                .load(&mut self.inner, None, &code)
                .map_err(diagnostic);
        }
        let pairs = if Array::is_array(&sources) {
            sources
        } else if let Some(object) = sources.dyn_ref::<Object>() {
            Object::entries(object).into()
        } else {
            return Err(diagnostic(evaluation::invalid_option("sources")));
        };
        let pairs = serde_wasm_bindgen::from_value(pairs)
            .map_err(|_| diagnostic(evaluation::invalid_option("sources")))?;
        self.documents
            .load_many(&mut self.inner, pairs)
            .map_err(diagnostic)
    }

    pub fn evaluate(&self, options: JsValue) -> Result<JsValue, JsValue> {
        let spec: String = option(&options, "spec")?;
        if spec.trim().is_empty() {
            return Err(diagnostic(evaluation::invalid_option("spec")));
        }
        let book: Option<String> = option(&options, "book")?;
        let effective: Option<String> = option(&options, "effective")?;
        for key in Object::keys(options.unchecked_ref::<Object>()) {
            let field = key.as_string().expect("BUG: object keys are strings");
            if !matches!(
                field.as_str(),
                "spec" | "book" | "effective" | "rules" | "data" | "explain" | "explain_levels"
            ) {
                return Err(diagnostic(Error::invalid_argument(
                    "Unknown evaluation option.",
                    Some(&field),
                )));
            }
        }
        let explain = evaluation::Explain::from_options(
            option::<Option<bool>>(&options, "explain")?.unwrap_or(false),
            option(&options, "explain_levels")?,
        )
        .map_err(diagnostic)?;
        let rules =
            evaluation::selected_rules(option::<Option<Rules>>(&options, "rules")?.map(|rules| {
                match rules {
                    Rules::Single(rule) => vec![rule],
                    Rules::Multiple(rules) => rules,
                }
            }))
            .map_err(diagnostic)?;
        let plan = self.plan(book.as_deref(), &spec, effective.as_deref())?;
        let data = evaluation::bind(&plan, payload(&options)?, &[]).map_err(input_error)?;
        let response = evaluation::Evaluation::run(&plan, data, &rules).map_err(input_error)?;
        encode(&response.json(explain))
    }

    pub fn run(&self, options: JsValue) -> Result<JsValue, JsValue> {
        self.evaluate(options)
    }

    /// Fetch and validate a dependency without changing the catalog.
    pub fn install(&self, name: String) -> js_sys::Promise {
        wasm_bindgen_futures::future_to_promise(async move { download(name).await })
    }

    pub fn specs(&self) -> Result<JsValue, JsValue> {
        encode(&catalog::in_document_order(&self.inner, &self.documents))
    }

    pub fn show(
        &self,
        book: Option<String>,
        spec: &str,
        effective: Option<String>,
    ) -> Result<JsValue, JsValue> {
        let plan = self.plan(book.as_deref(), spec, effective.as_deref())?;
        encode(&openapi::request_document(&plan))
    }

    pub fn source(
        &self,
        book: Option<String>,
        spec: Option<String>,
        effective: Option<String>,
    ) -> Result<String, JsValue> {
        let book = named_book(book.as_deref());
        if let Some(spec) = spec {
            let instant = evaluation::effective_date(effective.as_deref()).map_err(diagnostic)?;
            let source = self
                .inner
                .declaration(selected(book, &spec), &instant)
                .map_err(diagnostic)?;
            return Ok(formatting::format_spec_refs(&[&source.declaration]));
        }
        let specs: Vec<_> = match book {
            Some(name) => self.inner.specs_in(name).map(|s| &s.declaration).collect(),
            None => self
                .inner
                .specs()
                .filter(|s| s.book.is_none())
                .map(|s| &s.declaration)
                .collect(),
        };
        if let Some(name) = book {
            if specs.is_empty() {
                return Err(diagnostic(evaluation::unknown_book(name)));
            }
        }
        let source = formatting::format_spec_refs(&specs);
        Ok(match book {
            Some(name) => format!("book {name}\n\n{source}"),
            None => source,
        })
    }

    pub fn quality(&self) -> Result<JsValue, JsValue> {
        encode(&crate::quality::recommendations(&self.inner))
    }

    pub fn update(
        &mut self,
        book: Option<String>,
        code: &str,
        attribute: Option<String>,
    ) -> Result<(), JsValue> {
        let label = attribute
            .as_deref()
            .ok_or_else(|| request("Expected a document label.", Some("attribute")))?;
        if let Some(name) = named_book(book.as_deref()) {
            if !self.inner.specs_in(name).any(|s| s.location.file == label) {
                return Err(request(
                    "The document does not belong to this book.",
                    Some("book"),
                ));
            }
        }
        if self.documents.contains(label) {
            self.inner.replace(label, code).map_err(diagnostic)
        } else {
            self.documents
                .load(&mut self.inner, Some(label), code)
                .map_err(diagnostic)
        }
    }

    pub fn format(&self, code: &str, attribute: Option<String>) -> Result<String, JsValue> {
        let origin = match attribute {
            Some(label) => {
                SourceType::from_binding_label(&label).map_err(|e| request(e, Some("attribute")))?
            }
            None => SourceType::Volatile,
        };
        formatting::format_source(code, origin).map_err(|e| diagnostic(Error::Parse(Box::new(e))))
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
        encode(&[lemma_engine::Diagnostic::registry(
            name.trim(),
            kind,
            message,
            None,
        )])
        .expect("BUG: registry diagnostic must serialize")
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
        BundleError::Parse(parse) => diagnostic(Error::Parse(Box::new(parse))),
        BundleError::Book(message) => failure(RegistryErrorKind::Other, message),
    })?;
    encode(&json!({"source": source, "id": id}))
}
