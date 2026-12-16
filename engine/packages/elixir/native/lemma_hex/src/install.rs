use super::{failure, LemmaEngineResource};
use lemma_cli::deps::{check_bundle, registry_id, registry_url, BundleError};
use lemma_engine::{Error, RegistryErrorKind};
use rustler::types::atom;
use rustler::{Atom, Binary, Encoder, Env, NifResult, ResourceArc, Term};
use serde_json::{json, Value};

rustler::atoms! { fetch, finished }

fn registry_error(name: &str, kind: RegistryErrorKind, message: String) -> Value {
    json!({"kind":"registry","registry_kind":kind,"repository":name.trim(),"message":message})
}

fn repository_id(name: &str) -> Result<String, Value> {
    registry_id(name).map_err(|message| registry_error(name, RegistryErrorKind::Other, message))
}

fn bundle(id: &str, status: u16, body: &[u8]) -> Result<Value, Value> {
    if !(200..300).contains(&status) {
        let kind = match status {
            404 => RegistryErrorKind::NotFound,
            401 | 403 => RegistryErrorKind::Unauthorized,
            500..=599 => RegistryErrorKind::ServerError,
            _ => RegistryErrorKind::Other,
        };
        return Err(registry_error(
            id,
            kind,
            format!("LemmaBase returned HTTP {status} for '{id}'"),
        ));
    }
    let source = std::str::from_utf8(body).map_err(|_| {
        registry_error(
            id,
            RegistryErrorKind::NetworkError,
            "response body is not valid UTF-8".into(),
        )
    })?;
    check_bundle(id, source).map_err(|error| match error {
        BundleError::Parse(parse) => json!(Error::Parse(Box::new(parse))),
        BundleError::Repository(message) => registry_error(id, RegistryErrorKind::Other, message),
    })?;
    Ok(json!({"id":id,"source":source}))
}

fn finish(env: Env<'_>, result: Result<Value, Value>) -> Term<'_> {
    let encoded = match result {
        Ok(value) => (atom::ok(), value.to_string()).encode(env),
        Err(error) => failure(env, json!([error])),
    };
    (finished(), encoded).encode(env)
}

#[rustler::nif]
pub fn lemma_install_start<'a>(
    env: Env<'a>,
    engine: ResourceArc<LemmaEngineResource>,
    repository: String,
) -> Term<'a> {
    drop(engine);
    match repository_id(&repository) {
        Ok(id) => {
            let headers = Vec::<(String, String)>::new();
            (fetch(), registry_url(&id), headers, id).encode(env)
        }
        Err(error) => finish(env, Err(error)),
    }
}

type FetchReply<'a> = (Atom, u16, Vec<(String, String)>, Binary<'a>);

#[rustler::nif(schedule = "DirtyCpu")]
pub fn lemma_install_respond<'a>(
    env: Env<'a>,
    repository: String,
    response: Term<'a>,
) -> NifResult<Term<'a>> {
    let result = match repository_id(&repository) {
        Err(error) => Err(error),
        Ok(id) => match response.decode::<FetchReply>() {
            Ok((tag, status, _, body)) if tag == atom::ok() => bundle(&id, status, body.as_slice()),
            _ => {
                let (tag, message) = response.decode::<(Atom, String)>()?;
                if tag != atom::error() {
                    return Err(rustler::Error::BadArg);
                }
                Err(registry_error(
                    &id,
                    RegistryErrorKind::NetworkError,
                    message,
                ))
            }
        },
    };
    Ok(finish(env, result))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn install_rejects_empty_id() {
        let error = repository_id("   ").expect_err("empty id");
        assert_eq!(error["kind"], "registry");
        assert_eq!(error["registry_kind"], "other");
    }

    #[test]
    fn install_fixture_countries() {
        let id = repository_id("@iso/countries").expect("valid registry id");
        let body = include_str!("../../../../../tests/registry_fixtures/@iso/countries.lemma");
        let result = bundle(&id, 200, body.as_bytes()).expect("valid country bundle");
        assert_eq!(result, json!({"id":"@iso/countries","source":body}));
    }
}
