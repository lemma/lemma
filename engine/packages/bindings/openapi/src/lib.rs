use lemma::{DateTimeValue, Engine, SpecVersion, API_V1_SCHEMA_JSON};
use serde_json::Value;
#[path = "../../../../../cli/src/openapi/document.rs"]
mod document;
pub use document::{ApiSource, NOW_SLUG, SHOW_SCHEMA_REF};

pub fn temporal_api_sources(engine: &Engine) -> Vec<ApiSource> {
    document::sources(
        engine
            .specs()
            .into_iter()
            .flat_map(|repo| repo.specs)
            .filter_map(|version| version.effective_from)
            .collect(),
    )
}
/// Generate a complete OpenAPI 3.1 specification using the current time.
///
/// Convenience wrapper around [`generate_openapi_effective`]. The document reflects
/// only the specs and interfaces active at `DateTimeValue::now()`.
pub fn generate_openapi(engine: &Engine, explain: bool) -> Value {
    generate_openapi_effective(engine, explain, &DateTimeValue::now())
}

/// Generate a complete OpenAPI 3.1 specification for a specific point in time.
///
/// The specification includes:
/// - `GET /` — loaded specs (`Engine::specs`)
/// - `/{spec}` GET (show: `Show` from `api.v1.json`) and POST (evaluate: `Response` /
///   `RuleResult` from `api.v1.json`) with optional `Accept-Datetime` header
/// - `?rules=` on POST only, to limit evaluated rules
/// - `x-effective-from` / `x-effective-to` vendor extensions on each PathItem
///   exposing the half-open `[effective_from, effective_to)` range of the version
///   resolved at the document's effective instant (both `null` when unbounded)
///
/// CLI `lemma server` also exposes shell routes (`/openapi.json`, `/health`, `/docs`) that are
/// intentionally omitted from the generated document.
///
/// When `explain` is true, the document adds the `x-explain` header parameter
/// to evaluation operations and describes the optional `explanation` field on rule results.
pub fn generate_openapi_effective(
    engine: &Engine,
    explain: bool,
    effective: &DateTimeValue,
) -> Value {
    let repositories = engine.specs();
    let workspace = repositories
        .iter()
        .find(|r| r.repository.is_none())
        .map(|r| r.specs.as_slice())
        .expect("BUG: default repository must exist in specs()");

    let is_active = |version: &SpecVersion| -> bool {
        let after_start = match &version.effective_from {
            None => true,
            Some(from) => effective >= from,
        };
        let before_end = match &version.effective_to {
            None => true,
            Some(to) => effective < to,
        };
        after_start && before_end
    };

    let active_specs: Vec<&SpecVersion> = workspace
        .iter()
        .filter(|version| is_active(version))
        .collect();

    let interfaces = active_specs
        .into_iter()
        .map(|version| {
            let show = engine
                .show(None, &version.name, Some(effective))
                .expect("BUG: active specification must be available");
            document::Interface {
                name: version.name.clone(),
                commentary: show.commentary.clone(),
                rules: show.rules.keys().cloned().collect(),
                schema: lemma::api::show_document(engine, &show),
                start: version.effective_from.clone(),
                end: version.effective_to.clone(),
            }
        })
        .collect();
    document::render(
        serde_json::json!(repositories),
        interfaces,
        explain,
        effective,
    )
}

fn definitions() -> serde_json::Map<String, Value> {
    serde_json::from_str::<Value>(API_V1_SCHEMA_JSON).expect("BUG: invalid API schema")["$defs"]
        .as_object()
        .expect("BUG: missing definitions")
        .clone()
}
