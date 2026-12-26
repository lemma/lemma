//! OpenAPI 3.1 specification generator for the Lemma HTTP surface.
//!
//! Takes a Lemma `Engine` and produces a complete OpenAPI specification as JSON.
//! Used by both `lemma server` (CLI) and LemmaBase.com for consistent API docs.
//!
//! ## Temporal versioning
//!
//! Specs can have multiple temporal versions (e.g. `spec pricing 2024-01-01`
//! and `spec pricing 2025-01-01`) with potentially different interfaces (data, rules,
//! types). The OpenAPI document reflects the interface active at a specific point in
//! time. Use [`generate_openapi_effective`] with an explicit `DateTimeValue` to get the
//! document for a given instant. [`generate_openapi`] is a convenience wrapper that uses
//! the current time.
//!
//! For Scalar multi-source rendering, [`temporal_api_sources`] returns the list of
//! temporal version boundaries so the Scalar UI can offer a source selector.

use lemma_engine::{parsing::DateTimeValue, Engine, API_V1_SCHEMA_JSON};
use serde_json::Value;
#[path = "openapi/document.rs"]
mod document;
pub use document::{ApiSource, NOW_SLUG, SHOW_SCHEMA_REF};

pub fn temporal_api_sources(engine: &Engine) -> Vec<ApiSource> {
    document::sources(
        engine
            .specs()
            .filter_map(|spec| spec.declaration.effective_from().cloned())
            .collect(),
    )
}

pub fn now() -> DateTimeValue {
    chrono::Utc::now()
        .to_rfc3339_opts(chrono::SecondsFormat::Micros, true)
        .parse()
        .expect("BUG: UTC timestamp must parse")
}
/// Generate a complete OpenAPI 3.1 specification using the current time.
///
/// Convenience wrapper around [`generate_openapi_effective`]. The document reflects
/// only the specs and interfaces active at `now()`.
pub fn generate_openapi(engine: &Engine, explain: bool) -> Value {
    generate_openapi_effective(engine, explain, &now())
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
    try_generate_openapi_effective(engine, explain, effective)
        .expect("BUG: requested a document for an invalid catalog or selection")
}

pub fn try_generate_openapi_effective(
    engine: &Engine,
    explain: bool,
    effective: &DateTimeValue,
) -> Result<Value, lemma_engine::Error> {
    let books = crate::catalog::books(engine, false);
    let mut interfaces = Vec::new();
    let instant = effective.to_string();
    for spec in engine
        .active_specs(effective)?
        .filter(|s| s.book.is_none() && s.dependency.is_none())
    {
        let target = crate::evaluation::Target::new(engine, &spec.declaration.name[..], &instant)?;
        let declaration = &target.spec().declaration;
        let start = declaration.effective_from();
        // Inspection lists the data needed for complete results. HTTP also
        // accepts partial evaluations and reports unresolved inputs per rule.
        let mut schema = request_document(&target);
        schema["required"] = serde_json::json!(["now"]);
        interfaces.push(document::Interface {
            name: declaration.name.clone(),
            commentary: declaration.commentary.clone(),
            rules: declaration
                .rules
                .iter()
                .map(|rule| rule.name.clone())
                .collect(),
            schema,
            start: start.cloned(),
            end: target.plan.effective_to(target.effective_at).cloned(),
        });
    }
    Ok(document::render(
        serde_json::json!(books),
        interfaces,
        explain,
        effective,
    ))
}

/// The input schema of an evaluation request: the business fields and the required `now`.
pub fn request_document(target: &crate::evaluation::Target) -> Value {
    let mut schema = show_document(target);
    require_now(&mut schema);
    schema
}

/// Add the moment of the calculation, which every evaluation request supplies.
fn require_now(schema: &mut Value) {
    schema["properties"]["now"] = serde_json::json!({
        "oneOf":[{"type":"string","format":"date"},{"type":"string","format":"date-time"}],
        "description":"The moment of the calculation, which `now` reads",
        "x-lemma-type":{"kind":"date"},
        "x-lemma-path":[]
    });
    schema["required"]
        .as_array_mut()
        .expect("BUG: required inputs")
        .push("now".into());
}

/// Fill in `now` in the request forms of an OpenAPI document that a person uses.
pub fn suggest_now(document: &mut Value, now: &DateTimeValue) {
    for schema in document["components"]["schemas"]
        .as_object_mut()
        .expect("BUG: component schemas")
        .values_mut()
    {
        if let Some(property) = schema.pointer_mut("/properties/now") {
            property["examples"] = serde_json::json!([now.to_string()]);
        }
    }
}

/// Add HTTP input spellings and the selected version window to the plan schema.
pub fn show_document(target: &crate::evaluation::Target) -> Value {
    use lemma_engine::parsing::{DataValue, InstanceListRow, WithRhs};
    use serde_json::json;
    let mut schema = target
        .plan
        .input_schema(target.effective_at)
        .expect("BUG: validated target has a schema");
    schema["x-lemma-effective-to"] = json!(target.plan.effective_to(target.effective_at));
    for property in schema["properties"]
        .as_object_mut()
        .expect("BUG: input properties")
        .values_mut()
    {
        match property["x-lemma-type"]["kind"].as_str() {
            Some("date") => {
                property.as_object_mut().unwrap().remove("type");
                property["oneOf"] = json!([{"type":"string","format":"date"},{"type":"string","format":"date-time"}]);
            }
            Some("time") => property["format"] = json!("time"),
            Some("boolean") => {
                property.as_object_mut().unwrap().remove("type");
                property["oneOf"] =
                    json!([{"type":"boolean"},{"type":"string","enum":["true","false"]}]);
            }
            Some("number") => {
                property.as_object_mut().unwrap().remove("pattern");
            }
            _ => {}
        }
    }
    for field in &target.spec().declaration.data {
        let DataValue::Definition {
            list: Some(list), ..
        } = &field.value
        else {
            continue;
        };
        let Some(property) = schema["properties"].get_mut(&field.reference.name) else {
            continue;
        };
        if list.rows.is_empty() || property.get("default").is_some() {
            continue;
        }
        let mut rows = Vec::new();
        for row in &list.rows {
            let InstanceListRow::Fields { bindings, .. } = row else {
                continue;
            };
            let mut fields = serde_json::Map::new();
            for binding in bindings {
                let value = match &binding.rhs {
                    WithRhs::Literal(value) => json!({"result":value.to_string()}),
                    WithRhs::Reference { target } => json!({"reference":target.to_string()}),
                };
                fields.insert(binding.path.to_string(), value);
            }
            rows.push(json!({"fields":fields}));
        }
        if rows.len() == list.rows.len() {
            property["x-lemma-value"] = json!({"list":rows});
        }
    }
    schema
}

fn definitions() -> serde_json::Map<String, Value> {
    use serde_json::json;
    let mut defs = serde_json::from_str::<Value>(API_V1_SCHEMA_JSON)
        .expect("BUG: invalid API schema")["$defs"]
        .as_object()
        .expect("BUG: missing definitions")
        .clone();
    // HTTP inspection adds the version end and clock to the Engine schema.
    // Date and boolean fields describe their wire encodings with oneOf.
    let show = &mut defs.get_mut("Show").expect("BUG: Show schema")["properties"];
    show["x-lemma-effective-to"] = json!({"type":["string","null"]});
    show["properties"]["properties"]["now"] = json!({
        "type":"object", "required":["oneOf","x-lemma-type"],
        "properties":{"oneOf":{"type":"array","items":{"type":"object"}},"x-lemma-type":{"$ref":"#/$defs/ShowType"}}
    });
    let field = defs
        .get_mut("ShowProperty")
        .expect("BUG: ShowProperty schema");
    field["properties"]["oneOf"] = json!({"type":"array","items":{"type":"object"}});
    field["properties"]["format"] = json!({"type":"string"});
    field["properties"]["x-lemma-value"] = json!({"type":"object"});
    field["required"] = json!(["x-lemma-path", "x-lemma-type", "x-lemma-needed-by-rules"]);
    field["oneOf"] = json!([{"required":["type"]},{"required":["oneOf"]}]);
    defs.get_mut("Explanation")
        .expect("BUG: explanation schema")["properties"]["effective_from"] =
        json!({"type":["string","null"]});
    let mut properties = json!({
        "result":{"type":["string","null"]},
        "number":{"type":"string"}, "text":{"type":"string"}, "boolean":{"type":"boolean"},
        "measure":{"type":"object","additionalProperties":{"$ref":"#/$defs/Rational"}},
        "list":{"type":"array","items":{"$ref":"#/$defs/RuleResultValue"}},
        "spec":{"$ref":"#/$defs/SpecResult"}, "row":{"$ref":"#/$defs/RowReference"},
        "violations":{"type":"array","items":{"$ref":"#/$defs/Violation"}}
    });
    properties["ratio"] = properties["measure"].clone();
    properties["preferred_unit"] = json!({"type":"string","description":"The unit that the spec asks for, such as `usd` for `price as usd`. `result` has another unit when this one has no size."});
    defs.insert(
        "RuleResultValue".into(),
        json!({"type":"object","properties":properties}),
    );
    properties["rule_type"] = json!({"type":"string"});
    properties["vetoed"] = json!({"type":"boolean"});
    properties["required"] = json!({"type":["array","null"],"items":{"type":"string"},"description":"Data without which this rule never has a value, whatever else is supplied. Null: no data gives it a value."});
    properties["open"] = json!({"type":"array","items":{"type":"string"},"description":"Data without a value that can still give this rule a value. No other data without a value can."});
    properties["open_options"] = json!({"type":"object","description":"Choices for the open data that has a list of options."});
    properties["explanation"] = json!({"$ref":"#/$defs/RuleNode"});
    defs.insert(
        "RuleResult".into(),
        json!({"type":"object","properties":properties}),
    );
    defs.insert("RuleNode".into(),json!({"type":"object","properties":{"name":{"type":"string"},"graph":{"$ref":"#/$defs/ExplanationGraph"},"causes":{"type":"array"}}}));
    defs.insert("RowReference".into(),json!({"type":"object","required":["index"],"properties":{"index":{"type":"integer","minimum":0}}}));
    defs.insert(
        "SpecRuleResult".into(),
        json!({"$ref":"#/$defs/RuleResultValue"}),
    );
    for name in ["SpecResult", "RowResult"] {
        defs.insert(name.into(),json!({"type":"object","properties":{"spec":{"type":"string"},"effective":{"type":"string"},"data":{"type":"object","additionalProperties":{"$ref":"#/$defs/SpecRuleResult"}},"rules":{"type":"object","additionalProperties":{"$ref":"#/$defs/SpecRuleResult"}}}}));
    }
    defs
}

#[cfg(test)]
mod tests {
    use super::*;
    use lemma_engine::parsing::DateGranularity;
    use serde_json::json;

    fn create_engine_with_code(code: &str) -> Engine {
        create_engine_with_files(vec![("test.lemma", code)])
    }

    fn create_engine_with_files(files: Vec<(&str, &str)>) -> Engine {
        let mut engine = Engine::new();
        for file in files {
            engine.load(file).expect("failed to parse lemma code");
        }
        engine
    }

    fn date(year: i32, month: u32, day: u32) -> DateTimeValue {
        DateTimeValue {
            year,
            month,
            day,
            hour: 0,
            minute: 0,
            second: 0,
            microsecond: 0,
            timezone: None,
            granularity: DateGranularity::Full,
        }
    }

    fn has_param(params: &Value, name: &str) -> bool {
        params
            .as_array()
            .map(|a| a.iter().any(|p| p["name"] == name))
            .unwrap_or(false)
    }

    // =======================================================================
    // Basic spec structure (pre-existing, adapted)
    // =======================================================================

    #[test]
    fn test_generate_openapi_x_tag_groups() {
        let engine = create_engine_with_code(
            "spec pricing
            data quantity: 10
            rule total: quantity * 2",
        );
        let spec = generate_openapi(&engine, false);

        let groups = spec["x-tagGroups"]
            .as_array()
            .expect("x-tagGroups should be array");
        assert_eq!(groups.len(), 2);
        assert_eq!(groups[0]["name"], "Overview");
        assert_eq!(groups[0]["tags"], json!(["Specs"]));
        assert_eq!(groups[1]["name"], "Specs");
        assert_eq!(groups[1]["tags"], json!(["pricing"]));
    }

    #[test]
    fn test_tag_description_uses_spec_commentary_when_present() {
        let engine = create_engine_with_code(
            r#"spec artikel
"""
Artikel pricing for Dutch VAT bands.
"""
data price: 10
rule total: price"#,
        );
        let spec = generate_openapi(&engine, false);
        let tags = spec["tags"].as_array().expect("tags array");
        let artikel = tags
            .iter()
            .find(|t| t["name"] == "artikel")
            .expect("artikel tag");
        assert_eq!(
            artikel["description"],
            "Artikel pricing for Dutch VAT bands."
        );
    }

    #[test]
    fn test_tag_description_falls_back_without_commentary() {
        let engine = create_engine_with_code(
            "spec pricing
            data quantity: 10
            rule total: quantity * 2",
        );
        let spec = generate_openapi(&engine, false);
        let tags = spec["tags"].as_array().expect("tags array");
        let pricing = tags
            .iter()
            .find(|t| t["name"] == "pricing")
            .expect("pricing tag");
        assert_eq!(pricing["description"], "Show and evaluate `pricing`");
    }

    #[test]
    fn test_spec_path_has_get_and_post() {
        let engine = create_engine_with_code(
            "spec pricing
            data quantity: 10
            rule total: quantity * 2",
        );
        let spec = generate_openapi(&engine, false);

        assert!(
            spec["paths"]["/pricing"].is_object(),
            "single spec path /pricing"
        );
        assert!(spec["paths"]["/pricing"]["get"].is_object());
        assert!(spec["paths"]["/pricing"]["post"].is_object());

        assert_eq!(
            spec["paths"]["/pricing"]["get"]["operationId"],
            "get_pricing"
        );
        assert_eq!(
            spec["paths"]["/pricing"]["post"]["operationId"],
            "post_pricing"
        );
        assert_eq!(spec["paths"]["/pricing"]["get"]["tags"][0], "pricing");

        let get_params = spec["paths"]["/pricing"]["get"]["parameters"]
            .as_array()
            .expect("parameters array");
        let param_names: Vec<&str> = get_params
            .iter()
            .map(|p| p["name"].as_str().unwrap())
            .collect();
        assert!(
            !param_names.contains(&"rules"),
            "GET must not have rules query param (show is full interface)"
        );
        let post_params = spec["paths"]["/pricing"]["post"]["parameters"]
            .as_array()
            .expect("post parameters array");
        let post_param_names: Vec<&str> = post_params
            .iter()
            .map(|p| p["name"].as_str().unwrap())
            .collect();
        assert!(
            post_param_names.contains(&"rules"),
            "POST must have rules query param"
        );
        assert!(
            param_names.contains(&"Accept-Datetime"),
            "GET must have Accept-Datetime header"
        );
        let post_rules = post_params
            .iter()
            .find(|p| p["name"] == "rules")
            .expect("rules param");
        assert_eq!(
            post_rules["x-disabled"], false,
            "Scalar must enable optional rules by default or Try Request omits ?rules="
        );
        let accept = get_params
            .iter()
            .find(|p| p["name"] == "Accept-Datetime")
            .expect("Accept-Datetime param");
        assert_eq!(
            accept["x-disabled"], false,
            "Scalar must enable optional Accept-Datetime by default or Try Request omits it"
        );

        let get_ref = spec["paths"]["/pricing"]["get"]["responses"]["200"]["content"]
            ["application/json"]["schema"]["$ref"]
            .as_str()
            .unwrap();
        let post_ref = spec["paths"]["/pricing"]["post"]["responses"]["200"]["content"]
            ["application/json"]["schema"]["$ref"]
            .as_str()
            .unwrap();
        assert_eq!(get_ref, "#/components/schemas/pricing_get_show");
        assert_eq!(post_ref, "#/components/schemas/pricing_evaluate_response");
        assert_ne!(get_ref, post_ref);

        let get_show = &spec["components"]["schemas"]["pricing_get_show"];
        assert_eq!(get_show["$ref"], SHOW_SCHEMA_REF);
        assert_eq!(SHOW_SCHEMA_REF, "#/components/schemas/Show");
        let show = &spec["components"]["schemas"]["Show"];
        assert_eq!(show["type"], "object");
        let mut stack = vec![show];
        while let Some(node) = stack.pop() {
            match node {
                Value::Object(map) => {
                    if let Some(Value::String(target)) = map.get("$ref") {
                        assert!(
                            !target.starts_with("http"),
                            "Show schema must not $ref {target}"
                        );
                    }
                    stack.extend(map.values());
                }
                Value::Array(items) => stack.extend(items),
                _ => {}
            }
        }

        let h200 = &spec["paths"]["/pricing"]["get"]["responses"]["200"];
        assert!(h200["headers"]["Memento-Datetime"].is_object());
        assert!(h200["headers"]["Vary"].is_object());
    }

    #[test]
    fn suggestion_does_not_supply_a_default_or_prevent_partial_evaluation() {
        let engine = create_engine_with_code(
            r#"
spec age_check
data age: number -> suggest 18
rule adult: age >= 18
"#,
        );
        let spec = generate_openapi(&engine, false);
        let body = &spec["components"]["schemas"]["age_check_request"];
        let target = crate::evaluation::Target::new(&engine, "age_check", "2026").unwrap();
        assert_eq!(request_document(&target)["required"], json!(["age", "now"]));
        assert_eq!(body["required"], json!(["now"]));
        assert!(body["properties"]["age"].get("default").is_none());
        assert_eq!(body["properties"]["age"]["examples"], json!(["18"]));
    }

    /// The generated OpenAPI document describes the public spec surface only.
    /// Server shell routes (`/openapi.json`, `/health`, `/docs`) are
    /// intentionally omitted; consumers must not rely on them for code
    /// generation or contract inspection.
    #[test]
    fn test_openapi_omits_shell_and_unlisted_schema_routes() {
        let engine = create_engine_with_code(
            "spec pricing
            data quantity: 10
            rule total: quantity * 2",
        );
        let spec = generate_openapi(&engine, false);

        let paths = spec["paths"].as_object().expect("paths object");
        assert!(paths.contains_key("/"));
        assert_eq!(paths["/"]["get"]["operationId"], "specs");
        assert!(!paths.contains_key("/openapi.json"));
        assert!(!paths.contains_key("/health"));
        assert!(!paths.contains_key("/docs"));
        assert!(!paths.contains_key("/schema/pricing"));
        assert!(!paths.contains_key("/schema/pricing/{rules}"));
        assert!(!paths.keys().any(|key| key.starts_with("/schema/")));
    }

    #[test]
    fn test_generate_openapi_explain_adds_x_explain_and_explanation_schema() {
        let engine = create_engine_with_code(
            "spec pricing
            data quantity: 10
            rule total: quantity * 2",
        );
        let spec = generate_openapi(&engine, true);

        let get_params = &spec["paths"]["/pricing"]["get"]["parameters"];
        assert!(has_param(get_params, "x-explain"));

        let rule_result = &spec["components"]["schemas"]["RuleResult"];
        assert_eq!(
            rule_result["properties"]["explanation"]["$ref"],
            "#/components/schemas/RuleNode"
        );
        assert!(rule_result["properties"]["vetoed"]["type"] == "boolean");
        assert!(rule_result["properties"]["rule_type"]["type"] == "string");

        let evaluate = &spec["components"]["schemas"]["pricing_evaluate_response"];
        assert!(evaluate["required"]
            .as_array()
            .unwrap()
            .contains(&json!("spec")));
        assert!(evaluate["required"]
            .as_array()
            .unwrap()
            .contains(&json!("effective")));
        assert!(evaluate["required"]
            .as_array()
            .unwrap()
            .contains(&json!("results")));
        let total_ref = evaluate["properties"]["results"]["properties"]["total"]["$ref"]
            .as_str()
            .unwrap();
        assert_eq!(total_ref, "#/components/schemas/RuleResult");
    }

    #[test]
    fn test_generate_openapi_multiple_specs() {
        let engine = create_engine_with_files(vec![
            (
                "pricing.lemma",
                "spec pricing
                data quantity: 10
                rule total: quantity * 2",
            ),
            (
                "shipping.lemma",
                "spec shipping
                data weight: 5
                rule cost: weight * 3",
            ),
        ]);
        let spec = generate_openapi(&engine, false);

        assert!(spec["paths"]["/pricing"].is_object());
        assert!(spec["paths"]["/shipping"].is_object());
    }

    #[test]
    fn test_nested_spec_path_schema_refs_are_valid() {
        let engine = create_engine_with_code(
            "spec bc
        data x: number
        rule result: x",
        );
        let spec = generate_openapi(&engine, false);

        assert!(spec["paths"]["/bc"]["post"].is_object());
        let post_content = &spec["paths"]["/bc"]["post"]["requestBody"]["content"];
        let content_keys: Vec<&str> = post_content
            .as_object()
            .expect("requestBody.content object")
            .keys()
            .map(|k| k.as_str())
            .collect();
        assert_eq!(
            content_keys.first().copied(),
            Some("application/x-www-form-urlencoded"),
            "form-urlencoded must be first so Scalar docs default to Form URL Encoded"
        );
        let body_ref = post_content["application/json"]["schema"]["$ref"]
            .as_str()
            .unwrap();
        let form_body_ref = post_content["application/x-www-form-urlencoded"]["schema"]["$ref"]
            .as_str()
            .unwrap();
        assert_eq!(body_ref, "#/components/schemas/bc_request");
        assert_eq!(form_body_ref, "#/components/schemas/bc_form_request");
        assert!(spec["components"]["schemas"]["bc_request"].is_object());
        assert!(spec["components"]["schemas"]["bc_form_request"].is_object());
        assert!(spec["components"]["schemas"]["bc_request"]["properties"]["x"].is_object());
        assert!(spec["components"]["schemas"]["bc_form_request"]["properties"]["x"].is_object());
    }

    // =======================================================================
    // generate_openapi_effective with explicit timestamp
    // =======================================================================

    #[test]
    fn versions_use_absolute_instants_and_exclude_future_declarations() {
        let engine = create_engine_with_code(
            "spec levy 2027+02:00
rule amount: 10
",
        );
        let before =
            generate_openapi_effective(&engine, false, &"2026-12-31T21:59:59Z".parse().unwrap());
        assert_eq!(
            before["paths"]
                .as_object()
                .unwrap()
                .keys()
                .collect::<Vec<_>>(),
            ["/"]
        );
        let active =
            generate_openapi_effective(&engine, false, &"2026-12-31T22:00:00Z".parse().unwrap());
        assert_eq!(active["paths"]["/levy"]["x-effective-from"], "2027+02:00");
        assert_eq!(
            temporal_api_sources(&engine)[1].url,
            "/openapi.json?effective=2027%2B02:00"
        );
    }

    #[test]
    fn test_generate_openapi_effective_reflects_specific_time() {
        let engine = create_engine_with_code(
            "spec pricing
            data quantity: 10
            rule total: quantity * 2",
        );
        let effective = date(2025, 6, 15);
        let spec = generate_openapi_effective(&engine, false, &effective);

        assert_eq!(spec["openapi"], "3.1.0");
        let version = spec["info"]["version"].as_str().unwrap();
        assert!(
            version.contains("2025-06-15"),
            "version string should contain the effective date, got: {}",
            version
        );
    }

    #[test]
    fn test_effective_shows_correct_temporal_version_interface() {
        let engine = create_engine_with_files(vec![(
            "policy.lemma",
            r#"
spec policy
data base: 100
rule discount: 10

spec policy 2025-06-01
data base: 200
data premium: boolean
rule discount: 20
rule surcharge:
  5
  unless premium then 10
"#,
        )]);

        let before = date(2025, 3, 1);
        let spec_v1 = generate_openapi_effective(&engine, false, &before);

        assert!(spec_v1["paths"]["/policy"].is_object());
        let v1_evaluate = &spec_v1["components"]["schemas"]["policy_evaluate_response"];
        let v1_result = &v1_evaluate["properties"]["results"]["properties"];
        assert_eq!(
            v1_result["discount"]["$ref"].as_str(),
            Some("#/components/schemas/RuleResult"),
            "v1 should have discount rule"
        );
        assert!(
            v1_result["surcharge"].is_null(),
            "v1 must NOT have surcharge rule"
        );
        let v1_request = &spec_v1["components"]["schemas"]["policy_request"];
        assert!(
            v1_request["properties"]["premium"].is_null(),
            "v1 must NOT have premium data"
        );

        let after = date(2025, 8, 1);
        let spec_v2 = generate_openapi_effective(&engine, false, &after);

        let v2_evaluate = &spec_v2["components"]["schemas"]["policy_evaluate_response"];
        let v2_result = &v2_evaluate["properties"]["results"]["properties"];
        assert!(
            v2_result["discount"]["$ref"].is_string(),
            "v2 should have discount rule"
        );
        assert!(
            v2_result["surcharge"]["$ref"].is_string(),
            "v2 should have surcharge rule"
        );
        let v2_request = &spec_v2["components"]["schemas"]["policy_request"];
        assert!(
            v2_request["properties"]["premium"].is_object(),
            "v2 should have premium data"
        );
    }

    /// Each spec PathItem carries `x-effective-from` and `x-effective-to`
    /// describing the half-open `[effective_from, effective_to)` validity
    /// range of the version resolved at the document's effective instant.
    ///
    /// - Earlier row: `x-effective-to` = next row's `effective_from`.
    /// - Latest row: `x-effective-to` = `null` (no successor).
    /// - Unversioned spec (no declared `effective_from`): both extensions are
    ///   `null`.
    #[test]
    fn test_spec_path_item_exposes_half_open_effective_range_as_vendor_extensions() {
        let engine = create_engine_with_files(vec![(
            "policy.lemma",
            r#"
spec policy 2025-01-01
data base: 10
rule total: base

spec policy 2026-01-01
data base: 99
rule total: base
"#,
        )]);

        let at_earlier = date(2025, 6, 1);
        let earlier_doc = generate_openapi_effective(&engine, false, &at_earlier);
        let earlier_path = &earlier_doc["paths"]["/policy"];
        assert_eq!(
            earlier_path["x-effective-from"].as_str(),
            Some("2025-01-01"),
            "earlier version effective_from on PathItem"
        );
        assert_eq!(
            earlier_path["x-effective-to"].as_str(),
            Some("2026-01-01"),
            "earlier version effective_to equals next version's effective_from"
        );

        let at_latest = date(2026, 6, 1);
        let latest_doc = generate_openapi_effective(&engine, false, &at_latest);
        let latest_path = &latest_doc["paths"]["/policy"];
        assert_eq!(
            latest_path["x-effective-from"].as_str(),
            Some("2026-01-01"),
            "latest version effective_from on PathItem"
        );
        assert!(
            latest_path["x-effective-to"].is_null(),
            "latest version has no successor; x-effective-to must be null: {latest_path}"
        );
    }

    /// Unversioned specs (no declared `effective_from`) have both extensions
    /// serialised as JSON `null`, not omitted.
    #[test]
    fn test_spec_path_item_effective_extensions_null_for_unversioned_spec() {
        let engine = create_engine_with_code(
            "spec pricing
            data quantity: 10
            rule total: quantity * 2",
        );
        let document = generate_openapi(&engine, false);
        let path_item = &document["paths"]["/pricing"];
        assert!(
            path_item["x-effective-from"].is_null(),
            "unversioned spec: x-effective-from must be null: {path_item}"
        );
        assert!(
            path_item["x-effective-to"].is_null(),
            "unversioned spec: x-effective-to must be null: {path_item}"
        );
    }

    // =======================================================================
    // temporal_api_sources
    // =======================================================================

    #[test]
    fn test_temporal_sources_versioned_returns_boundaries_plus_now() {
        let engine = create_engine_with_files(vec![(
            "policy.lemma",
            r#"
spec policy
data base: 100
rule discount: 10

spec policy 2025-06-01
data base: 200
rule discount: 20
"#,
        )]);

        let sources = temporal_api_sources(&engine);

        assert_eq!(sources.len(), 2, "should have 1 now + 1 boundary");

        assert_eq!(sources[0].title, "Now");
        assert_eq!(sources[0].slug, NOW_SLUG);
        assert_eq!(sources[0].url, "/openapi.json");

        assert_eq!(sources[1].title, "Effective 2025-06-01");
        assert_eq!(sources[1].slug, "2025-06-01");
        assert_eq!(sources[1].url, "/openapi.json?effective=2025-06-01");
    }

    #[test]
    fn test_temporal_sources_multiple_specs_merged_boundaries() {
        let engine = create_engine_with_files(vec![
            (
                "policy.lemma",
                r#"
spec policy
data base: 100
rule discount: 10

spec policy 2025-06-01
data base: 200
rule discount: 20
"#,
            ),
            (
                "rates.lemma",
                r#"
spec rates
data rate: 5
rule total: rate * 2

spec rates 2025-03-01
data rate: 7
rule total: rate * 2

spec rates 2025-06-01
data rate: 9
rule total: rate * 2
"#,
            ),
        ]);

        let sources = temporal_api_sources(&engine);

        let slugs: Vec<&str> = sources.iter().map(|s| s.slug.as_str()).collect();
        assert!(
            slugs.contains(&"2025-03-01"),
            "should contain rates boundary"
        );
        assert!(
            slugs.contains(&"2025-06-01"),
            "should contain shared boundary"
        );
        assert!(slugs.contains(&NOW_SLUG), "should contain now");
        assert_eq!(slugs.len(), 3, "2 unique boundaries + now");
    }

    #[test]
    fn test_temporal_sources_ordered_chronologically() {
        let engine = create_engine_with_files(vec![(
            "policy.lemma",
            r#"
spec policy
data base: 100
rule discount: 10

spec policy 2024-01-01
data base: 50
rule discount: 5

spec policy 2025-06-01
data base: 200
rule discount: 20
"#,
        )]);

        let sources = temporal_api_sources(&engine);
        let slugs: Vec<&str> = sources.iter().map(|s| s.slug.as_str()).collect();
        assert_eq!(slugs, vec![NOW_SLUG, "2025-06-01", "2024-01-01"]);
    }

    // =======================================================================
    // Type-specific parameter tests
    // =======================================================================

    #[test]
    fn test_post_schema_text_with_options_has_enum() {
        let engine = create_engine_with_code(
            "spec test
            data sku: text -> option \"A\" -> option \"B\"
            rule result: sku",
        );
        let spec = generate_openapi(&engine, false);

        let sku_prop = &spec["components"]["schemas"]["test_request"]["properties"]["sku"];
        assert!(sku_prop["enum"].is_array());
        let enums = sku_prop["enum"].as_array().unwrap();
        assert_eq!(enums.len(), 2);
        assert_eq!(enums[0], "A");
        assert_eq!(enums[1], "B");
    }

    #[test]
    fn test_post_schema_boolean_is_json_boolean() {
        let engine = create_engine_with_code(
            "spec test
            data is_active: boolean
            rule result: is_active",
        );
        let spec = generate_openapi(&engine, false);

        let schema = &spec["components"]["schemas"]["test_request"];
        let is_active = &schema["properties"]["is_active"];
        assert_eq!(is_active["oneOf"][0]["type"], "boolean");

        let form_schema = &spec["components"]["schemas"]["test_form_request"];
        let form_is_active = &form_schema["properties"]["is_active"];
        assert_eq!(form_is_active["type"], "string");
        assert_eq!(form_is_active["enum"], json!(["true", "false"]));
    }

    #[test]
    fn test_post_schema_number_is_string() {
        let engine = create_engine_with_code(
            "spec test
            data quantity: number
            rule result: quantity",
        );
        let spec = generate_openapi(&engine, false);

        let schema = &spec["components"]["schemas"]["test_request"];
        assert_eq!(schema["properties"]["quantity"]["type"], "string");
        assert!(schema["properties"]["quantity"].get("pattern").is_none());
    }

    #[test]
    fn test_post_schema_date_and_time_use_standard_formats() {
        let engine = create_engine_with_code(
            "spec test
            data start: date
            data at: time
            rule result: start
            rule when: at",
        );
        let spec = generate_openapi(&engine, false);

        let schema = &spec["components"]["schemas"]["test_request"];
        assert_eq!(
            schema["properties"]["start"]["oneOf"],
            json!([
                {"type": "string", "format": "date"},
                {"type": "string", "format": "date-time"}
            ])
        );
        assert_eq!(schema["properties"]["at"]["format"], "time");
        let form = &spec["components"]["schemas"]["test_form_request"];
        assert_eq!(
            form["properties"]["start"]["oneOf"],
            schema["properties"]["start"]["oneOf"]
        );
        assert_eq!(form["properties"]["at"]["format"], "time");
    }

    #[test]
    fn test_data_with_default_is_not_required() {
        let engine = create_engine_with_code(
            "spec test
            data quantity: 10
            data name: text
            rule result: quantity
            rule label: name",
        );
        let spec = generate_openapi(&engine, false);

        let schema = &spec["components"]["schemas"]["test_request"];
        let target = crate::evaluation::Target::new(&engine, "test", "2026").unwrap();
        assert_eq!(
            request_document(&target)["required"],
            json!(["name", "now"])
        );
        assert_eq!(schema["required"], json!(["now"]));
    }

    #[test]
    fn test_help_and_default_in_openapi() {
        let engine = create_engine_with_code(
            r#"spec test
data quantity: number -> help "Number of items to order" -> suggest 10
data active: boolean -> help "Whether the feature is enabled" -> suggest true
rule result:
  quantity
  unless active then 0
"#,
        );
        let spec = generate_openapi(&engine, false);

        let req_schema = &spec["components"]["schemas"]["test_request"];
        assert!(req_schema["properties"]["quantity"]["description"]
            .as_str()
            .unwrap()
            .contains("Number of items to order"));
        assert_eq!(
            req_schema["properties"]["quantity"]["examples"],
            json!(["10"])
        );
        assert!(req_schema["properties"]["active"]["description"]
            .as_str()
            .unwrap()
            .contains("Whether the feature is enabled"));
        assert_eq!(
            req_schema["properties"]["active"]["examples"],
            json!([true])
        );
        assert_eq!(
            spec["components"]["schemas"]["test_form_request"]["properties"]["active"]["examples"],
            json!(["true"])
        );
        assert_eq!(req_schema["required"], json!(["now"]));
        assert_eq!(
            spec["components"]["schemas"]["test_form_request"]["required"],
            json!(["now"])
        );
    }

    const LIST_CODE: &str = r#"spec line
data price: number
data qty: number -> suggest 1
rule cost: price * qty

spec order
uses line
data lines: line list
data discounts: number list
  -> add 5, 10
rule total: lines -> sum cost
rule biggest: lines -> sort cost desc -> first
rule discount_total: discounts -> sum

spec part
data own_cost: number
data components: part list
rule unit_cost:
  own_cost + (components -> sum components.unit_cost)
  unless components -> count is 0 then own_cost
"#;

    fn row_ref(schema: &Value) -> &str {
        schema["items"]["$ref"]
            .as_str()
            .unwrap_or_else(|| panic!("array of row refs expected: {schema}"))
    }

    #[test]
    fn instance_list_is_array_of_row_objects_and_never_required() {
        let engine = create_engine_with_code(LIST_CODE);
        let document = generate_openapi(&engine, false);
        let schemas = &document["components"]["schemas"];
        let request = &schemas["order_request"];
        let lines = &request["properties"]["lines"];
        assert_eq!(lines["type"], "array");
        assert_eq!(row_ref(lines), "#/components/schemas/LemmaRow_line");
        assert_eq!(
            request["required"],
            json!(["now"]),
            "lists are empty when absent, never required: {request}"
        );

        let row = &schemas["LemmaRow_line"];
        assert_eq!(row["type"], "object");
        assert_eq!(row["additionalProperties"], true);
        assert_eq!(row["title"], "line row");
        assert_eq!(row["properties"]["price"]["type"], "string");
        assert_eq!(row["properties"]["qty"]["examples"], json!(["1"]));
        assert_eq!(row["required"], json!(["price", "qty"]));
    }

    #[test]
    fn value_list_is_array_of_literals_with_array_default() {
        let engine = create_engine_with_code(LIST_CODE);
        let document = generate_openapi(&engine, false);
        let discounts =
            &document["components"]["schemas"]["order_request"]["properties"]["discounts"];
        assert_eq!(discounts["type"], "array");
        assert_eq!(discounts["items"], json!({ "type": "string" }));
        assert_eq!(discounts["default"], json!(["5", "10"]));
    }

    const SOURCE_ROWS_CODE: &str = r#"spec article
data price: number

spec line
data qty: number
uses article: article
rule cost: qty * article.price

spec order
uses line
data lines: line list
  -> add qty: 2, article.price: 5
  -> add qty: 1
rule total: lines -> sum cost

spec bracket
data threshold: number
data income: number
rule applies: income > threshold

spec tax
data income: number
uses bracket
data brackets: bracket list
  -> add threshold: 0, income: income
rule applicable: brackets -> where applies -> count
"#;

    #[test]
    fn instance_list_default_is_source_rows_as_objects() {
        let engine = create_engine_with_code(SOURCE_ROWS_CODE);
        let document = generate_openapi(&engine, false);
        let lines = &document["components"]["schemas"]["order_request"]["properties"]["lines"];
        assert_eq!(
            lines["default"],
            json!([{ "qty": "2", "article.price": "5" }, { "qty": "1" }])
        );
    }

    #[test]
    fn instance_list_with_referenced_fields_has_no_default() {
        let engine = create_engine_with_code(SOURCE_ROWS_CODE);
        let document = generate_openapi(&engine, false);
        let brackets = &document["components"]["schemas"]["tax_request"]["properties"]["brackets"];
        assert_eq!(brackets["type"], "array");
        assert!(brackets.get("default").is_none(), "{brackets}");
        assert!(
            brackets["x-lemma-value"]["list"][0]["fields"]["income"]["reference"] == "income",
            "{brackets}"
        );
    }

    #[test]
    fn row_schema_accepts_fields_of_row_spec_uses() {
        let engine = create_engine_with_code(SOURCE_ROWS_CODE);
        let document = generate_openapi(&engine, false);
        let row = &document["components"]["schemas"]["LemmaRow_line"];
        assert_eq!(row["additionalProperties"], true);
        assert_eq!(row["properties"]["article.price"]["type"], "string");
    }

    #[test]
    fn imported_clock_is_outside_business_inputs() {
        let engine = create_engine_with_code(
            "spec period\nrule overdue: 2025-01-01 in past\nspec invoice\nuses period\nrule late: period.overdue",
        );
        let document = generate_openapi(&engine, false);
        for name in ["invoice_request", "invoice_form_request"] {
            let properties = &document["components"]["schemas"][name]["properties"];
            let names: Vec<_> = properties.as_object().expect("properties").keys().collect();
            assert_eq!(names, ["now"], "{name}: {properties}");
        }
    }

    #[test]
    fn dotted_top_level_keys_are_request_properties() {
        let engine = create_engine_with_code(SOURCE_ROWS_CODE);
        let document = generate_openapi(&engine, false);
        let schemas = &document["components"]["schemas"];
        let request = &schemas["line_request"];
        assert_eq!(request["properties"]["article.price"]["type"], "string");
        assert_eq!(request["required"], json!(["now"]));
        assert_eq!(
            schemas["line_form_request"]["properties"]["article.price"]["type"],
            "string"
        );
    }

    #[test]
    fn row_schema_leaves_out_fields_a_list_writes_through_a_path() {
        let engine = create_engine_with_code(
            r#"
spec b
data d: date
data h: number
rule r: d
rule s: h

spec a
uses b
data x: number
rule rx: x
rule rb: b.r
rule rh: b.s

spec p
data d: date
data h: number
data x: number
uses a
  -> with b.d: d
  -> with x: x
data rows: a list
rule rr: rows -> sum rows.rx
"#,
        );
        let document = generate_openapi(&engine, false);
        let schemas = &document["components"]["schemas"];
        let reference = row_ref(&schemas["p_request"]["properties"]["rows"]);
        let row = &schemas[reference
            .strip_prefix("#/components/schemas/")
            .expect("row $ref points into components")];
        let properties: Vec<&String> = row["properties"]
            .as_object()
            .expect("row properties")
            .keys()
            .collect();
        assert_eq!(properties, ["b.h"], "{row}");
        assert_eq!(row["required"], json!(["b.h"]), "{row}");
    }

    #[test]
    fn self_list_row_schema_refers_to_itself() {
        let engine = create_engine_with_code(LIST_CODE);
        let document = generate_openapi(&engine, false);
        let schemas = &document["components"]["schemas"];
        assert_eq!(
            row_ref(&schemas["part_request"]["properties"]["components"]),
            "#/components/schemas/LemmaRow_part"
        );
        assert_eq!(
            row_ref(&schemas["LemmaRow_part"]["properties"]["components"]),
            "#/components/schemas/LemmaRow_part"
        );
    }

    #[test]
    fn list_inputs_omit_form_body_so_docs_keep_lists() {
        let engine = create_engine_with_code(LIST_CODE);
        let document = generate_openapi(&engine, false);
        let content = &document["paths"]["/order"]["post"]["requestBody"]["content"];
        let content_keys: Vec<&str> = content
            .as_object()
            .expect("requestBody.content object")
            .keys()
            .map(|k| k.as_str())
            .collect();
        assert_eq!(
            content_keys,
            ["application/json"],
            "form would drop list inputs; JSON-only keeps them in /docs: {content}"
        );
        assert!(
            document["components"]["schemas"]
                .get("order_form_request")
                .is_none(),
            "no stripped form schema when lists are present"
        );
        assert_eq!(
            document["components"]["schemas"]["order_request"]["properties"]["lines"]["type"],
            "array"
        );
    }

    #[test]
    fn nested_uses_self_list_is_on_json_body_not_form() {
        let engine = create_engine_with_code(
            r#"
spec ingredient
data percentage: 10%
data componenten: ingredient list
rule total:
  percentage
  unless componenten -> count > 0 then componenten -> sum total

spec artikel
uses ingredient
rule prijs: ingredient.total
"#,
        );
        let document = generate_openapi(&engine, false);
        let content = &document["paths"]["/artikel"]["post"]["requestBody"]["content"];
        assert!(content.get("application/x-www-form-urlencoded").is_none());
        assert_eq!(
            content["application/json"]["schema"]["$ref"],
            "#/components/schemas/artikel_request"
        );
        let request = &document["components"]["schemas"]["artikel_request"]["properties"];
        assert_eq!(request["ingredient.componenten"]["type"], "array");
        assert_eq!(
            row_ref(&request["ingredient.componenten"]),
            "#/components/schemas/LemmaRow_ingredient"
        );
        assert!(request["ingredient.percentage"].is_object());
    }

    #[test]
    fn evaluate_response_describes_rows_and_list_values() {
        let engine = create_engine_with_code(LIST_CODE);
        let document = generate_openapi(&engine, false);
        let schemas = &document["components"]["schemas"];
        assert_eq!(
            schemas["order_evaluate_response"]["properties"]["rows"]["items"]["$ref"],
            "#/components/schemas/RowResult"
        );
        let rule_result = &schemas["RuleResult"]["properties"];
        assert_eq!(
            rule_result["row"]["$ref"],
            "#/components/schemas/RowReference"
        );
        assert_eq!(
            rule_result["list"]["items"]["$ref"],
            "#/components/schemas/RuleResultValue"
        );
        assert_eq!(
            rule_result["spec"]["$ref"],
            "#/components/schemas/SpecResult"
        );
        assert_eq!(
            schemas["RuleResultValue"]["properties"]["list"]["items"]["$ref"],
            "#/components/schemas/RuleResultValue"
        );
    }

    #[test]
    fn shared_row_schema_across_parents_does_not_panic() {
        let code = r#"
spec article
data price: number

spec line
uses article: article
data qty: number
rule cost: qty * article.price

spec order
uses line
data lines: line list
rule total: lines -> sum cost

spec cart
uses line
data lines: line list
rule subtotal: lines -> sum qty
"#;
        let engine = create_engine_with_code(code);
        let document = generate_openapi(&engine, false);
        let row = &document["components"]["schemas"]["LemmaRow_line"];
        assert_eq!(row["type"], "object");
        assert_eq!(
            row["properties"]["qty"]["x-lemma-needed-by-rules"],
            json!([])
        );
        assert!(document["paths"].get("/order").is_some());
        assert!(document["paths"].get("/cart").is_some());
        for (spec, list, fields) in [
            (
                "order",
                "total",
                json!({"LemmaRow_line":{"article.price":["total"],"qty":["total"]}}),
            ),
            (
                "cart",
                "subtotal",
                json!({"LemmaRow_line":{"qty":["subtotal"]}}),
            ),
        ] {
            let target = crate::evaluation::Target::new(&engine, spec, "2026").unwrap();
            let show = show_document(&target);
            assert_eq!(
                show["properties"]["lines"]["x-lemma-needed-by-rules"],
                json!([list])
            );
            assert_eq!(show["x-lemma-row-field-needed-by-rules"], fields);
        }
    }

    #[test]
    fn every_schema_ref_resolves() {
        let engine = create_engine_with_code(LIST_CODE);
        let document = generate_openapi(&engine, false);
        let schemas = document["components"]["schemas"]
            .as_object()
            .expect("components.schemas");
        let mut stack = vec![&document];
        let mut refs = 0;
        while let Some(node) = stack.pop() {
            match node {
                Value::Object(map) => {
                    if let Some(Value::String(target)) = map.get("$ref") {
                        let name = target
                            .strip_prefix("#/components/schemas/")
                            .unwrap_or_else(|| panic!("unexpected $ref {target}"));
                        assert!(schemas.contains_key(name), "dangling $ref {target}");
                        refs += 1;
                    }
                    stack.extend(map.values());
                }
                Value::Array(items) => stack.extend(items),
                _ => {}
            }
        }
        assert!(refs > 0);
    }
}
