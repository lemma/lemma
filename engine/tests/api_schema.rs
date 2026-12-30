#![cfg(feature = "compiler")]

//! The wire contract must accept documents produced by the public API.
use lemma_engine::{data, Engine, InputValue};
use serde_json::{json, to_value, Value};
use std::path::PathBuf;
use std::process::Command;

const DATE: &str = "2026-01-01";
const SAMPLE: &str = r#"
spec sample 2024-01-01
meta title: "t"
data amount: number -> suggest 1
data money: measure
  -> unit eur: 1
  -> suggest 10 eur
rule ok: amount
"#;

const LIST_SOURCE: &str = r#"
spec menu_item
data drink: text
data price: measure
  -> unit eur: 1.00
  -> unit cent: 0.01

spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
  -> add drink: "espresso", price: 2.50 eur
  -> add drink: "latte", price: 350 cent
data ordered: menu_item.drink
  -> default "latte"
data fares: menu_item.price list
  -> add 89 eur, 120 eur
rule selected:
  menu -> find ordered
rule selected_price:
  selected.price
rule pricey:
  menu -> where price > 3 eur
rule by_price:
  menu -> sort price desc -> top 1
rule high_fares:
  fares -> where >= 100 eur
rule mid_fares:
  fares -> where in 80 eur...100 eur
rule fare_total:
  fares -> sum
rule extended:
  menu -> add drink: "mocha", price: 4 eur
rule any_cheap:
  menu -> any price < 3 eur

spec part
data money: measure
  -> unit eur: 1.00
data components: part list
data own_cost: money
rule unit_cost:
  own_cost + (components -> sum components.unit_cost)
  unless components -> count is 0 then own_cost
rule first_child:
  components -> first
"#;
fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..")
}
fn load_api_schema() -> Value {
    serde_json::from_str(include_str!("../schemas/api.v1.json")).unwrap()
}
fn loaded(name: &str, source: &str) -> Engine {
    let mut engine = Engine::new();
    engine.load((name, source)).unwrap();
    engine
}
fn validate(def: &str, doc: &Value) {
    let mut schema = load_api_schema();
    let root = jsonschema::validator_for(&schema).unwrap();
    schema.as_object_mut().unwrap().remove("anyOf");
    schema["$ref"] = json!(format!("#/$defs/{def}"));
    let validator = jsonschema::validator_for(&schema).unwrap();
    let errors = validator
        .iter_errors(doc)
        .map(|err| format!("{}: {err}", err.instance_path()))
        .collect::<Vec<_>>();
    assert!(errors.is_empty(), "{def}: {}", errors.join("\n"));
    root.validate(doc).unwrap();
}

#[test]
fn api_schema_file_exists_and_is_object() {
    let schema = load_api_schema();
    assert!(schema.is_object());
    assert_eq!(
        schema["$id"],
        "https://github.com/lemma/lemma/blob/main/engine/schemas/api.v1.json"
    );
    assert_is_2020_12_schema("wire contract", &schema);
}

#[test]
fn real_show_run_list_and_error_documents_validate_against_schema() {
    let mut engine = loaded("sample.lemma", SAMPLE);
    let plan = engine.plan("sample").unwrap();
    let show = plan.input_schema(DATE).unwrap();
    let specs = to_value(engine.specs().collect::<Vec<_>>()).unwrap();
    let fixture: Value = serde_json::from_str(include_str!("fixtures/api/specs.json")).unwrap();
    assert_eq!(specs, fixture);
    assert_eq!(show["x-lemma-effective-from"], specs[0]["effective_from"]);
    assert!(specs[0]["effective_from"].is_string());
    let answer = plan.evaluate(DATE, DATE, data! {"amount":2}).unwrap();
    let err = engine
        .load(("second.lemma", SAMPLE))
        .expect_err("duplicate spec");
    let parse = engine
        .load(("malformed.lemma", "spec t\ndata x: "))
        .expect_err("missing type");
    engine
        .load_in(
            "@iso/countries",
            (
                "countries.lemma",
                "book @iso/countries\n\nspec alpha2\ndata code: text\n",
            ),
        )
        .unwrap();
    let countries = engine.specs_in("@iso/countries").next().unwrap();
    let limits = lemma_engine::ResourceLimits {
        max_source_size_bytes: 50,
        ..lemma_engine::ResourceLimits::representation()
    };
    let limit = lemma_engine::parsing::parse(
        &"spec t\ndata x: 1\n".repeat(20),
        lemma_engine::parsing::source::SourceType::Volatile,
        &limits,
    )
    .err()
    .unwrap();
    let limit = lemma_engine::Error::Parse(Box::new(limit));
    let documents = [
        ("Show", show),
        ("Answer", to_value(&answer).unwrap()),
        ("Specs", specs),
        (
            "ExplanationGraph",
            to_value(answer["ok"].explain()).unwrap(),
        ),
        ("Error", to_value(&err.diagnostics()[0]).unwrap()),
        (
            "Errors",
            json!(lemma_engine::Error::Multiple(vec![err, parse, limit])),
        ),
        ("Spec", to_value(countries).unwrap()),
    ];
    for (def, doc) in documents {
        validate(def, &doc);
    }
    let missing = to_value(plan.evaluate(DATE, DATE, data! {}).unwrap()).unwrap();
    validate("Answer", &missing);
    let mut malformed = missing;
    malformed["amount"]["violations"] = json!([]);
    assert!(!jsonschema::validator_for(&load_api_schema())
        .unwrap()
        .is_valid(&malformed));
}
fn assert_is_2020_12_schema(name: &str, document: &serde_json::Value) {
    jsonschema::draft202012::meta::validate(document)
        .unwrap_or_else(|e| panic!("{name} must be a Draft 2020-12 JSON Schema: {e}"));
    jsonschema::draft202012::new(document)
        .unwrap_or_else(|e| panic!("{name} must compile as a JSON Schema: {e}"));
}
#[test]
fn show_documents_are_2020_12_schemas() {
    assert_is_2020_12_schema(
        "sample",
        &loaded("sample.lemma", SAMPLE)
            .plan("sample")
            .unwrap()
            .input_schema(DATE)
            .unwrap(),
    );
    let engine = loaded("lists.lemma", LIST_SOURCE);
    for name in ["coffee_order", "part"] {
        assert_is_2020_12_schema(
            name,
            &engine.plan(name).unwrap().input_schema(DATE).unwrap(),
        );
    }
}

#[test]
fn every_decimal_string_field_has_explicit_format_marker() {
    let schema = load_api_schema();
    for field in ["numerator", "denominator"] {
        let d = &schema["$defs"]["Rational"]["properties"][field];
        assert_eq!(d["type"], "string");
        assert_eq!(d["format"], "lemma-decimal");
    }
    for def in ["Literal", "Scalar"] {
        for field in ["number", "measure", "ratio"] {
            let decimal = &schema["$defs"][def]["oneOf"]
                .as_array()
                .unwrap()
                .iter()
                .find_map(|s| s["properties"].get(field))
                .unwrap();
            let marker = if field == "number" {
                &decimal["format"]
            } else {
                &decimal["additionalProperties"]["format"]
            };
            assert_eq!(marker, "lemma-decimal");
        }
    }
}

#[test]
fn checked_in_schema_matches_generated() {
    let status = Command::new("cargo")
        .args(["run", "-p", "xtask", "--quiet", "--", "schema", "--check"])
        .current_dir(workspace_root())
        .status()
        .expect("spawn xtask schema --check");
    assert!(
        status.success(),
        "checked-in api.v1.json must match `cargo run -p xtask -- schema` output"
    );
}
#[test]
fn list_show_and_run_documents_validate_against_schema() {
    let engine = loaded("lists.lemma", LIST_SOURCE);
    let eur = |n: i32| InputValue::Amount(n.into(), "eur".into());
    let nested = data! {"own_cost":eur(1),"components":[{"own_cost":eur(2),"components":[{"own_cost":eur(3)}]}]};
    for (name, data) in [("coffee_order", data! {}), ("part", nested)] {
        let plan = engine.plan(name).unwrap();
        validate("Show", &plan.input_schema(DATE).unwrap());
        let answer = plan.evaluate(DATE, DATE, data).unwrap();
        validate("Answer", &to_value(&answer).unwrap());
        if name == "part" {
            assert_eq!(answer["unit_cost"].format(), Some("6 eur"))
        }
    }
}
#[test]
fn list_fixtures_match_engine_output_and_schema() {
    let engine = loaded(
        "coffee_order_lists.lemma",
        include_str!("fixtures/explain/lists_explain.lemma"),
    );
    let plan = engine.plan("coffee_order").unwrap();
    let answer = plan.evaluate(DATE, DATE, data! {}).unwrap();
    for (name, def, doc) in [
        (
            "show_minimal",
            "Show",
            loaded("sample.lemma", SAMPLE)
                .plan("sample")
                .unwrap()
                .input_schema(DATE)
                .unwrap(),
        ),
        ("show_list", "Show", plan.input_schema(DATE).unwrap()),
        ("response_list", "Answer", to_value(&answer).unwrap()),
        (
            "explanation_list",
            "ExplanationGraph",
            to_value(answer["selected"].explain()).unwrap(),
        ),
    ] {
        let path = format!("tests/fixtures/api/{name}.json");
        let fixture: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
        assert_eq!(fixture, doc, "{name}");
        validate(def, &fixture);
    }
}

#[test]
fn list_documents_carry_list_type_rows_and_structured_commands() {
    let engine = loaded("lists.lemma", LIST_SOURCE);
    let plan = engine.plan("coffee_order").unwrap();
    let show = plan.input_schema(DATE).unwrap();
    assert_eq!(
        show["properties"]["menu"]["x-lemma-type"]["key"],
        serde_json::json!({"fields": ["drink"]})
    );
    assert_eq!(
        show["properties"]["menu"]["x-lemma-type"]["element"]["kind"],
        "instance"
    );
    assert!(show["properties"]["fares"]["x-lemma-type"]
        .get("key")
        .is_none());
    let high = &show["x-lemma-rules"]["high_fares"]["branches"][0]["result"];
    assert_eq!(high["command"], "where");
    assert_eq!(high["args"][0]["type"], "comparison");
    assert_eq!(high["args"][0]["left"]["type"], "row_value");
    let by_price = &show["x-lemma-rules"]["by_price"]["branches"][0]["result"];
    assert_eq!(by_price["command"], "top");
    assert_eq!(by_price["list"]["command"], "sort");
    assert_eq!(by_price["list"]["direction"], "desc");

    let answer = plan.evaluate(DATE, DATE, data! {}).unwrap();
    assert_eq!(
        to_value(&answer["selected"]).unwrap(),
        json!({"value":{"type":"instance"},"violations":[]})
    );
    let graph = answer["selected"].explain();
    let selected = graph
        .iter()
        .find(|step| step.path() == "menu.2.drink")
        .unwrap();
    assert_eq!(selected.instance(), "menu.2");
    assert_eq!(selected.format(), Some("latte"));
    assert_eq!(
        answer.get("selected.drink").unwrap().format(),
        Some("latte")
    );
    assert_eq!(
        answer.get("high_fares.1").unwrap().format(),
        Some("120 eur")
    );
}

#[test]
fn diagnostics_reject_legacy_fields_and_mismatched_details() {
    let schema = load_api_schema();
    let validator = jsonschema::validator_for(&json!({
        "$schema":schema["$schema"], "$defs":schema["$defs"], "$ref":"#/$defs/Error"
    }))
    .unwrap();
    let error = Engine::new().plan("pricing").err().expect("unknown spec");
    let mut diagnostic = json!(error.diagnostics()[0]);
    assert!(validator.is_valid(&diagnostic));
    diagnostic["kind"] = json!("request");
    assert!(!validator.is_valid(&diagnostic));
    diagnostic.as_object_mut().unwrap().remove("kind");
    diagnostic["details"] = json!({"path":"quantity"});
    assert!(!validator.is_valid(&diagnostic));
    diagnostic["code"] = json!("invalid_range");
    assert!(!validator.is_valid(&diagnostic));
}
