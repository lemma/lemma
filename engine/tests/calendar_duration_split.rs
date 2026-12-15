#![cfg(feature = "compiler")]

include!("support/unavailable.rs");
#[path = "support/document.rs"]
pub mod document;

unavailable! { fixtures;
use indexmap::IndexMap;
use lemma::DateTimeValue;
use lemma::Engine;
use std::path::PathBuf;
use std::sync::Arc;

fn source() -> lemma::SourceType {
    lemma::SourceType::Path(Arc::new(PathBuf::from("test.lemma")))
}

fn eval_rule(code: &str, spec_name: &str, rule_name: &str) -> String {
    let mut engine = Engine::new();
    engine
        .load([(source(), code.to_string())])
        .expect("Should parse and plan");
    let now = DateTimeValue::now();
    let response = engine
        .evaluate(None, spec_name, Some(&now), IndexMap::new(), None, false)
        .expect("Should evaluate");
    response
        .results
        .get(rule_name)
        .unwrap_or_else(|| panic!("Rule '{}' not found", rule_name))
        .result()
        .expect("result")
        .to_string()
}

fn expect_plan_error(code: &str, expected_fragment: &str) {
    let mut engine = Engine::new();
    let result = engine.load([(source(), code.to_string())]);
    assert!(result.is_err(), "Expected planning error");
    let combined = result
        .unwrap_err()
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join("; ");
    assert!(
        combined.contains(expected_fragment),
        "Expected error containing '{}', got: {}",
        expected_fragment,
        combined
    );
}
}
#[test]
fn calendar_add_calendar_and_convert_to_months() {
    let code = r#"spec s
uses lemma std
data a: 1 year
data b: 6 month
rule total: (a + b) as month"#;
    let val = document::formatted(code, "s", "total");
    assert_eq!(val, "18 month");
}

#[test]
fn date_add_calendar_uses_exact_month_arithmetic() {
    let code = r#"spec s
uses lemma std
data start: 2024-01-31
rule end: start + 1 month"#;
    let val = document::formatted(code, "s", "end");
    assert_eq!(val, "2024-02-29T00:00:00Z");
}

#[test]
fn duration_and_calendar_addition_rejected() {
    let code = r#"spec s
uses lemma std
data a: 1 week
data b: 1 month
rule total: a + b"#;
    document::expect_plan_error(code, "Cannot add unrelated measure types");
}

#[test]
fn calendar_to_duration_conversion_rejected() {
    let code = r#"spec s
uses lemma std
data c: 1 month
rule second: c as second as number"#;
    document::expect_plan_error(code, "different measure families");
}

#[test]
fn duration_typed_slot_rejects_calendar_default() {
    let code = r#"spec s
uses lemma std
data d: std.duration -> suggest 1 month"#;
    document::expect_plan_error(code, "Unit 'month' is for calendar data");
    document::expect_plan_error(code, "Valid 'duration' units are");
}

#[test]
fn weight_measure_calendar_default_lists_measure_units() {
    let code = r#"spec s
uses lemma std
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
data w: weight -> suggest 1 month"#;
    document::expect_plan_error(code, "Unit 'month' is for calendar data");
    document::expect_plan_error(code, "Valid 'weight' units are");
}

#[test]
fn text_calendar_default_suggests_quoted_text() {
    let code = r#"spec s
uses lemma std
data notes: text -> suggest 1 month"#;
    document::expect_plan_error(code, "Unit 'month' is for calendar data");
    document::expect_plan_error(code, "double quotes");
}
