#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::InputValue;

#[test]
fn containment_inside_band() {
    let code = r#"spec age_band
uses lemma units
data age: 25 year
rule ok: age in 18 year...67 year"#;
    assert!(document::eval_bool(code, "age_band", "ok"));
}

#[test]
fn containment_half_open_upper() {
    let code = r#"spec age_band
uses lemma units
data age: 67 year
rule ok: age in 18 year...67 year"#;
    assert!(!document::eval_bool(code, "age_band", "ok"));
}

#[test]
fn containment_mixed_calendar_units() {
    let code = r#"spec mixed
uses lemma units
data age: 18 month
rule ok: age in 1 year...2 year"#;
    assert!(document::eval_bool(code, "mixed", "ok"));
}

#[test]
fn data_default_calendar_range() {
    let code = r#"spec band
uses lemma units
data band: units.calendar range -> suggest 18 year...67 year
rule span: 30 year in band"#;
    let answer = document::load_ok(code).evaluate("band","2026-03-07T12:00:00Z","2026-03-07T12:00:00Z", lemma_engine::data!{"band":InputValue::Amount(18.into(),"year".into())..InputValue::Amount(67.into(),"year".into())}).expect("evaluate");
    assert!(matches!(
        answer["span"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn reject_range_default_on_calendar_measure() {
    let code = r#"spec bad
uses lemma units
data band: units.calendar -> suggest 18 year...67 year"#;
    document::expect_plan_error_insensitive(code, "suggest");
}

#[test]
fn reject_minimum_with_range_default_on_calendar_measure() {
    let code = r#"spec bad
uses lemma units
data band: units.calendar
  -> minimum 21 year
  -> suggest 18 year...67 year"#;
    document::expect_plan_error_insensitive(code, "suggest");
}

#[test]
fn range_plus_calendar_shifts_upper() {
    let code = r#"spec shift
uses lemma units
rule shifted: (18 year...67 year) + 2 year"#;
    assert_eq!(
        document::formatted(code, "shift", "shifted"),
        "18 year...69 year"
    );
}

#[test]
fn compare_span_against_calendar_scalar() {
    let code = r#"spec compare
uses lemma units
rule ok: (18 year...67 year) >= 5 year"#;
    assert!(document::eval_bool(code, "compare", "ok"));
}

#[test]
fn bare_number_range_unchanged() {
    let code = r#"spec nums
rule r: 15 in 12...18"#;
    assert!(document::eval_bool(code, "nums", "r"));
}

#[test]
fn reject_mixed_calendar_and_duration_units() {
    let code = r#"spec bad
uses lemma units
rule bad: 12 year...7 day"#;
    document::expect_plan_error_insensitive(code, "range");
}

#[test]
fn reject_date_and_calendar_endpoints() {
    let code = r#"spec bad
uses lemma units
rule bad: 2024-01-01...18 year"#;
    document::expect_plan_error_insensitive(code, "range");
}
