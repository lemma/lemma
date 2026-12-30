#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn calendar_add_calendar_and_convert_to_months() {
    let code = r#"spec s
uses lemma units
data a: 1 year
data b: 6 month
rule total: (a + b) as month"#;
    let val = document::formatted(code, "s", "total");
    assert_eq!(val, "18 month");
}

#[test]
fn date_add_calendar_uses_exact_month_arithmetic() {
    let code = r#"spec s
uses lemma units
data start: 2024-01-31
rule end: start + 1 month"#;
    let val = document::formatted(code, "s", "end");
    assert_eq!(val, "2024-02-29T00:00:00Z");
}

#[test]
fn duration_and_calendar_addition_rejected() {
    let code = r#"spec s
uses lemma units
data a: 1 week
data b: 1 month
rule total: a + b"#;
    document::expect_plan_error(code, "Cannot add unrelated measures");
}

#[test]
fn calendar_to_duration_conversion_rejected() {
    let code = r#"spec s
uses lemma units
data c: 1 month
rule second: c as second as number"#;
    document::expect_plan_error(code, "different measure families");
}

#[test]
fn duration_typed_slot_rejects_calendar_default() {
    let code = r#"spec s
uses lemma units
data d: units.duration -> suggest 1 month"#;
    document::expect_plan_error(code, "Unit 'month' is for calendar data");
    document::expect_plan_error(code, "Valid 'duration' units are");
}

#[test]
fn weight_measure_calendar_default_lists_measure_units() {
    let code = r#"spec s
uses lemma units
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
data w: weight -> suggest 1 month"#;
    document::expect_plan_error(code, "Unit 'month' is for calendar data");
    document::expect_plan_error(code, "Valid 'weight' units are");
}

#[test]
fn text_calendar_default_suggests_quoted_text() {
    let code = r#"spec s
uses lemma units
data notes: text -> suggest 1 month"#;
    assert_eq!(
        document::load_planning_err(code),
        "source-1.lemma:41..59: Unit 'month' is for calendar data. This suggestion requires text. Use double quotes for a text suggestion."
    );
}
