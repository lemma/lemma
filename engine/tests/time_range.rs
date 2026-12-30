#![cfg(feature = "compiler")]

//! Time range: containment, span as duration, planning rejections.

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::InputValue;

const USES_UNITS: &str = "uses lemma units";

#[test]
fn declared_time_range_default_and_containment() {
    let code = r#"spec test
data window: time range -> suggest 09:00...17:00
rule inside: 12:30 in window
rule includes_start: 09:00 in window
rule upper_excluded: 17:00 in window"#;
    let answer = document::load_ok(code).evaluate("test","2026-03-07T12:00:00Z","2026-03-07T12:00:00Z", lemma_engine::data!{"window":InputValue::Time("09:00".into())..InputValue::Time("17:00".into())}).expect("evaluate");
    assert!(matches!(
        answer["inside"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(matches!(
        answer["includes_start"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(matches!(
        answer["upper_excluded"].value(),
        Some(lemma_engine::Value::Boolean(false))
    ));
}

#[test]
fn span_as_hours() {
    let code = format!(
        r#"spec test
{USES_UNITS}
rule span: (09:00...17:00) as hour as number"#
    );
    let out = document::formatted(&code, "test", "span");
    assert_eq!(out, "8");
}

#[test]
fn span_as_minutes() {
    let code = format!(
        r#"spec test
{USES_UNITS}
rule span: (09:00...17:00) as minute as number"#
    );
    let out = document::formatted(&code, "test", "span");
    assert_eq!(out, "480");
}

#[test]
fn rejects_bare_as_number() {
    let code = r#"spec test
rule bad: (09:00...17:00) as number"#;
    document::expect_plan_error(code, "as number");
}

#[test]
fn rejects_span_as_calendar_unit() {
    let code = format!(
        r#"spec test
{USES_UNITS}
rule bad: (09:00...17:00) as year as number"#
    );
    document::expect_plan_error(&code, "convert");
}

#[test]
fn rejects_mixed_timezones() {
    let code = r#"spec test
rule bad: 09:00Z...17:00+01:00"#;
    document::expect_plan_error(code, "timezone");
}

#[test]
fn reversed_clock_order_half_open_no_wraparound() {
    let code = format!(
        r#"spec test
{USES_UNITS}
rule span: (22:00...02:00) as hour as number
rule three_inside: 03:00 in 22:00...02:00
rule ten_inside: 10:00 in 22:00...02:00
rule midnight_outside: 01:00 in 22:00...02:00
rule late_outside: 23:00 in 22:00...02:00"#
    );
    let out = document::formatted(&code, "test", "span");
    assert_eq!(out, "20");
    assert!(document::eval_bool(&code, "test", "three_inside"));
    assert!(document::eval_bool(&code, "test", "ten_inside"));
    assert!(!document::eval_bool(&code, "test", "midnight_outside"));
    assert!(!document::eval_bool(&code, "test", "late_outside"));
}
