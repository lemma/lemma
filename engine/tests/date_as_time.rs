#![cfg(feature = "compiler")]

//! `date as time` and `date in time range` sugar.

#[path = "support/document.rs"]
pub mod document;

fn effective_at(hour: u32, minute: u32) -> String {
    document::instant(2026, 3, 7, hour, minute, 0)
}

fn eval_bool(code: &str, rule: &str, clock: &str) -> bool {
    let data = lemma_engine::data! {
    "std.now":lemma_engine::InputValue::Date(clock.into()),
    "shift":lemma_engine::InputValue::Range(Box::new((lemma_engine::InputValue::Time("09:00".into()),lemma_engine::InputValue::Time("17:00".into()))))
    };
    document::boolean_with_data(&document::load_ok(code), "test", rule, "2026-03-07", data)
}
#[test]
fn now_as_time_projects_clock() {
    let code = r#"spec test
uses lemma std
rule clock: std.now as time"#;
    let out = document::with_clock(code, &effective_at(14, 30))["clock"]
        .format()
        .unwrap()
        .to_owned();
    assert_eq!(out, "14:30:00Z");
}

#[test]
fn date_only_as_time_is_midnight() {
    let code = r#"spec test
rule clock: 2024-06-01 as time"#;
    let out = document::formatted_at(code, "test", "clock", &effective_at(12, 0));
    assert_eq!(out, "00:00:00Z");
}

#[test]
fn datetime_literal_as_time_projects_the_utc_instant() {
    let code = r#"spec test
rule clock: 2024-06-01T09:15:00+02:00 as time"#;
    let out = document::formatted_at(code, "test", "clock", &effective_at(12, 0));
    assert_eq!(out, "07:15:00Z");
}

#[test]
fn now_as_time_in_shift() {
    let code = r#"spec test
uses lemma std
data shift: time range
rule in_evening: std.now as time in shift"#;

    assert!(eval_bool(code, "in_evening", &effective_at(12, 0)));
    assert!(!eval_bool(code, "in_evening", &effective_at(18, 0)));
}

#[test]
fn now_in_shift_sugar() {
    let code = r#"spec test
uses lemma std
data shift: time range
rule in_evening: std.now in shift"#;

    assert!(eval_bool(code, "in_evening", &effective_at(12, 0)));
    assert!(!eval_bool(code, "in_evening", &effective_at(18, 0)));
}

#[test]
fn date_literal_in_time_range_uses_midnight() {
    let code = r#"spec test
rule early: 2024-06-01 in 00:00...01:00
rule late: 2024-06-01 in 09:00...17:00"#;
    assert!(document::boolean_at(
        &document::load_ok(code),
        "test",
        "early",
        &effective_at(12, 0)
    ));
    assert!(!document::boolean_at(
        &document::load_ok(code),
        "test",
        "late",
        &effective_at(12, 0)
    ));
}

#[test]
fn time_as_time_is_identity() {
    let code = r#"spec test
rule clock: 09:30:00 as time"#;
    let out = document::formatted_at(code, "test", "clock", &effective_at(12, 0));
    assert_eq!(out, "09:30:00Z");
}
