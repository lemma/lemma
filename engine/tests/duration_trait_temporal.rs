#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

const MONEY_TYPEDEF: &str = r#"
data money: measure
  -> unit eur: 1
"#;

#[test]
fn temporal_date_plus_duration() {
    let code = r#"spec test
uses lemma std
rule value: 2024-01-01T00:00:00Z + 2 hour"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "2024-01-01T02:00:00Z");
}

#[test]
fn temporal_date_minus_duration() {
    let code = r#"spec test
uses lemma std
rule value: 2024-01-01T01:00:00Z - 2 hour"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "2023-12-31T23:00:00Z");
}

#[test]
fn temporal_duration_plus_date() {
    let code = r#"spec test
uses lemma std
rule value: 2 hour + 2024-01-01T01:00:00Z"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "2024-01-01T03:00:00Z");
}

#[test]
fn temporal_time_plus_duration() {
    let code = r#"spec test
uses lemma std
rule value: 14:30:00 + 90 minute"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "16:00:00");
}

#[test]
fn temporal_time_minus_duration() {
    let code = r#"spec test
uses lemma std
rule value: 14:30:00 - 90 minute"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "13:00:00");
}

#[test]
fn temporal_past_keyword_still_builds_range() {
    let code = r#"spec test
uses lemma std
rule now: std.now
rule value: (past 7 day) as day as number"#;
    let answer = document::with_clock(code, "2026-03-08T12:00:00Z");
    let value = answer["value"].format().expect("span");
    assert_eq!(value, "7");
}

#[test]
fn temporal_future_keyword_still_builds_range() {
    let code = r#"spec test
uses lemma std
rule now: std.now
rule value: (future 2 hour) as minute"#;
    let answer = document::with_clock(code, "2026-03-08T12:00:00Z");
    document::assert_amount(&answer["value"], "minute", 120, 1);
}

#[test]
fn temporal_event_in_past_range() {
    let code = r#"spec test
uses lemma std
rule now: std.now
data event: 2026-03-05T12:00:00Z
rule ok: event in past 7 day"#;
    assert!(document::boolean_with_clock(
        &document::load_ok(code),
        "test",
        "ok",
        &document::instant(2026, 3, 8, 12, 0, 0)
    ));
}

#[test]
fn temporal_event_in_future_range() {
    let code = r#"spec test
uses lemma std
rule now: std.now
data event: 2026-03-08T13:30:00Z
rule ok: event in future 2 hour"#;
    assert!(document::boolean_with_clock(
        &document::load_ok(code),
        "test",
        "ok",
        &document::instant(2026, 3, 8, 12, 0, 0)
    ));
}

#[test]
fn temporal_explicit_now_minus_duration_range_span() {
    let code = r#"spec test
uses lemma std
rule value: (std.now - 7 day...std.now) as day as number"#;
    let answer = document::with_clock(code, "2026-03-08T12:00:00Z");
    let value = answer["value"].format().expect("span");
    assert_eq!(value, "7");
}

#[test]
fn temporal_explicit_now_minus_duration_range_contains_start_boundary() {
    let code = r#"spec test
uses lemma std
data event: 2026-03-01T12:00:00Z
rule ok: event in std.now - 7 day...std.now"#;
    assert!(document::boolean_with_clock(
        &document::load_ok(code),
        "test",
        "ok",
        &document::instant(2026, 3, 8, 12, 0, 0)
    ));
}

#[test]
fn temporal_explicit_now_minus_duration_range_excludes_end_boundary() {
    let code = r#"spec test
uses lemma std
data event: 2026-03-08T12:00:00Z
rule ok: event in std.now - 7 day...std.now"#;
    assert!(!document::boolean_with_clock(
        &document::load_ok(code),
        "test",
        "ok",
        &document::instant(2026, 3, 8, 12, 0, 0)
    ));
}

#[test]
fn temporal_explicit_now_minus_duration_range_rejects_just_outside_left() {
    let code = r#"spec test
uses lemma std
data event: 2026-03-01T11:59:59Z
rule ok: event in std.now - 7 day...std.now"#;
    assert!(!document::boolean_with_clock(
        &document::load_ok(code),
        "test",
        "ok",
        &document::instant(2026, 3, 8, 12, 0, 0)
    ));
}

#[test]
fn temporal_explicit_range_matches_past_keyword_for_inside_case() {
    let code = r#"spec test
uses lemma std
rule now: std.now
data event: 2026-03-05T12:00:00Z
rule past_check: event in past 7 day
rule range_check: event in std.now - 7 day...std.now"#;
    let now = document::instant(2026, 3, 8, 12, 0, 0);
    let past_check =
        document::boolean_with_clock(&document::load_ok(code), "test", "past_check", &now);
    let range_check =
        document::boolean_with_clock(&document::load_ok(code), "test", "range_check", &now);
    assert_eq!(past_check, range_check);
    assert!(past_check);
}

#[test]
fn temporal_explicit_range_matches_past_keyword_for_outside_case() {
    let code = r#"spec test
uses lemma std
rule now: std.now
data event: 2026-02-28T11:59:59Z
rule past_check: event in past 7 day
rule range_check: event in std.now - 7 day...std.now"#;
    let now = document::instant(2026, 3, 8, 12, 0, 0);
    let past_check =
        document::boolean_with_clock(&document::load_ok(code), "test", "past_check", &now);
    let range_check =
        document::boolean_with_clock(&document::load_ok(code), "test", "range_check", &now);
    assert_eq!(past_check, range_check);
    assert!(!past_check);
}

#[test]
fn temporal_calendar_future_behavior_remains_independent() {
    let code = r#"spec test
uses lemma std
rule now: std.now
data event: 2026-04-01T12:00:00Z
rule ok: event in future 1 month"#;
    assert!(document::boolean_with_clock(
        &document::load_ok(code),
        "test",
        "ok",
        &document::instant(2026, 3, 8, 12, 0, 0)
    ));
}

#[test]
fn temporal_date_plus_unrelated_measure_rejected() {
    let code = format!(
        r#"spec test
uses lemma std
{money}
rule value: 2024-01-01 + 2 eur"#,
        money = MONEY_TYPEDEF
    );
    document::expect_plan_error_insensitive(code, "date");
}

#[test]
fn temporal_time_plus_unrelated_measure_rejected() {
    let code = format!(
        r#"spec test
uses lemma std
{money}
rule value: 14:30:00 + 2 eur"#,
        money = MONEY_TYPEDEF
    );
    document::expect_plan_error_insensitive(code, "time");
}

#[test]
fn temporal_past_uses_standard_duration() {
    let code = r#"spec test
uses lemma std
rule now: std.now
rule value: past 7 day"#;
    let answer = document::with_clock(code, "2026-03-08T12:00:00Z");
    assert!(matches!(
        answer["value"].value(),
        Some(lemma_engine::Value::Range(_))
    ));
    assert_eq!(
        answer["value"].format(),
        Some("2026-03-01T12:00:00Z...2026-03-08T12:00:00Z")
    );
}

#[test]
fn temporal_explicit_now_minus_duration_range_uses_standard_duration() {
    let code = r#"spec test
uses lemma std
rule value: std.now - 7 day...std.now"#;
    let answer = document::with_clock(code, "2026-03-08T12:00:00Z");
    assert!(matches!(
        answer["value"].value(),
        Some(lemma_engine::Value::Range(_))
    ));
    assert_eq!(
        answer["value"].format(),
        Some("2026-03-01T12:00:00Z...2026-03-08T12:00:00Z")
    );
}
