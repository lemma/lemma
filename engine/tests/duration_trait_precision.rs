#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn precision_duration_microsecond_addition_exact() {
    let code = r#"spec test
uses lemma std
rule value: ((1 microsecond + 999 microsecond) as millisecond)"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "1 millisecond");
}

#[test]
fn precision_duration_microsecond_to_millisecond_fraction() {
    let code = r#"spec test
uses lemma std
rule value: 1500 microsecond as millisecond"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "1.5 millisecond");
}

#[test]
fn precision_second_to_millisecond_exact() {
    let code = r#"spec test
uses lemma std
rule value: 0.001 second as millisecond"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "1 millisecond");
}

#[test]
fn precision_datetime_range_to_microseconds() {
    let code = r#"spec test
uses lemma std
rule value: (2024-01-01T00:00:00.000001Z...2024-01-01T00:00:00.000003Z) as microsecond"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "2 microsecond");
}

#[test]
fn precision_reversed_datetime_range_span_is_absolute_microseconds() {
    let code = r#"spec test
uses lemma std
rule value: (2024-01-01T00:00:00.000003Z...2024-01-01T00:00:00.000001Z) as microsecond"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "2 microsecond");
}

#[test]
fn precision_time_minus_time_keeps_microsecond() {
    let code = r#"spec test
uses lemma std
rule value: (00:00:00.000001 - 00:00:00.000000) as microsecond"#;
    document::assert_amount(
        &document::evaluate(code, "test")["value"],
        "microsecond",
        1,
        1,
    );
}

#[test]
fn precision_datetime_plus_microsecond() {
    let code = r#"spec test
uses lemma std
rule value: 2024-01-01T00:00:00.000001Z + 1 microsecond"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "2024-01-01T00:00:00.000002Z");
}

#[test]
fn precision_datetime_crosses_second_boundary_exactly() {
    let code = r#"spec test
uses lemma std
rule value: 2024-01-01T00:00:00.999999Z + 2 microsecond"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "2024-01-01T00:00:01.000001Z");
}

#[test]
fn precision_past_one_microsecond_includes_exact_left_boundary() {
    let code = r#"spec test
uses lemma std
rule now: std.now
data event: 2026-03-08T12:00:00.000001Z
rule ok: event in past 1 microsecond"#;
    assert!(document::boolean_with_clock(
        &document::load_ok(code),
        "test",
        "ok",
        "2026-03-08T12:00:00.000002Z"
    ));
}

#[test]
fn precision_explicit_now_minus_one_microsecond_range_includes_start() {
    let code = r#"spec test
uses lemma std
data event: 2026-03-08T12:00:00.000001Z
rule ok: event in std.now - 1 microsecond...std.now"#;
    assert!(document::boolean_with_clock(
        &document::load_ok(code),
        "test",
        "ok",
        "2026-03-08T12:00:00.000002Z"
    ));
}

#[test]
fn precision_explicit_now_minus_one_microsecond_range_excludes_just_outside() {
    let code = r#"spec test
uses lemma std
data event: 2026-03-08T12:00:00.000000Z
rule ok: event in std.now - 1 microsecond...std.now"#;
    assert!(!document::boolean_with_clock(
        &document::load_ok(code),
        "test",
        "ok",
        "2026-03-08T12:00:00.000002Z"
    ));
}

#[test]
fn precision_future_one_microsecond_includes_upper_boundary() {
    let code = r#"spec test
uses lemma std
rule now: std.now
data event: 2026-03-08T12:00:00.000001Z
rule ok: event in future 1 microsecond"#;
    let engine = document::load_ok(code);
    assert!(!document::boolean_with_clock(
        &engine,
        "test",
        "ok",
        "2026-03-08T11:59:59.999999Z"
    ));
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "ok",
        "2026-03-08T12:00:00.000000Z"
    ));
}

#[test]
fn precision_time_literal_without_subseconds_is_still_compatible() {
    let code = r#"spec test
uses lemma std
rule value: 14:30:00 + 1 microsecond"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "14:30:00.000001");
}
