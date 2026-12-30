#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

const MONEY_TYPEDEF: &str = r#"
data money: measure
  -> unit eur: 1
"#;

#[test]
fn anon_date_range_to_hours() {
    let code = r#"spec test
uses lemma units
rule value: (2024-01-01...2024-01-02) as hour as number"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "24");
}

#[test]
fn anon_date_range_to_minutes() {
    let code = r#"spec test
uses lemma units
rule value: (2024-01-01...2024-01-02) as minute"#;
    let answer = document::load_ok(code)
        .evaluate(
            "test",
            "2026-03-08T12:00:00Z",
            "2026-03-08T12:00:00Z",
            lemma_engine::data! {},
        )
        .expect("evaluate");
    document::assert_amount(&answer["value"], "minute", 1440, 1);
}

#[test]
fn anon_date_range_compare_named_duration() {
    let code = r#"spec test
uses lemma units
rule ok: (2024-01-01...2024-01-02) >= 12 hour"#;
    assert!(document::boolean_at(
        &document::load_ok(code),
        "test",
        "ok",
        "2026-03-08T12:00:00Z"
    ));
}

#[test]
fn anon_date_range_compare_named_duration_equal() {
    let code = r#"spec test
uses lemma units
rule ok: (2024-01-01...2024-01-02) >= 1 day"#;
    assert!(document::boolean_at(
        &document::load_ok(code),
        "test",
        "ok",
        "2026-03-08T12:00:00Z"
    ));
}

#[test]
fn anon_sum_of_two_date_ranges_to_named_duration() {
    let code = r#"spec test
uses lemma units
rule value: ((2024-01-01...2024-01-02) + (2024-01-02...2024-01-03)) as hour as number"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "48");
}

#[test]
fn anon_date_range_plus_named_duration() {
    let code = r#"spec test
uses lemma units
rule value: ((2024-01-01...2024-01-02) + 2 hour) as hour as number"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "26");
}

#[test]
fn anon_named_duration_plus_date_range() {
    let code = r#"spec test
uses lemma units
rule value: (2 hour + (2024-01-01...2024-01-02)) as hour as number"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "26");
}

#[test]
fn anon_number_times_date_range() {
    let code = r#"spec test
uses lemma units
rule value: (2 * (2024-01-01...2024-01-02 as hour)) as hour as number"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "48");
}

#[test]
fn anon_datetime_minus_time_requires_explicit_time_conversion() {
    let code = r#"spec test
uses lemma units
rule value: (2024-01-01T03:30:00Z - 01:00:00) as minute"#;
    assert_eq!(document::load_err(code), "source-1.lemma:40..71: Cannot subtract a date and a time. Convert the date with 'as time' to compare clock times.");
    let explicit = code.replace("03:30:00Z", "03:30:00Z as time");
    let answer = document::evaluate(&explicit, "test");
    document::assert_amount(&answer["value"], "minute", 150, 1);
}

#[test]
fn anon_time_minus_time_is_a_duration() {
    let code = r#"spec test
uses lemma units
rule value: (14:30:00 - 13:00:00) as minute"#;
    document::assert_amount(&document::evaluate(code, "test")["value"], "minute", 90, 1);
}

#[test]
fn anon_reversed_date_range_span_is_absolute_hours() {
    let code = r#"spec test
uses lemma units
rule value: (2024-01-02...2024-01-01) as hour as number"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "24");
}

#[test]
fn anon_explicit_temporal_window_plus_named_duration() {
    let code = r#"spec test
uses lemma units
rule value: ((now - 7 day...now) + 2 hour) as hour as number"#;
    let answer = document::with_clock(code, "2026-03-08T12:00:00Z");
    let value = answer["value"].format().expect("span");
    assert_eq!(value, "170");
}

#[test]
fn anon_date_range_to_unrelated_unit_rejected() {
    let code = format!(
        r#"spec test
uses lemma units
{money}
rule value: (2024-01-01...2024-01-02) as eur"#,
        money = MONEY_TYPEDEF
    );
    document::expect_plan_error_insensitive(code, "convert");
}

#[test]
fn anon_date_range_compare_to_bare_number_rejected() {
    let code = r#"spec test
uses lemma units
rule ok: (2024-01-01...2024-01-02) > 5"#;
    document::expect_plan_error_insensitive(code, "number");
}

#[test]
fn date_range_sum_promotes_to_duration_and_strips_to_canonical_seconds() {
    // `(range + range)` produces a duration-decomp measure. Chained `as second as number`
    // yields canonical second (2 day = 172800 second).
    let code = r#"spec test
uses lemma units
rule value: ((2024-01-01...2024-01-02) + (2024-01-02...2024-01-03)) as second as number"#;
    let value = document::formatted_at(code, "test", "value", "2026-03-08T12:00:00Z");
    assert_eq!(value, "172800");
}

#[test]
fn anon_result_compare_to_unrelated_measure_rejected() {
    let code = format!(
        r#"spec test
uses lemma units
{money}
rule ok: ((2024-01-01...2024-01-02) + (2024-01-02...2024-01-03)) > 5 eur"#,
        money = MONEY_TYPEDEF
    );
    document::expect_plan_error_insensitive(code, "unrelated");
}

#[test]
fn anon_result_plus_unrelated_measure_rejected() {
    let code = format!(
        r#"spec test
uses lemma units
{money}
rule value: (2024-01-01...2024-01-02) + 5 eur"#,
        money = MONEY_TYPEDEF
    );
    document::expect_plan_error_insensitive(code, "date range");
}
