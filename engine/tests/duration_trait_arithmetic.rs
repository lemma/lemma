#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

const MONEY_TYPEDEF: &str = r#"
data money: measure
  -> unit eur: 1
"#;

#[test]
fn arith_add_mixed_aliases() {
    let code = r#"spec test
uses lemma units
rule value: (2 hour + 30 minute) as minute"#;
    let value = document::formatted(code, "test", "value");
    assert_eq!(value, "150 minute");
}

#[test]
fn arith_subtract_mixed_aliases() {
    let code = r#"spec test
uses lemma units
rule value: (2 hour - 30 minute) as minute"#;
    let value = document::formatted(code, "test", "value");
    assert_eq!(value, "90 minute");
}

#[test]
fn arith_negative_duration_result() {
    let code = r#"spec test
uses lemma units
rule value: (30 minute - 2 hour) as minute"#;
    let value = document::formatted(code, "test", "value");
    assert_eq!(value, "-90 minute");
}

#[test]
fn arith_duration_times_number() {
    let code = r#"spec test
uses lemma units
rule value: (2 hour * 3) as hour as number"#;
    let value = document::formatted(code, "test", "value");
    assert_eq!(value, "6");
}

#[test]
fn arith_number_times_duration() {
    let code = r#"spec test
uses lemma units
rule value: (3 * 2 hour) as hour as number"#;
    let value = document::formatted(code, "test", "value");
    assert_eq!(value, "6");
}

#[test]
fn arith_duration_divided_by_number() {
    let code = r#"spec test
uses lemma units
rule value: (2 hour / 2) as minute"#;
    let answer = document::evaluate(code, "test");
    document::assert_amount(&answer["value"], "minute", 60, 1);
}

#[test]
fn arith_duration_divided_by_duration_yields_number() {
    let code = r#"spec test
uses lemma units
rule value: 2 hour / 30 minute"#;
    assert_eq!(document::evaluate(code, "test")["value"], 4);
}

#[test]
fn arith_named_duration_compare_same_alias_family() {
    let code = r#"spec test
uses lemma units
rule ok: 2 hour > 90 minute"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn arith_named_duration_compare_equal_after_conversion() {
    let code = r#"spec test
uses lemma units
rule ok: 2 hour >= 120 minute"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn arith_number_cast_to_duration_for_comparison() {
    let code = r#"spec test
uses lemma units
data threshold: 1.5
rule ok: (2 hour as hour as number) > threshold"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn arith_named_duration_compare_to_bare_number_rejected() {
    let code = r#"spec test
uses lemma units
rule ok: 2 hour > 5"#;
    document::expect_plan_error_insensitive(code, "number");
}

#[test]
fn arith_named_duration_plus_calendar_rejected() {
    let code = r#"spec test
uses lemma units
rule value: 2 hour + 3 month"#;
    document::expect_plan_error_insensitive(code, "calendar");
}

#[test]
fn arith_named_duration_plus_unrelated_measure_rejected() {
    let code = format!(
        r#"spec test
uses lemma units
{money}
rule value: 2 hour + 5 eur"#,
        money = MONEY_TYPEDEF
    );
    document::expect_plan_error_insensitive(code, "unrelated");
}

#[test]
fn arith_named_duration_cast_to_unrelated_unit_rejected() {
    let code = format!(
        r#"spec test
uses lemma units
{money}
data elapsed: units.duration
data d: elapsed -> suggest 2 hour
rule value: d as eur"#,
        money = MONEY_TYPEDEF
    );
    document::expect_plan_error_insensitive(code, "different measure families");
}

#[test]
fn arith_bare_number_not_implicitly_duration_compatible() {
    let code = r#"spec test
uses lemma units
data threshold: 1.5
rule ok: 2 hour > threshold"#;
    document::expect_plan_error_insensitive(code, "Cannot compare");
}
