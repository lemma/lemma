#![cfg(feature = "compiler")]

//! Tests for Measure/Measure and Duration/Duration arithmetic result types,
//! Measure*Measure / Duration*Duration rejection, and `as number` conversion.

#[path = "support/document.rs"]
pub mod document;

// ═══════════════════════════════════════════════════════════════════
// Measure / Measure → Number
// ═══════════════════════════════════════════════════════════════════
#[test]
fn measure_divide_measure_same_type_returns_number() {
    let code = r#"spec t
uses lemma units
data money: measure -> unit eur: 1.00
data a: 10 eur
data b: 5 eur
rule result: a / b"#;
    let val = document::formatted(code, "t", "result");
    assert_eq!(val, "2", "10 eur / 5 eur = 2 (dimensionless), got: {}", val);
}

#[test]
fn measure_divide_measure_result_is_not_measure() {
    let code = r#"spec t
uses lemma units
data money: measure -> unit eur: 1.00
data a: 10 eur
data b: 5 eur
rule result: a / b"#;
    let answer = document::evaluate(code, "t");
    assert_eq!(answer["result"], 2);
}

// ═══════════════════════════════════════════════════════════════════
// Measure * Measure → rejected by planner
// ═══════════════════════════════════════════════════════════════════

#[test]
fn measure_multiply_measure_same_family_rejected_by_planner() {
    let err = document::load_err(
        r#"spec t
uses lemma units
data money: measure -> unit eur: 1.00
data a: 10 eur
data b: 5 eur
rule result: a * b"#,
    );
    assert!(
        err.contains("anonymous intermediate"),
        "Measure * Measure should be rejected as anonymous intermediate, got: {err}"
    );
}

#[test]
fn measure_multiply_measure_via_as_number_allowed() {
    let code = r#"spec t
uses lemma units
data money: measure -> unit eur: 1.00
data a: 10 eur
data b: 5 eur
rule result: (a as eur as number) * (b as eur as number)"#;
    let val = document::formatted(code, "t", "result");
    assert_eq!(val, "50", "10 * 5 = 50, got: {}", val);
}

// ═══════════════════════════════════════════════════════════════════
// Duration / Duration → Number
// ═══════════════════════════════════════════════════════════════════

#[test]
fn duration_divide_duration_returns_number() {
    let code = r#"spec t
uses lemma units
data a: 10 hour
data b: 5 hour
rule result: a / b"#;
    let val = document::formatted(code, "t", "result");
    assert_eq!(val, "2", "10 hour / 5 hour = 2, got: {}", val);
}

#[test]
fn duration_divide_duration_cross_unit_returns_number() {
    let code = r#"spec t
uses lemma units
data a: 2 hour
data b: 30 minute
rule result: a / b"#;
    let val = document::formatted(code, "t", "result");
    assert_eq!(val, "4", "2 hour / 30 minute = 4, got: {}", val);
}

#[test]
fn duration_divide_duration_result_is_not_duration() {
    let code = r#"spec t
uses lemma units
data a: 10 hour
data b: 5 hour
rule result: a / b"#;
    let answer = document::evaluate(code, "t");
    assert_eq!(answer["result"], 2);
}

// ═══════════════════════════════════════════════════════════════════
// Duration * Duration → rejected by planner
// ═══════════════════════════════════════════════════════════════════

#[test]
fn duration_multiply_duration_rejected_by_planner() {
    let err = document::load_err(
        r#"spec t
uses lemma units
data a: 5 hour
data b: 3 hour
rule result: a * b"#,
    );
    assert!(
        err.contains("anonymous intermediate") || err.contains("Cannot apply"),
        "Duration * Duration should be rejected at plan time, got: {err}"
    );
}

// ═══════════════════════════════════════════════════════════════════
// Number / Duration → Number (not Duration)
// ═══════════════════════════════════════════════════════════════════

#[test]
fn number_divide_duration_rejected_when_inverse_unresolved() {
    let err = document::load_err(
        r#"spec t
data elapsed: measure
  -> unit hour: 3600
  -> unit second: 1
data n: 10
data d: 5 hour
rule result: n / d"#,
    );
    assert!(
        err.to_lowercase().contains("anonymous")
            || err.to_lowercase().contains("unresolved")
            || err.to_lowercase().contains("named"),
        "number / duration with no inverse type in scope must be rejected, got: {err}"
    );
}

#[test]
fn number_divide_duration_promotes_to_frequency_when_in_scope() {
    let code = r#"spec t
uses lemma units
data n: 10
data d: 5 second
rule result: n / d"#;
    let answer = document::evaluate(code, "t");
    document::assert_amount(&answer["result"], "hertz", 2, 1);
}

#[test]
fn number_divide_measure_cancels_when_multiplied_by_measure() {
    let code = r#"spec t
data elapsed: measure
  -> unit hour: 3600
  -> unit second: 1
data n: 10
data d: 5 hour
data e: 2 hour
rule result: (n / d) * e"#;
    let val = document::formatted(code, "t", "result");
    assert_eq!(val, "4", "(10 / 5 hour) * 2 hour = 4, got: {}", val);
}

#[test]
fn number_multiply_duration_returns_duration() {
    let code = r#"spec t
uses lemma units
data n: 3
data d: 5 hour
rule result: n * d"#;
    let answer = document::evaluate(code, "t");
    document::assert_amount(&answer["result"], "hour", 15, 1);
}

// ═══════════════════════════════════════════════════════════════════
// Duration op Number → Duration (regression guard)
// ═══════════════════════════════════════════════════════════════════

#[test]
fn duration_divide_number_returns_duration() {
    let code = r#"spec t
uses lemma units
data d: 10 hour
data n: 2
rule result: d / n"#;
    let answer = document::evaluate(code, "t");
    document::assert_amount(&answer["result"], "hour", 5, 1);
}

#[test]
fn duration_modulo_number_rejected_by_planner() {
    let err = document::load_err(
        r#"spec t
uses lemma units
data d: 7 hour
data n: 3
rule result: d mod n"#,
    );
    assert!(
        err.to_lowercase().contains("modulo") || err.to_lowercase().contains("as number"),
        "duration mod number must be rejected at plan time, got: {err}"
    );
}

// ═══════════════════════════════════════════════════════════════════
// Measure ^ Ratio and Measure mod Ratio → rejected (crash prevention)
// ═══════════════════════════════════════════════════════════════════

#[test]
fn measure_power_ratio_rejected_by_planner() {
    let err = document::load_err(
        r#"spec t
uses lemma units
data money: measure -> unit eur: 1.00
data a: 100 eur
data r: 50%
rule result: a ^ r"#,
    );
    assert!(
        err.contains("as number")
            || err.contains("Cannot raise")
            || err.contains("Cannot apply")
            || err.contains("ratio"),
        "Measure ^ Ratio should be rejected at plan time, got: {err}"
    );
}

#[test]
fn measure_modulo_ratio_rejected_by_planner() {
    let err = document::load_err(
        r#"spec t
uses lemma units
data money: measure -> unit eur: 1.00
data a: 100 eur
data r: 25%
rule result: a mod r"#,
    );
    assert!(
        err.to_lowercase().contains("modulo"),
        "Measure mod Ratio should be rejected at plan time, got: {err}"
    );
}

// ═══════════════════════════════════════════════════════════════════
// `as number` conversion
// ═══════════════════════════════════════════════════════════════════

#[test]
fn measure_as_number_strips_unit() {
    let code = r#"spec t
uses lemma units
data money: measure -> unit eur: 1.00
data a: 10 eur
rule result: a as eur as number"#;
    let val = document::formatted(code, "t", "result");
    assert_eq!(val, "10", "10 eur as number = 10, got: {}", val);
}

#[test]
fn duration_as_number_strips_unit() {
    let code = r#"spec t
uses lemma units
data d: 5 hour
rule result: d as hour as number"#;
    let val = document::formatted(code, "t", "result");
    assert_eq!(val, "5", "5 hour as number = 5, got: {}", val);
}

#[test]
fn ratio_as_number_strips_unit() {
    let code = r#"spec t
uses lemma units
data r: 25%
rule result: r as number"#;
    let val = document::formatted(code, "t", "result");
    assert_eq!(val, "0.25", "25% as number = 0.25, got: {}", val);
}

#[test]
fn half_percent_as_number_is_five_thousandths() {
    let code = r#"spec t
rule result: 0.5% as number"#;
    let val = document::formatted(code, "t", "result");
    assert_eq!(val, "0.005", "0.5% as number = 0.005, got: {}", val);
}
