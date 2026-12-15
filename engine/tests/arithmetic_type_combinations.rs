#![cfg(feature = "compiler")]

//! Comprehensive tests for arithmetic type combinations.
//!
//! Tests every allowed and disallowed combination of types across all
//! arithmetic operators (+, -, *, /, %, ^), verifying both that valid
//! combinations produce the correct result type and that invalid
//! combinations are rejected during validation.

#[path = "support/document.rs"]
pub mod document;

fn assert_money(outcome: &lemma_engine::Outcome, expected: i64) {
    let Some(lemma_engine::Value::Amount(amount, dimensions)) = outcome.value() else {
        panic!("expected {expected} eur, got {outcome:?}");
    };
    assert_eq!(dimensions.len(), 1);
    assert_eq!(dimensions[0].1, 1);
    assert!(
        lemma_engine::Value::Number(amount) == rust_decimal::Decimal::from(expected),
        "expected {expected} eur, got {outcome:?}"
    );
}

#[test]
fn number_add_number() {
    let code = r#"spec t
uses lemma std
data a: 10
data b: 3
rule result: a + b"#;
    let answer = document::evaluate(code, "t");
    assert_eq!(answer["result"], 13);
}

#[test]
fn number_subtract_number() {
    let code = r#"spec t
uses lemma std
data a: 10
data b: 3
rule result: a - b"#;
    let answer = document::evaluate(code, "t");
    assert_eq!(answer["result"], 7);
}

#[test]
fn number_multiply_number() {
    let code = r#"spec t
uses lemma std
data a: 10
data b: 3
rule result: a * b"#;
    let answer = document::evaluate(code, "t");
    assert_eq!(answer["result"], 30);
}

#[test]
fn number_divide_number() {
    let code = r#"spec t
uses lemma std
data a: 12
data b: 4
rule result: a / b"#;
    let answer = document::evaluate(code, "t");
    assert_eq!(answer["result"], 3);
}

#[test]
fn number_modulo_number() {
    let code = r#"spec t
uses lemma std
data a: 10
data b: 3
rule result: a mod b"#;
    let answer = document::evaluate(code, "t");
    assert_eq!(answer["result"], 1);
}

#[test]
fn number_power_number() {
    let code = r#"spec t
uses lemma std
data a: 2
data b: 3
rule result: a ^ b"#;
    let answer = document::evaluate(code, "t");
    assert_eq!(answer["result"], 8);
}

// ═══════════════════════════════════════════════════════════════════
// Measure with Number: add/subtract require explicit conversion (as unit)
// ═══════════════════════════════════════════════════════════════════

#[test]
fn measure_add_number_rejected() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data price: 10 eur
data n: 5
rule result: price + n"#;
    document::expect_plan_error(code, "Cannot apply '+'");
}

#[test]
fn measure_subtract_number_rejected() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data price: 10 eur
data n: 3
rule result: price - n"#;
    document::expect_plan_error(code, "Cannot apply '-'");
}

#[test]
fn measure_multiply_number() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data price: 10 eur
data n: 3
rule result: price * n"#;
    let answer = document::evaluate(code, "t");
    assert_money(&answer["result"], 30);
}

#[test]
fn number_multiply_measure() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data n: 3
data price: 10 eur
rule result: n * price"#;
    let answer = document::evaluate(code, "t");
    assert_money(&answer["result"], 30);
}

#[test]
fn measure_divide_number() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data price: 12 eur
data n: 4
rule result: price / n"#;
    let answer = document::evaluate(code, "t");
    assert_money(&answer["result"], 3);
}

#[test]
fn measure_modulo_number_rejected() {
    document::expect_plan_error(
        r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data price: 10 eur
data n: 3
rule result: price mod n"#,
        "modulo",
    );
}

#[test]
fn eur_cubed_without_declared_unit_is_rejected() {
    document::expect_plan_error(
        r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data price: 2 eur
rule cubed: price ^ 3"#,
        "anonymous intermediate",
    );
}

#[test]
fn measure_power_variable_exponent_rejected() {
    document::expect_plan_error(
        r#"spec t
data money: measure -> unit eur: 1.00
data price: 2 eur
data n: 3
rule result: price ^ n"#,
        "integer literal",
    );
}

#[test]
fn measure_power_fractional_exponent_rejected() {
    document::expect_plan_error(
        r#"spec t
data money: measure -> unit eur: 1.00
data price: 4 eur
rule result: price ^ 0.5"#,
        "integer literal",
    );
}

#[test]
fn meter_squared_is_square_meter() {
    let code = r#"spec tile

uses lemma std

data side: 2 meter

rule area:
  side ^ 2

rule volume:
  side ^ 3"#;
    assert_eq!(document::formatted(code, "tile", "area"), "4 square_meter");
}

#[test]
fn meter_cubed_is_cubic_meter() {
    let code = r#"spec tile

uses lemma std

data side: 2 meter

rule area:
  side ^ 2

rule volume:
  side ^ 3"#;
    assert_eq!(document::formatted(code, "tile", "volume"), "8 cubic_meter");
}

#[test]
fn meter_to_the_first_stays_meter() {
    let code = r#"spec tile

uses lemma std

data side: 2 meter

rule length:
  side ^ 1"#;
    assert_eq!(document::formatted(code, "tile", "length"), "2 meter");
}

#[test]
fn meter_to_the_zero_is_one() {
    let code = r#"spec tile

uses lemma std

data side: 5 meter

rule one:
  side ^ 0"#;
    let answer = document::evaluate(code, "tile");
    assert_eq!(answer["one"], 1);
}

#[test]
fn hour_squared_uses_the_declared_unit() {
    let code = r#"spec shift

uses lemma std

data span: measure
  -> unit hour_squared: hour^2

data shift: 2 hour

rule squared:
  shift ^ 2"#;
    assert_eq!(
        document::formatted(code, "shift", "squared"),
        "4 hour_squared"
    );
}

#[test]
fn per_meter_uses_the_declared_unit() {
    let code = r#"spec tile

uses lemma std

data rate: measure
  -> unit per_meter: meter^-1

data length: 2 meter

rule inverse:
  length ^ -1"#;
    let answer = document::evaluate(code, "tile");
    document::assert_amount(&answer["inverse"], "per_meter", 1, 2);
    assert_eq!(answer["inverse"].format(), Some("0.5 per_meter"));
}

#[test]
fn negative_power_without_declared_unit_is_rejected() {
    document::expect_plan_error(
        r#"spec tile

uses lemma std

data length: 2 meter

rule inverse:
  length ^ -1"#,
        "anonymous intermediate",
    );
}

#[test]
fn ambiguous_square_is_rejected() {
    let code = r#"spec tile

uses lemma std

data plot: measure
  -> unit garden: meter^2

data side: 2 meter

rule area:
  side ^ 2"#;
    document::expect_plan_error(code, "anonymous intermediate");
    document::expect_plan_error(code, "area");
    document::expect_plan_error(code, "plot");
}

#[test]
fn meter_power_65_needs_a_declared_result_dimension() {
    let code = r#"spec tile

uses lemma std

data side: 2 meter

rule result:
  side ^ 65"#;
    assert_eq!(document::load_err(code), "source-1.lemma:62..71: anonymous intermediate at rule boundary: declare a measure with matching units");
    let ratio = code.replace("side ^ 65", "(side ^ 65) / (side ^ 64)");
    document::assert_amount(&document::evaluate(&ratio, "tile")["result"], "meter", 2, 1);
}

// ═══════════════════════════════════════════════════════════════════
// Measure ± Ratio → rejected (scale explicitly)
// ═══════════════════════════════════════════════════════════════════

#[test]
fn measure_add_ratio_rejected() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data price: 100 eur
data rate: 10%
rule result: price + rate"#;
    document::expect_plan_error(code, "scale explicitly");
}

#[test]
fn measure_subtract_ratio_rejected() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data price: 100 eur
data discount: 25%
rule result: price - discount"#;
    document::expect_plan_error(code, "scale explicitly");
}

#[test]
fn ratio_add_measure_rejected() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data rate: 10%
data price: 100 eur
rule result: rate + price"#;
    document::expect_plan_error(code, "scale explicitly");
}

#[test]
fn ratio_subtract_measure_rejected() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data discount: 25%
data price: 100 eur
rule result: discount - price"#;
    document::expect_plan_error(code, "scale explicitly");
}

#[test]
fn measure_multiply_ratio() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data price: 100 eur
data rate: 50%
rule result: price * rate"#;
    let answer = document::evaluate(code, "t");
    assert_money(&answer["result"], 50);
}

#[test]
fn measure_divide_ratio() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data price: 100 eur
data rate: 50%
rule result: price / rate"#;
    let answer = document::evaluate(code, "t");
    assert_money(&answer["result"], 200);
}

// ═══════════════════════════════════════════════════════════════════
// Measure with Duration → anonymous intermediate (canonical magnitudes).
// Phase 1 dimensional arithmetic: operands are converted to canonical magnitudes before
// the operation. eur has factor 1 (canonical), hour converts to 3600 second.
// 50 eur * 8 hour → 50 * 28800 second = 1 440 000 (anonymous {money:1, duration:1}).
// ═══════════════════════════════════════════════════════════════════

#[test]
fn measure_multiply_duration_rejected_at_rule_boundary() {
    // Duration * Measure and Measure * Duration produce anonymous intermediates with unresolved
    // dimensions. These are forbidden at rule boundaries; give the rule a named measure type with units.
    document::expect_plan_error(
        r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data rate: 50 eur
data hour: 8 hour
rule result: rate * hour"#,
        "anonymous intermediate",
    );
}

#[test]
fn duration_multiply_measure_rejected_at_rule_boundary() {
    document::expect_plan_error(
        r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data hour: 8 hour
data rate: 50 eur
rule result: hour * rate"#,
        "anonymous intermediate",
    );
}

#[test]
fn measure_divide_duration_rejected_at_rule_boundary() {
    document::expect_plan_error(
        r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data total: 400 eur
data hour: 8 hour
rule result: total / hour"#,
        "anonymous intermediate",
    );
}

// ═══════════════════════════════════════════════════════════════════
// Duration with Number: add/subtract require explicit conversion (as unit)
// ═══════════════════════════════════════════════════════════════════

#[test]
fn duration_add_number_rejected() {
    let code = r#"spec t
uses lemma std
data d: 10 hour
data n: 5
rule result: d + n"#;
    document::expect_plan_error(code, "Cannot apply '+'");
}

#[test]
fn duration_subtract_number_rejected() {
    let code = r#"spec t
uses lemma std
data d: 10 hour
data n: 3
rule result: d - n"#;
    document::expect_plan_error(code, "Cannot apply '-'");
}

#[test]
fn duration_multiply_number() {
    let code = r#"spec t
uses lemma std
data d: 10 hour
data n: 3
rule result: d * n"#;
    let answer = document::evaluate(code, "t");
    document::assert_amount(&answer["result"], "hour", 30, 1);
}

#[test]
fn number_multiply_duration() {
    let code = r#"spec t
uses lemma std
data n: 3
data d: 10 hour
rule result: n * d"#;
    let answer = document::evaluate(code, "t");
    document::assert_amount(&answer["result"], "hour", 30, 1);
}

#[test]
fn duration_divide_number() {
    let code = r#"spec t
uses lemma std
data d: 12 hour
data n: 4
rule result: d / n"#;
    let answer = document::evaluate(code, "t");
    document::assert_amount(&answer["result"], "hour", 3, 1);
}

#[test]
fn duration_modulo_number_rejected() {
    document::expect_plan_error(
        r#"spec t
uses lemma std
data d: 10 hour
data n: 3
rule result: d mod n"#,
        "modulo",
    );
}

#[test]
fn hour_cubed_without_declared_unit_is_rejected() {
    document::expect_plan_error(
        r#"spec shift

uses lemma std

data shift: 2 hour

rule cubed:
  shift ^ 3"#,
        "anonymous intermediate",
    );
}

#[test]
fn duration_power_variable_exponent_rejected() {
    document::expect_plan_error(
        r#"spec t
uses lemma std
data d: 2 hour
data n: 3
rule result: d ^ n"#,
        "integer literal",
    );
}

// ═══════════════════════════════════════════════════════════════════
// Duration ± Ratio → rejected (scale explicitly)
// ═══════════════════════════════════════════════════════════════════

#[test]
fn duration_add_ratio_rejected() {
    let code = r#"spec t
uses lemma std
data d: 10 hour
data r: 50%
rule result: d + r"#;
    document::expect_plan_error(code, "scale explicitly");
}

#[test]
fn duration_subtract_ratio_rejected() {
    let code = r#"spec t
uses lemma std
data d: 10 hour
data r: 25%
rule result: d - r"#;
    document::expect_plan_error(code, "scale explicitly");
}

#[test]
fn ratio_add_duration_rejected() {
    let code = r#"spec t
uses lemma std
data r: 50%
data d: 10 hour
rule result: r + d"#;
    document::expect_plan_error(code, "scale explicitly");
}

#[test]
fn ratio_subtract_duration_rejected() {
    let code = r#"spec t
uses lemma std
data r: 25%
data d: 10 hour
rule result: r - d"#;
    document::expect_plan_error(code, "scale explicitly");
}

#[test]
fn duration_multiply_ratio() {
    let code = r#"spec t
uses lemma std
data d: 10 hour
data r: 50%
rule result: d * r"#;
    let answer = document::evaluate(code, "t");
    document::assert_amount(&answer["result"], "hour", 5, 1);
}

#[test]
fn ratio_multiply_duration() {
    let code = r#"spec t
uses lemma std
data r: 50%
data d: 10 hour
rule result: r * d"#;
    let answer = document::evaluate(code, "t");
    document::assert_amount(&answer["result"], "hour", 5, 1);
}

#[test]
fn duration_divide_ratio() {
    let code = r#"spec t
uses lemma std
data d: 10 hour
data r: 50%
rule result: d / r"#;
    let answer = document::evaluate(code, "t");
    document::assert_amount(&answer["result"], "hour", 20, 1);
}

// ═══════════════════════════════════════════════════════════════════
// Calendar ± Ratio → rejected (scale explicitly)
// ═══════════════════════════════════════════════════════════════════

#[test]
fn calendar_add_ratio_rejected() {
    let code = r#"spec t
uses lemma std
data c: 12 month
data r: 50%
rule result: c + r"#;
    document::expect_plan_error(code, "scale explicitly");
}

#[test]
fn calendar_subtract_ratio_rejected() {
    let code = r#"spec t
uses lemma std
data c: 12 month
data r: 25%
rule result: c - r"#;
    document::expect_plan_error(code, "scale explicitly");
}

#[test]
fn ratio_add_calendar_rejected() {
    let code = r#"spec t
uses lemma std
data r: 50%
data c: 12 month
rule result: r + c"#;
    document::expect_plan_error(code, "scale explicitly");
}

#[test]
fn ratio_subtract_calendar_rejected() {
    let code = r#"spec t
uses lemma std
data r: 25%
data c: 12 month
rule result: r - c"#;
    document::expect_plan_error(code, "scale explicitly");
}

// ═══════════════════════════════════════════════════════════════════
// Ratio with Number → Number (multiply/divide only)
// ═══════════════════════════════════════════════════════════════════

#[test]
fn ratio_multiply_number() {
    let code = r#"spec t
uses lemma std
data r: 50%
data n: 200
rule result: r * n"#;
    let answer = document::evaluate(code, "t");
    assert_eq!(answer["result"], 100);
}

#[test]
fn ratio_add_number_rejected() {
    let code = r#"spec t
uses lemma std
data r: 10%
data n: 100
rule result: n + r"#;
    document::expect_plan_error(code, "scale explicitly");
}

#[test]
fn number_subtract_ratio_rejected() {
    let code = r#"spec t
uses lemma std
data n: 100
data r: 10%
rule result: n - r"#;
    document::expect_plan_error(code, "scale explicitly");
}

#[test]
fn ratio_subtract_number_rejected() {
    let code = r#"spec t
uses lemma std
data r: 10%
data n: 100
rule result: r - n"#;
    document::expect_plan_error(code, "scale explicitly");
}

// ═══════════════════════════════════════════════════════════════════
// Measure with Measure (same family) → Measure
// ═══════════════════════════════════════════════════════════════════

#[test]
fn measure_add_measure_same_family() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data a: 4 eur
data b: 5 eur
rule result: a + b"#;
    let val = document::formatted(code, "t", "result");
    assert_eq!(val, "9 eur");
}

#[test]
fn measure_subtract_measure_same_family() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data a: 10 eur
data b: 3 eur
rule result: a - b"#;
    let val = document::formatted(code, "t", "result");
    assert_eq!(val, "7 eur");
}

#[test]
fn measure_add_measure_result_used_in_comparison() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data a: 4 eur
data b: 5 eur
data threshold: 8 eur
rule total: a + b
rule over_threshold: total > threshold"#;
    let answer = document::evaluate(code, "t");
    assert!(matches!(
        answer["over_threshold"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn measure_add_measure_result_in_further_arithmetic() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data a: 10 eur
data b: 20 eur
data c: 5 eur
rule subtotal: a + b
rule total: subtotal + c"#;
    let val = document::formatted(code, "t", "total");
    assert_eq!(val, "35 eur");
}

// ═══════════════════════════════════════════════════════════════════
// Ratio with Ratio → Ratio
// ═══════════════════════════════════════════════════════════════════

#[test]
fn ratio_add_ratio() {
    let code = r#"spec t
uses lemma std
data a: 10%
data b: 5%
rule result: a + b"#;
    let answer = document::evaluate(code, "t");
    document::assert_percent(&answer["result"], "15");
}

#[test]
fn ratio_subtract_ratio() {
    let code = r#"spec t
uses lemma std
data a: 25%
data b: 10%
rule result: a - b"#;
    let answer = document::evaluate(code, "t");
    document::assert_percent(&answer["result"], "15");
}

#[test]
fn ratio_add_ratio_result_used_with_measure() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data base_rate: 10%
data surcharge: 5%
data price: 200 eur
rule combined_rate: base_rate + surcharge
rule discount: price * combined_rate"#;
    let answer = document::evaluate(code, "t");
    assert_money(&answer["discount"], 30);
}

// ═══════════════════════════════════════════════════════════════════
// Date - Date rejection
// ═══════════════════════════════════════════════════════════════════

#[test]
fn date_subtract_date_result_used_in_comparison_with_duration() {
    let code = r#"spec t
uses lemma std
data start: 2024-01-01
data end: 2024-01-10
data limit: 5 day
rule elapsed: end - start
rule over_limit: elapsed > limit"#;
    let answer = document::evaluate(code, "t");
    document::assert_amount(&answer["elapsed"], "second", 777600, 1);
    assert!(matches!(
        answer["over_limit"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn date_subtract_date() {
    let code = r#"spec t
uses lemma std
data a: 2024-01-10
data b: 2024-01-01
rule result: (a - b) as day"#;
    document::assert_amount(&document::evaluate(code, "t")["result"], "day", 9, 1);
}

// ═══════════════════════════════════════════════════════════════════
// Duration with Duration
// ═══════════════════════════════════════════════════════════════════

#[test]
fn duration_add_duration() {
    let code = r#"spec t
uses lemma std
data a: 10 hour
data b: 5 hour
rule result: a + b"#;
    let answer = document::evaluate(code, "t");
    document::assert_amount(&answer["result"], "hour", 15, 1);
}

#[test]
fn duration_subtract_duration() {
    let code = r#"spec t
uses lemma std
data a: 10 hour
data b: 3 hour
rule result: a - b"#;
    let answer = document::evaluate(code, "t");
    document::assert_amount(&answer["result"], "hour", 7, 1);
}

// ═══════════════════════════════════════════════════════════════════
// Date/Time temporal arithmetic
// ═══════════════════════════════════════════════════════════════════

#[test]
fn date_add_duration() {
    let code = r#"spec t
uses lemma std
data d: 2024-01-01
data dur: 7 day
rule result: d + dur"#;
    let val = document::formatted(code, "t", "result");
    assert_eq!(val, "2024-01-08");
}

#[test]
fn date_subtract_duration() {
    let code = r#"spec t
uses lemma std
data d: 2024-01-08
data dur: 7 day
rule result: d - dur"#;
    let val = document::formatted(code, "t", "result");
    assert_eq!(val, "2024-01-01");
}

#[test]
fn duration_add_date() {
    let code = r#"spec t
uses lemma std
data dur: 7 day
data d: 2024-01-01
rule result: dur + d"#;
    let val = document::formatted(code, "t", "result");
    assert_eq!(val, "2024-01-08");
}

// ═══════════════════════════════════════════════════════════════════
// Measure family: parent + child (same family) → Measure
// ═══════════════════════════════════════════════════════════════════

#[test]
fn same_family_parent_plus_child() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data budget: money -> unit jpy: 160.00 -> minimum 0 eur
data price: 10 eur
data allowance: 5 eur
rule result: price + allowance"#;
    let val = document::formatted(code, "t", "result");
    assert_eq!(val, "15 eur");
}

#[test]
fn same_family_siblings() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data income: money -> minimum 0 eur
data expense: money -> minimum 0 eur
data salary: 3000 eur
data rent: 1200 eur
rule remaining: salary - rent"#;
    let val = document::formatted(code, "t", "remaining");
    assert_eq!(val, "1800 eur");
}

#[test]
fn same_family_result_used_in_comparison() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data budget: money -> unit jpy: 160.00 -> minimum 0 eur
data price: 4 eur
data fee: 5 eur
data limit: 8 eur
rule total: price + fee
rule over_budget: total > limit"#;
    let answer = document::evaluate(code, "t");
    assert!(matches!(
        answer["over_budget"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

// ═══════════════════════════════════════════════════════════════════
// Measure / Measure → Number (dimensionless)
// ═══════════════════════════════════════════════════════════════════

#[test]
fn measure_divide_measure_returns_number() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data total: 10 eur
data unit_price: 5 eur
rule price_ratio: total / unit_price"#;
    assert_eq!(document::evaluate(code, "t")["price_ratio"], 2);
}

#[test]
fn measure_divide_measure_result_usable_as_number() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data revenue: 100 eur
data cost: 50 eur
rule margin_factor: revenue / cost
rule doubled: margin_factor * 10"#;
    assert_eq!(document::evaluate(code, "t")["doubled"], 20);
}

// ═══════════════════════════════════════════════════════════════════
// Number / Measure → Number (dimensionless)
// ═══════════════════════════════════════════════════════════════════

#[test]
fn number_divide_measure_rejected_when_inverse_unresolved() {
    document::expect_plan_error(
        r#"spec t
data money: measure -> unit eur: 1.00
data item_count: 20
data price: 10 eur
rule units_per_eur: item_count / price"#,
        "anonymous intermediate",
    );
}

#[test]
fn number_divide_measure_cancels_when_multiplied_back() {
    let code = r#"spec t
data money: measure -> unit eur: 1.00
data item_count: 20
data price: 10 eur
data other: 10 eur
rule units_per_eur: (item_count / price) * other"#;
    let val = document::formatted(code, "t", "units_per_eur");
    assert_eq!(
        val, "20",
        "(20 / 10 eur) * 10 eur should cancel to 20, got: {val}"
    );
}

// ═══════════════════════════════════════════════════════════════════
// Measure * Measure → rejected at plan time
// Use `(a as number) * (b as number)` to multiply measure values.
// ═══════════════════════════════════════════════════════════════════

#[test]
fn measure_multiply_measure_rejected_at_plan_time() {
    document::expect_plan_error(
        r#"spec t
data money: measure -> unit eur: 1.00
data a: 10 eur
data b: 5 eur
rule multiplied: a * b"#,
        "anonymous intermediate",
    );
}

#[test]
fn measure_multiply_measure_via_as_number_produces_number() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1.00
data a: 10 eur
data b: 5 eur
rule multiplied: (a as eur as number) * (b as eur as number)"#;
    let val = document::formatted(code, "t", "multiplied");
    assert_eq!(val, "50");
    assert!(
        !val.to_lowercase().contains("eur"),
        "result should not have unit, got: {}",
        val
    );
}

// ═══════════════════════════════════════════════════════════════════
// Arithmetic on non-numeric operands of one type is a planning error
// ═══════════════════════════════════════════════════════════════════

#[test]
fn boolean_add_boolean_rejected() {
    let code = r#"spec t
rule result: true + false"#;
    document::expect_plan_error(code, "Cannot apply '+' to boolean and boolean.");
}

#[test]
fn veto_probes_add_rejected() {
    let code = r#"spec t
data x: number
rule probe: x is not veto
rule result: probe + probe"#;
    document::assert_uncatchable(code, "x is not veto", "x");
    let with_boolean = code.replace("x is not veto", "x > 0");
    assert_eq!(
        document::load_err(with_boolean),
        "source-1.lemma:53..66: Cannot apply '+' to boolean and boolean."
    );
}

#[test]
fn text_add_text_rejected() {
    let code = r#"spec t
rule result: "a" + "b""#;
    document::expect_plan_error(code, "Cannot apply '+' to text and text.");
}

#[test]
fn every_operator_on_booleans_rejected() {
    for operator in ["+", "-", "*", "/", "mod", "^"] {
        let code = format!("spec t\nrule result: true {operator} false");
        document::expect_plan_error(
            &code,
            &format!("Cannot apply '{operator}' to boolean and boolean."),
        );
    }
}

#[test]
fn every_operator_on_text_rejected() {
    for operator in ["+", "-", "*", "/", "mod", "^"] {
        let code = format!("spec t\nrule result: \"a\" {operator} \"b\"");
        document::expect_plan_error(
            &code,
            &format!("Cannot apply '{operator}' to text and text."),
        );
    }
}

#[test]
fn list_add_list_rejected() {
    let code = r#"spec t
data xs: number list
  -> with 1, 2
rule result: xs + xs"#;
    document::expect_plan_error(code, "Cannot apply '+' to xs and xs.");
}

#[test]
fn spec_instances_add_rejected() {
    let code = r#"spec item
data v: number

spec t
uses a: item
uses b: item
rule result: a + b"#;
    document::expect_plan_error(code, "spec instance is not a value here (got item)");
}
