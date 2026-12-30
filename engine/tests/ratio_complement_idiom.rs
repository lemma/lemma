#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn complement_discount_number() {
    let code = r#"spec t
data price: 100
data discount: 10%
rule result: price * (100% - discount)"#;
    assert_eq!(document::evaluate(code, "t")["result"], 90);
}

#[test]
fn complement_markup_number() {
    let code = r#"spec t
data base: 200
data markup: 25%
rule result: base * (100% + markup)"#;
    assert_eq!(document::evaluate(code, "t")["result"], 250);
}

#[test]
fn complement_discount_measure() {
    let a = document::load_ok(
        r#"spec t
uses lemma units
data money: measure -> unit eur: 1.00
data price: 100 eur
data discount: 10%
rule result: price * (100% - discount)"#,
    )
    .evaluate("t", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_amount(&a["result"], "eur", 90, 1);
}

#[test]
fn complement_divide_margin_pricing() {
    let code = r#"spec t
data cost: 65
data margin: 35%
rule sell_price: cost / (100% - margin)"#;
    assert_eq!(document::evaluate(code, "t")["sell_price"], 100);
}

#[test]
fn complement_compound_interest() {
    let code = r#"spec t
data principal: number
data annual_rate: ratio
data year: number
rule growth: (100% + annual_rate) ^ year
rule future_value: principal * growth"#;
    let mut engine = lemma_engine::Engine::new();
    engine.load(code).expect("load");
    let inputs = lemma_engine::data! {
        "principal": 1000,
        "annual_rate": lemma_engine::InputValue::Percent(10.into()),
        "year": 3,
    };
    let answer = engine
        .evaluate("t", "2026", "2026", inputs)
        .expect("evaluate");
    assert_eq!(answer["future_value"], 1331);
}

// ═══════════════════════════════════════════════════════════════════
// Operand-order correctness: number ^ ratio, ratio ^ number
// ═══════════════════════════════════════════════════════════════════

#[test]
fn number_power_ratio_sqrt() {
    let code = r#"spec t
data x: 4
rule result: x ^ 50%"#;
    assert_eq!(document::evaluate(code, "t")["result"], 2);
}

#[test]
fn number_power_ratio_decimal_fallback() {
    use rust_decimal::Decimal;
    let code = r#"spec t
data x: 2
rule result: x ^ 50%"#;
    let val = document::formatted(code, "t", "result");
    let actual: Decimal = val
        .parse()
        .unwrap_or_else(|_| panic!("2^50% display must be decimal, got {val}"));
    let expected = Decimal::new(1414213562373095, 15);
    let tol = Decimal::new(1, 12);
    let diff = if actual > expected {
        actual - expected
    } else {
        expected - actual
    };
    assert!(
        diff <= tol,
        "2^50% ≈ sqrt(2) as Decimal (±{tol}), got {actual} (diff {diff})"
    );
}

#[test]
fn ratio_power_number() {
    let code = r#"spec t
data r: 50%
rule result: r ^ 2"#;
    let answer = document::evaluate(code, "t");
    document::assert_percent(&answer["result"], "25");
}

#[test]
fn ratio_power_number_growth() {
    let code = r#"spec t
data r: 110%
rule result: r ^ 3"#;
    let answer = document::evaluate(code, "t");
    document::assert_percent(&answer["result"], "133.1");
}

#[test]
fn ratio_power_day_fraction_compound() {
    use rust_decimal::Decimal;
    let code = r#"spec t
rule growth: (100% + 4%) ^ (28 / 365)
rule interest: (100% + 4%) ^ (28 / 365) - 100%"#;
    let growth = document::formatted(code, "t", "growth");
    let interest = document::formatted(code, "t", "interest");
    assert!(
        !growth.is_empty() && growth.ends_with('%'),
        "ratio power must display as a percentage, got {growth}"
    );
    let interest_magnitude: Decimal = interest
        .trim_end_matches('%')
        .parse()
        .unwrap_or_else(|_| panic!("interest display must be decimal%, got {interest}"));
    assert!(
        interest_magnitude > Decimal::ZERO,
        "day-fraction compound interest must be positive, got {interest}"
    );
}

// ═══════════════════════════════════════════════════════════════════
// Operand-order correctness: divide
// ═══════════════════════════════════════════════════════════════════

#[test]
fn ratio_divide_number() {
    let code = r#"spec t
data r: 50%
rule result: r / 2"#;
    let answer = document::evaluate(code, "t");
    document::assert_percent(&answer["result"], "25");
}

#[test]
fn number_divide_ratio() {
    let code = r#"spec t
data n: 10
data r: 50%
rule result: n / r"#;
    assert_eq!(document::evaluate(code, "t")["result"], 20);
}

// ═══════════════════════════════════════════════════════════════════
// Modulo is numbers only. A ratio or a measure on either side is a planning error.
// ═══════════════════════════════════════════════════════════════════

#[test]
fn number_modulo_ratio_is_planning_error() {
    let code = r#"spec t
data n: 10
data r: 30%
rule result: n mod r"#;
    document::expect_plan_error(code, "modulo");
}

#[test]
fn ratio_modulo_number_is_planning_error() {
    let code = r#"spec t
data r: 30%
data n: 10
rule result: r mod n"#;
    document::expect_plan_error(code, "modulo");
}

#[test]
fn ratio_modulo_ratio_is_planning_error() {
    let code = r#"spec t
data rate: 30%
data band: 10%
rule result: rate mod band"#;
    document::expect_plan_error(code, "modulo");
}

#[test]
fn rule_reference_ratio_modulo_number_is_planning_error() {
    let code = r#"spec t
data fee: 30%
data price: 2
data copies: 3
rule rate: fee / price
rule result: rate mod copies"#;
    document::expect_plan_error(code, "modulo");
}

#[test]
fn measure_data_reference_modulo_number_is_planning_error() {
    let code = r#"spec t
data money: measure
  -> unit eur: 1
data price: 10 eur
data seats: 3
rule result: price mod seats"#;
    document::expect_plan_error(code, "modulo");
}

// ═══════════════════════════════════════════════════════════════════
// Planning rejections: ratio left with measure for divide/modulo
// ═══════════════════════════════════════════════════════════════════

#[test]
fn ratio_divide_measure_rejected() {
    let code = r#"spec t
uses lemma units
data money: measure -> unit eur: 1.00
data price: 100 eur
data r: 50%
rule bad: r / price"#;
    document::expect_plan_error(code, "Cannot apply");
}

#[test]
fn ratio_modulo_measure_rejected() {
    let code = r#"spec t
uses lemma units
data money: measure -> unit eur: 1.00
data price: 100 eur
data r: 50%
rule bad: r mod price"#;
    document::expect_plan_error(code, "Cannot apply");
}
