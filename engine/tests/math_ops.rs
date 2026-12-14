include!("support/unavailable.rs");
#[path = "support/document.rs"]
pub mod document;

unavailable! { fixtures;
use indexmap::IndexMap;
use lemma::DateTimeValue;
use lemma::Engine;
use lemma::ValueKind;
use rust_decimal::Decimal;
use rust_decimal::MathematicalOps;

fn run(code: &str, rule: &str) -> Result<String, lemma::Errors> {
    let mut engine = Engine::new();
    engine.load([(lemma::SourceType::Volatile, code.to_string())])?;
    let now = DateTimeValue::now();
    let resp = engine
        .evaluate(
            None,
            "test",
            Some(&now),
            IndexMap::new(),
            Some(&[rule.to_string()]),
            false,
        )
        .expect("evaluate should succeed after load");
    let v = resp
        .results
        .values()
        .find(|r| r.rule.name == rule)
        .and_then(|r| r.result().map(str::to_string))
        .expect("rule value");
    Ok(v.to_string())
}

fn evaluate_decimal(code: &str, rule: &str) -> Result<Decimal, lemma::Errors> {
    let lit = evaluate_literal(code, rule)?;
    match &lit.value {
        ValueKind::Number(d) => Ok(lemma::ValueKind::Number(d.clone())
            .as_decimal_magnitude()
            .unwrap()),
        other => panic!("expected stored Number(Decimal), got {:?}", other),
    }
}

fn evaluate_literal(code: &str, rule: &str) -> Result<lemma::LiteralValue, lemma::Errors> {
    let mut engine = Engine::new();
    engine.load([(lemma::SourceType::Volatile, code.to_string())])?;
    let now = DateTimeValue::now();
    let resp = engine
        .evaluate(
            None,
            "test",
            Some(&now),
            IndexMap::new(),
            Some(&[rule.to_string()]),
            false,
        )
        .expect("evaluate should succeed after load");
    let rule_result = resp.get(rule).unwrap_or_else(|_| panic!("rule {rule}"));
    if rule_result.vetoed {
        panic!("rule {rule} vetoed");
    }
    Ok(rule_result.to_literal())
}

fn evaluate_authoritative_decimal(code: &str, rule: &str) -> Decimal {
    let mut engine = Engine::new();
    engine
        .load([(lemma::SourceType::Volatile, code.to_string())])
        .expect("load");
    let now = DateTimeValue::now();
    let resp = engine
        .evaluate(
            None,
            "test",
            Some(&now),
            IndexMap::new(),
            Some(&[rule.to_string()]),
            false,
        )
        .expect("evaluate");
    let rule_result = resp.get(rule).unwrap_or_else(|_| {
        panic!(
            "rule '{rule}' missing from results; have {:?}",
            resp.results.keys().collect::<Vec<_>>()
        )
    });
    assert!(
        !rule_result.vetoed,
        "rule '{rule}' must not veto; reason={:?}",
        rule_result.veto_reason
    );
    let display = rule_result
        .result()
        .expect("authoritative display")
        .to_string();
    display.parse().unwrap_or_else(|_| {
        panic!("authoritative display for '{rule}' must be decimal, got '{display}'")
    })
}

}

use lemma_engine::Value;
use rust_decimal::{Decimal, MathematicalOps};

fn assert_close_decimal(actual: &lemma_engine::Outcome, expected: Decimal, tolerance: Decimal) {
    use lemma_core::math::naturals::{at_most, from_u128, multiply};
    let Some(Value::Number(parts)) = actual.value() else {
        panic!("expected number, got {actual:?}");
    };
    let lower = expected - tolerance;
    let upper = expected + tolerance;
    assert_eq!(lower.is_sign_negative(), upper.is_sign_negative());
    assert_eq!(parts.is_negative(), expected.is_sign_negative());
    let (min, max) = if parts.is_negative() {
        (-upper, -lower)
    } else {
        (lower, upper)
    };
    // Compare the exact fraction with each decimal bound by cross multiplication.
    let scaled = |bound: Decimal| {
        (
            multiply(parts.numerator(), &from_u128(10u128.pow(bound.scale()))),
            multiply(
                parts.denominator(),
                &from_u128(bound.mantissa().unsigned_abs()),
            ),
        )
    };
    let (left, right) = scaled(min);
    assert!(
        at_most(&right, &left),
        "expected {expected} ± {tolerance}, got {actual:?}"
    );
    let (left, right) = scaled(max);
    assert!(
        at_most(&left, &right),
        "expected {expected} ± {tolerance}, got {actual:?}"
    );
}

fn tol(decimal_places: u32) -> Decimal {
    Decimal::new(1, decimal_places)
}
#[test]
fn test_exp_and_power() {
    let code = r#"
    spec test
    rule a: exp 1
    rule b: 2 ^ 3
    "#;
    let answer = document::evaluate(code, "test");
    let a = &answer["a"];
    let b = &answer["b"];
    assert_close_decimal(a, Decimal::new(2718281828459045, 15), tol(9));
    assert_eq!(*b, 8);
}

#[test]
fn test_sqrt_nine() {
    let code = r#"
    spec test
    rule a: sqrt 9
    "#;
    let answer = document::evaluate(code, "test");
    assert!(answer["a"].value().unwrap() == Decimal::from(3));
}

#[test]
fn test_sqrt_perfect_square_stores_decimal() {
    let code = r#"
    spec test
    rule four: sqrt 4
    rule three_halves: sqrt (9 / 4)
    "#;
    let answer = document::evaluate(code, "test");
    assert!(answer["four"].value().unwrap() == Decimal::from(2));
    assert!(answer["three_halves"].value().unwrap() == Decimal::new(15, 1));
}

#[test]
fn test_sqrt_cross_rule_product_exact_two() {
    let code = r#"
    spec test
    rule sqrt_two: sqrt 2
    rule sqrt_product: sqrt_two * sqrt_two
    "#;
    let answer = document::evaluate(code, "test");
    assert_eq!(
        answer["sqrt_product"], 2,
        "sqrt(2)*sqrt(2) across rules must normalize to exact 2"
    );
}

#[test]
fn test_log_cross_rule_exp_exact_one() {
    let code = r#"
    spec test
    rule exp_one: exp 1
    rule log_one: log exp_one
    rule log_zero: log 1
    "#;
    let answer = document::evaluate(code, "test");
    assert_eq!(
        answer["log_one"], 1,
        "log(exp(1)) across rules must normalize to exact 1"
    );
    assert_eq!(answer["log_zero"], 0);
}

#[test]
fn test_power_with_irrational_exponent_plans_symbolically() {
    let code = r#"
    spec test
    rule e: 2 ^ 0.5
    "#;
    let answer = document::evaluate(code, "test");
    let approx = &answer["e"];
    assert_close_decimal(approx, Decimal::new(1414213562373095, 15), tol(12));
}

unavailable! { "Authoritative decimal result access";
#[test]
fn test_compound_day_fraction_power_approximates() {
    let code = r#"
    spec test
    rule interest: 1.04 ^ (28 / 365) - 1
    rule factor: 1.04 ^ (28 / 365)
    rule via_exp_log: exp(log(1.04) * 28 / 365)
    rule exact_cube: 8 ^ (1 / 3)
    "#;
    let interest = evaluate_authoritative_decimal(code, "interest");
    assert!(
        interest > Decimal::ZERO,
        "compound day-fraction interest must be positive, got {interest}"
    );
    let display = {
        let mut engine = Engine::new();
        engine
            .load([(lemma::SourceType::Volatile, code.to_string())])
            .expect("load");
        let now = DateTimeValue::now();
        let resp = engine
            .evaluate(
                None,
                "test",
                Some(&now),
                IndexMap::new(),
                Some(&["interest".to_string()]),
                false,
            )
            .expect("evaluate");
        let rule_result = resp.get("interest").expect("interest");
        assert!(!rule_result.vetoed, "interest must not veto");
        rule_result.result().expect("display").to_string()
    };
    assert!(
        display.contains('.'),
        "interest must display as a decimal string, got {display}"
    );
    let frac_digits = display.split('.').nth(1).map_or(0, str::len);
    assert!(
        frac_digits > 0 && frac_digits <= Decimal::MAX_SCALE as usize,
        "interest display must be within Decimal::MAX_SCALE digits, got {display}"
    );

    let factor = evaluate_authoritative_decimal(code, "factor");
    let via_exp_log = evaluate_authoritative_decimal(code, "via_exp_log");
    assert_close_decimal(factor, via_exp_log, tol(20));
    assert_eq!(
        evaluate_authoritative_decimal(code, "exact_cube"),
        Decimal::from(2)
    );
}
}

#[test]
fn test_general_irrational_powers_approximate() {
    let code = r#"
    spec test
    rule cube: 1.04 ^ (1 / 3)
    rule one_half: 1.04 ^ 1.5
    rule neg_half: 2 ^ (-1 / 2)
    "#;
    let answer = document::evaluate(code, "test");
    for rule in ["cube", "one_half"] {
        let Some(Value::Number(parts)) = answer[rule].value() else {
            panic!("expected number for {rule}");
        };
        assert!(
            !parts.is_negative()
                && !lemma_core::math::naturals::at_most(parts.numerator(), parts.denominator()),
            "{rule} must exceed one"
        );
    }
    let neg_half = &answer["neg_half"];
    let expected = Decimal::ONE / Decimal::from(2).sqrt().expect("sqrt(2)");
    assert_close_decimal(neg_half, expected, tol(20));
}

#[test]
fn test_trig_at_zero() {
    let code = r#"
    spec test
    rule s: sin 0
    rule c: cos 0
    rule t: tan 0
    rule ars: asin 0
    rule ac: acos 1
    rule at: atan 0
    "#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["s"], 0);
    assert_eq!(answer["c"], 1);
    assert_eq!(answer["t"], 0);
    assert_eq!(answer["ars"], 0);
    assert_eq!(answer["ac"], 0);
    assert_eq!(answer["at"], 0);
}

#[test]
fn test_tan_half_matches_reference() {
    let code = r#"
    spec test
    rule t: tan 0.5
    "#;
    let answer = document::evaluate(code, "test");
    let actual = &answer["t"];
    let expected: Decimal = "0.5463024898437905132551794658"
        .parse()
        .expect("BUG: reference literal must parse");
    assert_close_decimal(actual, expected, tol(26));
}

#[test]
fn test_inverse_trig_at_unit_points() {
    let code = r#"
    spec test
    rule at1: atan 1
    rule atm1: atan(-1)
    rule as_root: asin 0.7071067811865475244008443621
    rule ac_root: acos 0.7071067811865475244008443621
    "#;
    let answer = document::evaluate(code, "test");
    let quarter_pi: Decimal = "0.7853981633974483096156608458"
        .parse()
        .expect("BUG: reference literal must parse");
    assert_close_decimal(&answer["at1"], quarter_pi, tol(26));
    assert_close_decimal(&answer["atm1"], -quarter_pi, tol(26));
    assert_close_decimal(&answer["as_root"], quarter_pi, tol(26));
    assert_close_decimal(&answer["ac_root"], quarter_pi, tol(26));
}

#[test]
fn test_nested_math_ops() {
    let code = r#"
    spec test
    rule a: abs(-3.6) -> round
    rule b: sqrt 2 -> ceil
    rule c: exp 1 -> floor
    "#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["a"], 4);
    assert_eq!(answer["b"], 2);
    assert_eq!(answer["c"], 2);
}

#[test]
fn test_prefix_call_form_applies_operators_to_result() {
    let code = r#"
    spec test
    data x: 1.2
    data express: boolean -> with false
    rule tight: (x -> floor) + 0.5
    rule wide: x + 0.5 -> floor
    rule scaled: sqrt(16) * 2
    rule bare: x -> floor
    rule negated: not express
    rule negated_comparison: not(x > 3)
    "#;
    let answer = document::evaluate(code, "test");
    assert!(answer["tight"].value().unwrap() == Decimal::new(15, 1));
    assert_eq!(answer["wide"], 1);
    assert_eq!(answer["scaled"], 8);
    assert_eq!(answer["bare"], 1);
    assert!(matches!(
        answer["negated"].value(),
        Some(Value::Boolean(true))
    ));
    assert!(matches!(
        answer["negated_comparison"].value(),
        Some(Value::Boolean(true))
    ));
}

#[test]
fn test_operator_after_bare_prefix_operand_is_parse_error() {
    for (body, suggestion) in [
        ("abs x + 1", "`abs(a) + b`"),
        ("sqrt 16 * 2", "`sqrt(a) * b`"),
        ("not x > 3", "`not(a > b)`"),
        ("not express and express", "`not(a) and b`"),
    ] {
        let code = format!("spec test\ndata x: 1.2\ndata express: boolean\nrule r: {body}");
        let mut engine = lemma_engine::Engine::new();
        let errors = document::plan_all(&mut engine, &code)
            .expect_err("bare prefix operand followed by an operator must not parse");
        let message = errors.to_string();
        assert!(message.contains(suggestion), "{body}: {message}");
    }
}
