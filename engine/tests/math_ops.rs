#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::Value;
use rust_decimal::{Decimal, MathematicalOps};

use document::{assert_close_decimal, tol};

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

#[test]
fn test_compound_day_fraction_power_approximates() {
    let a = document::load_ok(
        r#"
    spec test
    rule interest: 1.04 ^ (28 / 365) - 1
    rule factor: 1.04 ^ (28 / 365)
    rule via_exp_log: exp(log(1.04) * 28 / 365)
    rule exact_cube: 8 ^ (1 / 3)
    "#,
    )
    .evaluate("test", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    let Some(Value::Number(interest)) = a["interest"].value() else {
        panic!("expected positive interest")
    };
    assert!(!interest.is_negative());
    assert!(!lemma_engine::core::math::naturals::is_zero(
        &interest.numerator()
    ));
    let display = a["interest"].format().unwrap();
    let (whole, digits) = display.split_once('.').expect("decimal interest");
    assert_eq!(whole, "0");
    assert!((1..=Decimal::MAX_SCALE as usize).contains(&digits.len()));
    let via_exp_log = Decimal::from_str_exact(a["via_exp_log"].format().unwrap()).unwrap();
    assert_close_decimal(&a["factor"], via_exp_log, tol(20));
    assert_eq!(a["exact_cube"], 2);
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
                && !lemma_engine::core::math::naturals::at_most(
                    &parts.numerator(),
                    &parts.denominator()
                ),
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
    data express: boolean -> default false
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
fn mathematical_prefixes_evaluate_before_arithmetic_and_comparison() {
    let answer = document::evaluate(
        r#"
spec payroll
data hours: 9
rule premium: sqrt hours + 2
rule scaled: sqrt 16 * 2
rule signed: abs -hours - 1
rule nested: sqrt abs -hours + 1
rule minimum: lower 5...10 + 2
rule maximum: upper (5...10 + 2)
rule eligible: sqrt hours > 2
"#,
        "payroll",
    );
    for (name, value) in [
        ("premium", 5),
        ("scaled", 8),
        ("signed", 8),
        ("nested", 4),
        ("minimum", 7),
        ("maximum", 12),
    ] {
        assert_eq!(answer[name], value, "{name}");
    }
    assert!(matches!(
        answer["eligible"].value(),
        Some(Value::Boolean(true))
    ));
}

#[test]
fn signed_sqrt_operand_preserves_domain_checks() {
    let error = document::load_planning_err("spec roots\nrule undefined: sqrt -1");
    assert!(
        error.contains("constant operand is outside the operation's domain"),
        "{error}"
    );
    let engine = document::load_ok("spec roots\ndata amount: number\nrule undefined: sqrt -amount");
    let answer = engine
        .evaluate("roots", "2026", "2026", lemma_engine::data! {"amount": 1})
        .expect("evaluate");
    assert!(answer["undefined"].value().is_none());
    let causes = answer["undefined"].violations();
    assert_eq!(causes.len(), 1);
    assert_eq!(
        causes[0].requirement,
        lemma_engine::Requirement::InsideDomain
    );
    assert_eq!(causes[0].path, "undefined");
}

#[test]
fn operator_after_bare_not_operand_is_parse_error() {
    let message = document::load_parse_err(
        "spec test\ndata x: 1.2\ndata express: boolean\nrule r: not x > 3",
    );
    assert!(message.contains("`not(a > b)`"), "{message}");
}

/// `abs x or true` reads as `(abs x) or true`, and a number is no operand of `or`.
#[test]
fn or_after_a_bare_mathematical_prefix_is_rejected() {
    let message = document::load_planning_err(
        "spec test\ndata x: 1.2\ndata express: boolean\nrule r: abs x or true",
    );
    assert_eq!(
        message,
        "source-1.lemma:52..57: or requires boolean operand 1, got number"
    );
}

#[test]
fn unparenthesized_addition_belongs_to_the_range_endpoints() {
    let answer = document::evaluate(
        "spec intervals
rule once: 5+3...10
rule twice: 5+3...10+3
rule first_low: lower once
rule first_high: upper once
rule second_low: lower twice
rule second_high: upper twice
rule width_with_allowance: (5+3...10) + 3",
        "intervals",
    );
    assert_eq!(answer["first_low"], 8);
    assert_eq!(answer["first_high"], 10);
    assert_eq!(answer["second_low"], 8);
    assert_eq!(answer["second_high"], 13);
    assert_eq!(answer["width_with_allowance"], 5);
}
