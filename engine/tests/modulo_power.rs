#![cfg(feature = "compiler")]

use lemma_engine::{data, Engine, Outcome, Value};

fn assert_rule_number(rule: Outcome, expected: rust_decimal::Decimal) {
    assert!(rule.violations().is_empty());
    let step = rule.explain().last().expect("explanation");
    assert!(
        step.value().expect("value") == expected,
        "expected {expected}, got {rule:?}"
    );
}

#[test]
fn test_modulo_simple() {
    let mut engine = Engine::new();
    engine
        .load((
            "test",
            r#"
spec test
data a: 10
data b: 3
rule remainder: a mod b
"#,
        ))
        .unwrap();
    let response = engine.evaluate("test", "2026", "2026", data! {}).unwrap();
    let result = response.get("remainder").unwrap();
    assert_rule_number(result, rust_decimal::Decimal::ONE);
}

#[test]
fn test_power_simple() {
    let mut engine = Engine::new();
    engine
        .load((
            "test",
            r#"
spec test
data base: 2
data exponent: 3
rule result: base ^ exponent
"#,
        ))
        .unwrap();
    let response = engine.evaluate("test", "2026", "2026", data! {}).unwrap();
    let result = response.get("result").unwrap();
    assert_rule_number(result, rust_decimal::Decimal::from(8));
}

#[test]
fn test_modulo_in_expression() {
    let mut engine = Engine::new();
    engine
        .load((
            "test",
            r#"
spec test
data value: 17
rule is_even: (value mod 2) is 0
rule is_odd: (value mod 2) is 1
"#,
        ))
        .unwrap();
    let response = engine.evaluate("test", "2026", "2026", data! {}).unwrap();

    let is_even = response.get("is_even").unwrap();
    assert!(matches!(is_even.value(), Some(Value::Boolean(false))));

    let is_odd = response.get("is_odd").unwrap();
    assert!(matches!(is_odd.value(), Some(Value::Boolean(true))));
}

#[test]
fn test_power_with_fractions() {
    let mut engine = Engine::new();
    engine
        .load((
            "test",
            r#"
spec test
data base: 4
rule square_root: base ^ 0.5
"#,
        ))
        .unwrap();
    let response = engine.evaluate("test", "2026", "2026", data! {}).unwrap();
    let result = response.get("square_root").unwrap();
    assert_rule_number(result, rust_decimal::Decimal::from(2));
}

#[test]
fn test_combined_operations() {
    let mut engine = Engine::new();
    engine
        .load((
            "test",
            r#"
spec test
data x: 10
data y: 3
rule calculation: (x mod y) + (2 ^ 3)
"#,
        ))
        .unwrap();
    let response = engine.evaluate("test", "2026", "2026", data! {}).unwrap();
    let result = response.get("calculation").unwrap();
    assert_rule_number(result, rust_decimal::Decimal::from(9));
}

#[test]
fn test_modulo_negative_dividend_is_floored() {
    let mut engine = Engine::new();
    engine
        .load((
            "test",
            r#"
spec test
data a: -7
data b: 3
rule remainder: a mod b
"#,
        ))
        .unwrap();
    let response = engine.evaluate("test", "2026", "2026", data! {}).unwrap();
    let result = response.get("remainder").unwrap();
    assert_rule_number(result, rust_decimal::Decimal::from(2));
}

#[test]
fn test_modulo_negative_divisor_is_floored() {
    let mut engine = Engine::new();
    engine
        .load((
            "test",
            r#"
spec test
data a: 7
data b: -3
rule remainder: a mod b
"#,
        ))
        .unwrap();
    let response = engine.evaluate("test", "2026", "2026", data! {}).unwrap();
    let result = response.get("remainder").unwrap();
    assert_rule_number(result, rust_decimal::Decimal::from(-2));
}

#[test]
fn test_modulo_floored_identity() {
    // a == floor(a/b)*b + (a mod b) for both sign combinations.
    let mut engine = Engine::new();
    engine
        .load((
            "test",
            r#"
spec test
data a: -7
data b: 3
data c: 7
data d: -3
rule rem_neg_dividend: a mod b
rule rem_neg_divisor: c mod d
"#,
        ))
        .unwrap();
    let response = engine.evaluate("test", "2026", "2026", data! {}).unwrap();
    assert_rule_number(
        response.get("rem_neg_dividend").unwrap(),
        rust_decimal::Decimal::from(2),
    );
    assert_rule_number(
        response.get("rem_neg_divisor").unwrap(),
        rust_decimal::Decimal::from(-2),
    );
}
