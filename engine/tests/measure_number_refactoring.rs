#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn test_measure_op_measure_same_type_allowed() {
    use lemma_engine::{data, Engine, InputValue::Amount, Value};
    let mut engine = Engine::new();
    engine
        .load(
            r#"spec test
data money: measure
  -> unit eur: 1.00
  -> unit usd: 0.84

data price1: money
data price2: money

rule total: price1 + price2
rule difference: price1 - price2
rule quotient: price1 / price2"#,
        )
        .unwrap();
    let answer = engine
        .evaluate(
            "test",
            "2026",
            "2026",
            data! {
                "price1":Amount(10.into(),"eur".into()),
                "price2":Amount(5.into(),"eur".into())
            },
        )
        .unwrap();
    for (name, display) in [("total", "15 eur"), ("difference", "5 eur")] {
        let result = &answer[name];
        assert!(result.violations().is_empty());
        let root = result.explain().root().unwrap();
        assert!(matches!(root.value(), Some(Value::Amount(..))));
        assert_eq!(root.format(), Some(display));
        assert_eq!(result.format(), Some(display));
        assert!(result.amount_in("eur").is_some());
        assert!(result.amount_in("usd").is_some());
    }
    let quotient = &answer["quotient"];
    assert_eq!(answer["quotient"], 2);
    let root = quotient.explain().root().unwrap();
    assert!(matches!(root.value(), Some(Value::Number(_))));
    assert_eq!(root.format(), Some("2"));
    assert_eq!(quotient.format(), Some("2"));
}

#[test]
fn test_measure_op_number_allowed() {
    let a = document::load_ok(
        r#"spec test
data money: measure
  -> unit eur: 1.00

data price: money
data multiplier: number

rule scaled: price * multiplier
rule divided: price / multiplier"#,
    )
    .evaluate(
        "test",
        "2026",
        "2026",
        lemma_engine::data! {"price":"10 eur","multiplier":2},
    )
    .unwrap();
    document::assert_amount(&a["scaled"], "eur", 20, 1);
    document::assert_amount(&a["divided"], "eur", 5, 1);
}

#[test]
fn test_number_op_measure_allowed() {
    let a = document::load_ok(
        r#"spec test
data money: measure
  -> unit eur: 1.00

data multiplier: number
data price: money
data other: money

rule scaled: multiplier * price
rule cancelled: (multiplier / price) * other"#,
    )
    .evaluate(
        "test",
        "2026",
        "2026",
        lemma_engine::data! {"multiplier":2,"price":"10 eur","other":"10 eur"},
    )
    .unwrap();
    document::assert_amount(&a["scaled"], "eur", 20, 1);
    assert_eq!(a["cancelled"], 2);
}

#[test]
fn test_ratio_op_number_allowed() {
    let a = document::load_ok(
        r#"spec test
data ratio_value: ratio
data multiplier: number

rule result: ratio_value * multiplier"#,
    )
    .evaluate(
        "test",
        "2026",
        "2026",
        lemma_engine::data! {"ratio_value":"50%","multiplier":2},
    )
    .unwrap();
    assert_eq!(a["result"], 1);
}

#[test]
fn test_ratio_op_measure_allowed() {
    let a = document::load_ok(
        r#"spec test
data money: measure
  -> unit eur: 1.00

data ratio_value: ratio
data price: money

rule result: ratio_value * price"#,
    )
    .evaluate(
        "test",
        "2026",
        "2026",
        lemma_engine::data! {"ratio_value":"50%","price":"10 eur"},
    )
    .unwrap();
    document::assert_amount(&a["result"], "eur", 5, 1);
}

#[test]
fn test_measure_op_ratio_allowed() {
    let a = document::load_ok(
        r#"spec test
data money: measure
  -> unit eur: 1.00

data price: money
data ratio_value: ratio

rule result: price * ratio_value"#,
    )
    .evaluate(
        "test",
        "2026",
        "2026",
        lemma_engine::data! {"price":"10 eur","ratio_value":"50%"},
    )
    .unwrap();
    document::assert_amount(&a["result"], "eur", 5, 1);
}

#[test]
fn test_measure_comparison_same_type_allowed() {
    let a = document::load_ok(
        r#"spec test
data money: measure
  -> unit eur: 1.00

data price1: money
data price2: money

rule is_greater: price1 > price2
rule is_equal: price1 is price2"#,
    )
    .evaluate(
        "test",
        "2026",
        "2026",
        lemma_engine::data! {"price1":"10 eur","price2":"5 eur"},
    )
    .unwrap();
    assert!(matches!(
        a["is_greater"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(matches!(
        a["is_equal"].value(),
        Some(lemma_engine::Value::Boolean(false))
    ));
}

#[test]
fn test_all_arithmetic_operators_measure_same_type() {
    let a = document::load_ok(
        r#"spec test
data money: measure
  -> unit eur: 1.00

data a: money
data b: money

rule add: a + b
rule subtract: a - b
rule divide: a / b"#,
    )
    .evaluate(
        "test",
        "2026",
        "2026",
        lemma_engine::data! {"a":"10 eur","b":"3 eur"},
    )
    .unwrap();
    document::assert_amount(&a["add"], "eur", 13, 1);
    document::assert_amount(&a["subtract"], "eur", 7, 1);
    let Some(lemma_engine::Value::Number(q)) = a["divide"].value() else {
        panic!("expected a number")
    };
    assert!(!q.is_negative());
    assert_eq!(q.numerator().limbs, [10]);
    assert_eq!(q.denominator().limbs, [3]);
    assert_eq!(
        document::load_err(
            r#"spec test_mod
data money: measure -> unit eur: 1.00
data a: money
data divisor: number
rule modulo: a mod divisor"#
        ),
        "source-1.lemma:100..113: Cannot apply 'mod' to a and number. Both modulo operands must be numbers."
    );
    assert_eq!(
        document::load_err(
            r#"spec test_pow
data money: measure -> unit eur: 1.00
data a: money
rule power: a ^ 2"#
        ),
        "source-1.lemma:78..83: anonymous intermediate at rule boundary: declare a measure with matching units"
    );
    assert_eq!(
        document::load_err(
            r#"spec test2
data money: measure -> unit eur: 1.00
data a: money
data b: money
rule multiply: a * b"#
        ),
        "source-1.lemma:92..97: anonymous intermediate at rule boundary: declare a measure with matching units"
    );
}

#[test]
fn test_number_operations_all_operators() {
    let a = document::load_ok(
        r#"spec test
data a: number
data b: number

rule add: a + b
rule subtract: a - b
rule multiply: a * b
rule divide: a / b
rule modulo: a mod b
rule power: a ^ b"#,
    )
    .evaluate("test", "2026", "2026", lemma_engine::data! {"a":10,"b":3})
    .unwrap();
    assert_eq!(a["add"], 13);
    assert_eq!(a["subtract"], 7);
    assert_eq!(a["multiply"], 30);
    let Some(lemma_engine::Value::Number(q)) = a["divide"].value() else {
        panic!("expected a number")
    };
    assert!(!q.is_negative());
    assert_eq!(q.numerator().limbs, [10]);
    assert_eq!(q.denominator().limbs, [3]);
    assert_eq!(a["modulo"], 1);
    assert_eq!(a["power"], 1000);
}

#[test]
fn test_complex_mixed_operations() {
    let a=document::load_ok(r#"spec test
data money: measure
  -> unit eur: 1.00

data base_price: money
data discount_ratio: ratio
data tax_multiplier: number
data quantity: number

rule discounted: base_price * discount_ratio
rule with_tax: discounted * tax_multiplier
rule total: with_tax * quantity"#).evaluate("test","2026","2026", lemma_engine::data!{"base_price":"100 eur","discount_ratio":"90%","tax_multiplier":rust_decimal::Decimal::from_str_exact("1.2").unwrap(),"quantity":5}).unwrap();
    document::assert_amount(&a["discounted"], "eur", 90, 1);
    document::assert_amount(&a["with_tax"], "eur", 108, 1);
    document::assert_amount(&a["total"], "eur", 540, 1);
}

#[test]
fn test_primitive_measure_and_number_types() {
    let a = document::load_ok(
        r#"spec test
data money: measure
  -> unit eur: 1.00
  -> minimum 0 eur

data measure_value: money
data number_value: number

rule result: measure_value * number_value"#,
    )
    .evaluate(
        "test",
        "2026",
        "2026",
        lemma_engine::data! {"measure_value":"10 eur","number_value":2},
    )
    .unwrap();
    document::assert_amount(&a["result"], "eur", 20, 1);
}
