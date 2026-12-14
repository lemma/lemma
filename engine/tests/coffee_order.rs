//! Integration test for coffee_order example
//!
//! Tests `uses`, qualified parent types, inline type declarations with constraints, and complex rule chains

include!("support/unavailable.rs");

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{data, Engine, Value};
use rust_decimal::Decimal;

fn load_coffee_order() -> Engine {
    let mut engine = Engine::new();

    // Load the examples spec first (contains money and priority types)
    let examples = r#"
spec examples

data money: measure
  -> unit eur: 1.00
  -> unit gbp: 1.17
  -> minimum 0 eur

data priority: text
  -> option "low"
  -> option "medium"
  -> option "high"
"#;

    let coffee_order = r#"
spec coffee_order

uses examples

data coffee: text
  -> option "espresso"
  -> option "latte"
  -> option "cappuccino"
  -> option "mocha"

data size: text
  -> option "small"
  -> option "medium"
  -> option "large"
  -> option "extra large"

data price           : examples.money
data priority        : examples.priority
data number_of_cups  : number -> maximum 10
data has_loyalty_card: boolean

rule ordered_priority: veto "Unknown priority"
  unless priority is "low"    then 1
  unless priority is "medium" then 2
  unless priority is "high"   then 3

rule base_price: veto "Unknown type of coffee"
  unless coffee is "espresso"   then 2.50 eur
  unless coffee is "latte"      then 3.50 eur
  unless coffee is "cappuccino" then 3.50 eur
  unless coffee is "mocha"      then 4.00 eur

rule size_multiplier: veto "Unknown size of coffee"
  unless size is "small"  then 0.80
  unless size is "medium" then 1.00
  unless size is "large"  then 1.20

rule price_per_cup: base_price * size_multiplier

rule subtotal: price_per_cup * number_of_cups

rule loyalty_discount: 0.0
  unless has_loyalty_card then 0.10

rule discount_amount: subtotal * loyalty_discount

rule total: subtotal - discount_amount
"#;

    engine.load(("examples.lemma", examples)).unwrap();
    engine.load(("coffee_order.lemma", coffee_order)).unwrap();
    engine
}

fn assert_euros(answer: &lemma_engine::Answer, name: &str, numerator: u32, denominator: u32) {
    document::assert_amount(&answer[name], "eur", numerator, denominator);
    let step = answer[name].explain().root().unwrap();
    let Some(Value::Amount(parts, ..)) = step.value() else {
        panic!("expected a measure")
    };
    assert!(!parts.is_negative());
    assert_eq!(parts.numerator().limbs, [numerator]);
    assert_eq!(parts.denominator().limbs, [denominator]);
    assert_eq!(step.format(), answer[name].format());
}

#[test]
fn test_coffee_order_espresso_small_no_loyalty() {
    let answer = load_coffee_order()
        .evaluate(
            "coffee_order",
            "2026",
            data! {"coffee":"espresso","size":"small","number_of_cups":2,"has_loyalty_card":false},
        )
        .unwrap();
    assert_euros(&answer, "base_price", 5, 2);
    assert!(
        answer["size_multiplier"]
            .explain()
            .root()
            .unwrap()
            .value()
            .unwrap()
            == Decimal::new(80, 2)
    );
    assert_euros(&answer, "price_per_cup", 2, 1);
    assert_euros(&answer, "subtotal", 4, 1);
    assert!(
        answer["loyalty_discount"]
            .explain()
            .root()
            .unwrap()
            .value()
            .unwrap()
            == Decimal::ZERO
    );
    assert_euros(&answer, "total", 4, 1);
}

#[test]
fn test_coffee_order_latte_large_with_loyalty() {
    let answer = load_coffee_order()
        .evaluate(
            "coffee_order",
            "2026",
            data! {"coffee":"latte","size":"large","number_of_cups":3,"has_loyalty_card":true},
        )
        .unwrap();
    assert_euros(&answer, "base_price", 7, 2);
    assert!(
        answer["size_multiplier"]
            .explain()
            .root()
            .unwrap()
            .value()
            .unwrap()
            == Decimal::new(120, 2)
    );
    assert!(
        answer["loyalty_discount"]
            .explain()
            .root()
            .unwrap()
            .value()
            .unwrap()
            == Decimal::new(10, 2)
    );
    assert_euros(&answer, "subtotal", 63, 5);
    assert_euros(&answer, "total", 567, 50);
}

unavailable! { "Formatted rule result strings";
#[test]
fn test_coffee_order_ordered_priority() {
    let engine = load_coffee_order();
    let now = DateTimeValue::now();

    // Test priority mapping
    let priorities = ["low", "medium", "high"];
    let expected_values = ["1", "2", "3"];

    for (priority, expected) in priorities.iter().zip(expected_values.iter()) {
        let data_values = IndexMap::from([("priority".to_string(), (*priority).into())]);
        let response = engine
            .evaluate(None, "coffee_order", Some(&now), data_values, None, true)
            .expect("Evaluation failed");

        let ordered_priority = response
            .results
            .values()
            .find(|r| r.rule.name == "ordered_priority")
            .expect("ordered_priority rule not found");

        assert_eq!(
            ordered_priority.result().expect("result").to_string(),
            *expected,
            "priority '{}' should map to {}, got: {}",
            priority,
            expected,
            ordered_priority.result().unwrap_or("")
        );
    }
}
}

unavailable! { "Veto status and formatted veto reasons";
#[test]
fn test_coffee_order_invalid_size_veto() {
    let engine = load_coffee_order();
    let now = DateTimeValue::now();

    // Size "extra large" is defined in the inline type constraint, but size_multiplier
    // only handles small/medium/large, so it should veto
    let data_values = IndexMap::from([
        ("coffee".to_string(), "espresso".into()),
        ("size".to_string(), "extra large".into()),
        ("number_of_cups".to_string(), "1".into()),
    ]);
    let response = engine
        .evaluate(None, "coffee_order", Some(&now), data_values, None, true)
        .expect("Evaluation should complete (even with veto)");

    let size_multiplier = response
        .results
        .values()
        .find(|r| r.rule.name == "size_multiplier")
        .expect("size_multiplier rule not found");

    // size_multiplier should veto because "extra large" is not handled
    assert!(
        size_multiplier.vetoed,
        "size_multiplier should veto for 'extra large' size"
    );

    // price_per_cup and subsequent rules must veto when size_multiplier vetoes
    let price_per_cup = response
        .results
        .values()
        .find(|r| r.rule.name == "price_per_cup")
        .expect("price_per_cup");
    assert!(
        price_per_cup.vetoed,
        "price_per_cup should fail when size_multiplier vetoes"
    );
    let subtotal = response
        .results
        .values()
        .find(|r| r.rule.name == "subtotal")
        .expect("subtotal");
    assert!(
        subtotal.vetoed,
        "subtotal should fail when price_per_cup vetoes"
    );
    let total = response
        .results
        .values()
        .find(|r| r.rule.name == "total")
        .expect("total");
    assert!(total.vetoed, "total should fail when subtotal vetoes");
}
}
