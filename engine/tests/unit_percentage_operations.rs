#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{data, Engine, Value};
use rust_decimal::Decimal;

#[test]
fn test_unit_subtract_percentage_rejected() {
    let code = r#"
        spec pricing

        data quantity: 10
        data discount: 10%

        rule price: 200 - discount
        "#;
    document::expect_plan_error(code, "scale explicitly");
}

#[test]
fn test_unit_add_percentage_rejected() {
    let code = r#"
        spec tax_calculation

        data base_price: 100
        data tax_rate: 8.5%

        rule price_with_tax: base_price + tax_rate
        "#;
    document::expect_plan_error(code, "scale explicitly");
}

#[test]
fn test_unit_multiply_percentage() {
    let mut engine = Engine::new();
    engine
        .load((
            "ops.lemma",
            r#"
        spec unit_percentage_ops

        data price: 50
        data increase: 20%

        rule scaled: price * increase
        "#,
        ))
        .unwrap();
    let answer = engine
        .evaluate("unit_percentage_ops", "2026", "2026", data! {})
        .unwrap();
    let root = answer["scaled"].explain().root().unwrap();
    assert!(root.value().unwrap() == Decimal::TEN);
    assert_eq!(root.format(), Some("10"));
}

#[test]
fn test_complex_discount_scenario_rejected() {
    let code = r#"
        spec complex_pricing

        data base_price: 1000
        data bulk_discount: 15%

        rule after_bulk: base_price - bulk_discount
        "#;
    document::expect_plan_error(code, "scale explicitly");
}

#[test]
fn test_percentage_arithmetic() {
    let mut engine = Engine::new();
    engine
        .load((
            "percentage.lemma",
            r#"
        spec percentage_ops

        data discount_a: 5%
        data discount_b: 10%
        data tax_rate: 15%
        data compound_rate: 20%

        rule combined_discount: discount_a + discount_b
        rule net_rate: tax_rate - discount_a
        rule compound: compound_rate * compound_rate
        rule price_ratio: compound_rate / discount_a
        "#,
        ))
        .unwrap();
    let answer = engine
        .evaluate("percentage_ops", "2026", "2026", data! {})
        .unwrap();
    for (name, expected) in [
        ("combined_discount", Decimal::new(15, 2)),
        ("net_rate", Decimal::new(10, 2)),
        ("compound", Decimal::new(4, 2)),
        ("price_ratio", Decimal::from(4)),
    ] {
        let root = answer[name].explain().root().unwrap();
        let Some(Value::Ratio(ratio)) = root.value() else {
            panic!("expected a ratio for {name}")
        };
        assert!(Value::Number(ratio) == expected, "{name}");
        assert_eq!(root.format(), answer[name].format());
    }
}
