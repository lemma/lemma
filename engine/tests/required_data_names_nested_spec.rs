#![cfg(feature = "compiler")]

use lemma_engine::{data, parsing::PrimitiveKind, Engine, Requirement};

#[test]
fn necessary_data_include_nested_spec_data_for_local_rule_deps() {
    let code = r#"
spec money
data money: measure
  -> unit eur: 1
  -> unit usd: 0.84

spec pricing
uses money
data quantity: 10
data is_member: false
data price: money.money
rule discount: 0%
  unless quantity >= 10 then 10%
  unless quantity >= 50 then 20%
  unless is_member then 15%
rule discount_amount: price * discount
rule total: price - discount_amount
  unless price < 50 eur then price

spec cashier
uses calc: pricing
rule total: calc.total
"#;

    let mut engine = Engine::new();
    engine.load(code).unwrap();
    let plan = engine.plan("cashier").unwrap();
    let pricing = engine.plan("pricing").unwrap();
    assert!(pricing
        .show("2026")
        .unwrap()
        .declaration
        .data
        .iter()
        .any(|entry| entry.reference.name == "price"));
    assert_eq!(
        pricing.primitive("2026", "price"),
        Some(PrimitiveKind::Measure)
    );
    assert_eq!(pricing.measure_name("2026", "price"), Some("money"));
    let answer = plan.evaluate("2026", "2026", data! {}).unwrap();
    let total = &answer["total"];
    assert!(total.needed().contains("calc.price"));
    assert!(!total.needed().contains("calc.quantity"));
    assert!(!total.needed().contains("calc.is_member"));
    let sources = total.violations();
    assert_eq!(sources.len(), 1);
    assert_eq!(sources[0].path, "calc.price");
    assert_eq!(sources[0].requirement, Requirement::Present);
    let supplied = plan
        .evaluate(
            "2026",
            "2026",
            data! {"calc.price":lemma_engine::InputValue::Amount(100.into(),"eur".into())},
        )
        .unwrap();
    assert_eq!(supplied["total"].format(), Some("90 eur"));
}

#[test]
fn lookup_returns_none_for_unknown_rule() {
    let mut engine = Engine::new();
    engine.load("spec test\ndata x: 1\nrule y: x").unwrap();
    let answer = engine.evaluate("test", "2026", "2026", data! {}).unwrap();
    assert!(answer.get("nonexistent").is_none());
    assert_eq!(answer["y"], 1);
}
