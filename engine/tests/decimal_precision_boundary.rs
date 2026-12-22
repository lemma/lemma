#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn rule_result_rounds_excess_precision_at_output() {
    let a = document::load_ok(
        r#"
spec precision
rule third: 1 / 3
"#,
    )
    .evaluate("precision", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(a["third"].format(), Some("0.3333333333333333333333333333"));
    let Some(lemma_engine::Value::Number(v)) = a["third"].value() else {
        panic!("expected a number")
    };
    assert_eq!(v.numerator().limbs, [1]);
    assert_eq!(v.denominator().limbs, [3]);
}

#[test]
fn rule_result_retains_tiny_terminating_value_at_output() {
    let a = document::load_ok(
        r#"
spec tiny
rule dust: 1 / (10 ^ 30)
"#,
    )
    .evaluate("tiny", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(a["dust"].format(), Some("0.000000000000000000000000000001"));
}

#[test]
fn value_over_decimal_max_is_exact_at_output() {
    let max = rust_decimal::Decimal::MAX.normalize().to_string();
    let code = format!(
        r#"
spec overflow
data max_val: {max}
data two: 2
rule multiplied: max_val * two
"#
    );
    let a = document::load_ok(&code)
        .evaluate("overflow", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(
        a["multiplied"].format(),
        Some("158456325028528675187087900670")
    );
}

#[test]
fn intermediate_exceeding_decimal_range_stored_exactly_at_output() {
    use lemma_engine::{data, Engine, Value};
    use rust_decimal::Decimal;
    let max = Decimal::MAX.normalize().to_string();
    let code = format!(
        r#"
spec magnitude_overflow_boundary
data max_val: {max}
data two: 2
rule huge: max_val * two
rule safe: huge / two
"#
    );
    let mut engine = Engine::new();
    engine.load(&code).unwrap();
    let plan = engine.plan("magnitude_overflow_boundary").unwrap();
    let answer = plan.evaluate("2026", "2026", data! {}).unwrap();
    let huge = &answer["huge"];
    let root = huge.explain().root().unwrap();
    assert!(matches!(root.value(), Some(Value::Number(_))));
    assert!(root.violations().is_empty());
    let plain = plan.evaluate("2026", "2026", data! {}).unwrap();
    assert!(plain["safe"].violations().is_empty());
    assert!(plain["safe"].value().unwrap() == Decimal::MAX);
    assert!(huge.violations().is_empty());
    assert_eq!(huge.format(), Some("158456325028528675187087900670"));
}

#[test]
fn accepted_measure_data_plans_and_evaluates_without_decimal_limit_rejection() {
    let a = document::load_ok(
        r#"
spec weight
data money: measure
  -> unit eur: 1
  -> unit milli: 0.001
  -> minimum 1000 eur
rule r: money
"#,
    )
    .evaluate(
        "weight",
        "2026",
        "2026",
        lemma_engine::data! {"money":lemma_engine::InputValue::Amount(1000.into(),"eur".into())},
    )
    .unwrap();
    document::assert_amount(&a["r"], "eur", 1000, 1);
}

#[test]
fn overlay_precision_constraint_rounds_excess_precision_at_input() {
    let plan = document::load_ok(
        r#"
spec price_check
data price: number -> precision 0.01
rule r: price
"#,
    )
    .plan("price_check")
    .unwrap();
    let bounds = plan.bounds("2026", "price").unwrap();
    assert_eq!(bounds.len(), 1);
    assert_eq!(
        bounds[0].command,
        lemma_engine::parsing::TypeConstraintCommand::Precision
    );
    assert_eq!(bounds[0].value.to_string(), "0.01");
    let rounded = plan
        .evaluate(
            "2026",
            "2026",
            lemma_engine::data! {"price":rust_decimal::Decimal::new(1234,3)},
        )
        .unwrap();
    assert_eq!(rounded["r"].format(), Some("1.23"));
    let a = plan
        .evaluate(
            "2026",
            "2026",
            lemma_engine::data! {"price":rust_decimal::Decimal::new(123,2)},
        )
        .unwrap();
    assert_eq!(a["r"].format(), Some("1.23"));
}

#[test]
fn measure_input_keeps_supplied_precision() {
    let a=document::load_ok(r#"
spec delivery
data cost: measure -> unit eur: 1 -> unit cent: 0.01
rule r: cost
"#).evaluate("delivery","2026","2026", lemma_engine::data!{"cost":lemma_engine::InputValue::Amount("1.234".parse().unwrap(),"eur".into())}).unwrap();
    for (unit, n, d) in [("eur", 617, 500), ("cent", 617, 5)] {
        let v = a["r"].amount_in(unit).unwrap();
        assert!(!v.is_negative());
        assert_eq!(v.numerator().limbs, [n]);
        assert_eq!(v.denominator().limbs, [d]);
    }
}
