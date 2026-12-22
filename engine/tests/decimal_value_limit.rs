#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

use rust_decimal::Decimal;

fn magnitude_overflow_boundary_spec() -> String {
    let max_decimal = Decimal::MAX.normalize().to_string();
    format!(
        r#"
spec magnitude_overflow_boundary
data max_val: {max_decimal}
data two: 2
rule huge: max_val * two
rule safe: huge / two
"#
    )
}

#[test]
fn rule_retains_result_exceeding_decimal_max() {
    let max_decimal = Decimal::MAX.normalize().to_string();
    let code = format!(
        r#"
spec decimal_limit
data max_val: {max_decimal}
data two: 2
rule over_limit: max_val * two
"#
    );

    let a = document::load_ok(&code)
        .evaluate("decimal_limit", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(
        a["over_limit"].format(),
        Some("158456325028528675187087900670")
    );
}

#[test]
fn magnitude_overflow_intermediate_stored_exactly_explain_result_not_vetoed() {
    use lemma_engine::{data, Engine, Value};
    let mut engine = Engine::new();
    engine.load(&magnitude_overflow_boundary_spec()).unwrap();
    let answer = engine
        .evaluate("magnitude_overflow_boundary", "2026", "2026", data! {})
        .unwrap();
    let huge = &answer["huge"];
    let root = huge.explain().root().unwrap();
    assert!(matches!(root.value(), Some(Value::Number(_))));
    assert!(root.violations().is_empty());
    assert!(huge.violations().is_empty());
    assert_eq!(
        serde_json::to_value(root).unwrap()["formatted"],
        "158456325028528675187087900670"
    );
}

#[test]
fn magnitude_overflow_boundary_full_eval_huge_and_safe_succeed() {
    let plan = document::load_ok(magnitude_overflow_boundary_spec())
        .plan("magnitude_overflow_boundary")
        .unwrap();
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(a["huge"].format(), Some("158456325028528675187087900670"));
    assert!(a["safe"].value().unwrap() == Decimal::MAX);
}

#[test]
fn magnitude_overflow_boundary_targeted_safe_succeeds() {
    let plan = document::load_ok(magnitude_overflow_boundary_spec())
        .plan("magnitude_overflow_boundary")
        .unwrap();
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(plan.depends_on("2026", "safe"), Some(vec!["huge"]));
    let safe = a.get("safe").unwrap();
    assert!(safe.value().unwrap() == Decimal::MAX);
}
