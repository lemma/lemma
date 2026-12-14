use lemma_engine::{data, Engine};
use rust_decimal::Decimal;

#[test]
fn decimal_max_multiply_vetoes_on_decimal_limit_not_numeric_overflow() {
    let max_decimal = Decimal::MAX.normalize().to_string();
    let code = format!(
        r#"
spec bigint_exact
data max_val: {max_decimal}
data two: 2
rule multiplied: max_val * two
"#
    );

    let mut engine = Engine::new();
    engine.load(&code).unwrap();

    let response = engine
        .evaluate("bigint_exact", "2026", data! {})
        .expect("evaluation must complete");

    let rule = response
        .get("multiplied")
        .expect("product rule must be present");

    assert!(!rule.violations().is_empty());
    assert_eq!(
        rule.violations()[0].message.as_deref(),
        Some("The calculated result exceeds the decimal value limit."),
        "rule_result_value_from_literal must veto magnitude overflow, not fail with numeric overflow"
    );
    assert_ne!(
        rule.violations()[0].message.as_deref(),
        Some("The numeric result overflowed."),
        "must not spuriously veto during exact rational evaluation before building RuleResultValue"
    );
}
