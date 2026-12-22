#![cfg(feature = "compiler")]

use lemma_engine::{data, Engine};
use rust_decimal::Decimal;

#[test]
fn decimal_max_multiply_preserves_the_exact_integer() {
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
        .evaluate("bigint_exact", "2026", "2026", data! {})
        .expect("evaluation must complete");

    let rule = response
        .get("multiplied")
        .expect("product rule must be present");

    assert_eq!(rule.violations().len(), 0);
    assert_eq!(rule.format(), Some("158456325028528675187087900670"));
    let Some(lemma_engine::Value::Number(n)) = rule.value() else {
        panic!("expected a number")
    };
    assert!(!n.is_negative());
    assert_eq!(
        n.numerator().limbs.as_slice(),
        &[u32::MAX - 1, u32::MAX, u32::MAX, 1]
    );
    assert_eq!(n.denominator().limbs.as_slice(), &[1]);
}
