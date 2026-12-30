#![cfg(feature = "compiler")]

use lemma_engine::{data, Engine, Value};
use rust_decimal::Decimal;

#[test]
fn test_duration_conversion_properties() {
    let mut engine = Engine::new();
    engine
        .load((
            "test",
            r#"
spec test
uses lemma units
data duration: 60 minute
rule to_hours: duration as hour
"#,
        ))
        .unwrap();
    let answer = engine.evaluate("test", "2026", "2026", data! {}).unwrap();
    let result = &answer["to_hours"];
    let root = result.explain().root().unwrap();
    assert!(matches!(root.value(), Some(Value::Amount(..))));
    assert_eq!(root.format(), Some("1 hour"));
    let hours = result.amount_in("hour").unwrap();
    assert!(Value::Number(hours) == Decimal::ONE);
}
