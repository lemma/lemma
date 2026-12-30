#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn test_percentage_subtract_rejected() {
    let code = r#"
spec pricing
data discount: 25%
rule net_multiplier: 1 - discount
"#;

    let mut engine = lemma_engine::Engine::new();
    let result = document::plan_all(&mut engine, code);
    assert!(
        result.is_err(),
        "number - ratio should be rejected at planning"
    );
    let msg = result.unwrap_err().to_string();
    assert_eq!(msg,"source-1.lemma:54..66: Cannot apply '-' to number and ratio. To apply a ratio, scale explicitly with multiplication.");
}

#[test]
fn test_duration_operations() {
    let code = r#"
spec scheduling
uses lemma units
data meeting_length: 30 minute
rule double_meeting: meeting_length * 2
"#;
    let response = document::evaluate(code, "scheduling");
    document::assert_amount(&response["double_meeting"], "minute", 60, 1);
    assert_eq!(
        response["double_meeting"]
            .explain()
            .root()
            .unwrap()
            .format(),
        Some("60 minute")
    );
}

#[test]
fn test_date_arithmetic_with_duration() {
    use lemma_engine::{data, parsing::PrimitiveKind};
    let engine = document::load_ok(
        r#"
spec dates
uses lemma units
data start: 2024-01-15
rule end: start + 7 day
"#,
    );
    let plan = engine.plan("dates").unwrap();
    assert_eq!(plan.primitive("2026", "end"), Some(PrimitiveKind::Date));
    let answer = plan.evaluate("2026", "2026", data! {}).unwrap();
    let root = answer["end"].explain().root().unwrap();
    assert_eq!(root.format(), Some("2024-01-22"));
}

#[test]
fn test_boolean_operations() {
    let answer = document::evaluate(
        r#"
spec logic
data is_active: true
data is_premium: false
rule can_access: is_active and not is_premium
"#,
        "logic",
    );
    let root = answer["can_access"].explain().root().unwrap();
    assert!(matches!(
        root.value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}
