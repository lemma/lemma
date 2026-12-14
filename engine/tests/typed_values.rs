include!("support/unavailable.rs");
#[path = "support/document.rs"]
pub mod document;

unavailable! { fixtures;
use indexmap::IndexMap;
use lemma::DateTimeValue;
use lemma::{ValueKind, *};
}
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
    assert!(
        msg.contains("scale explicitly"),
        "expected hint, got: {}",
        msg
    );
}

unavailable! { "Typed literal results with presentation metadata";
#[test]
fn test_duration_operations() {
    let code = r#"
spec scheduling
uses lemma std
data meeting_length: 30 minute
rule double_meeting: meeting_length * 2
"#;

    let mut engine = Engine::new();
    engine
        .load([(lemma::SourceType::Volatile, code.to_string())])
        .unwrap();

    let now = DateTimeValue::now();
    let response = engine
        .evaluate(None, "scheduling", Some(&now), IndexMap::new(), None, true)
        .unwrap();
    let rule = response.results.get("double_meeting").unwrap();
    let measure = rule
        .result
        .as_ref()
        .expect("rule result value")
        .measure
        .as_ref()
        .expect("measure map");
    assert_eq!(
        measure.get("minute").copied(),
        Some(rust_decimal::Decimal::from(60)),
        "30 minute * 2 = 60 minute"
    );
}
}

#[test]
fn test_date_arithmetic_with_duration() {
    use lemma_engine::{data, parsing::PrimitiveKind};
    let engine = document::load_ok(
        r#"
spec dates
uses lemma std
data start: 2024-01-15
rule end: start + 7 day
"#,
    );
    let plan = engine.plan("dates", "2026").unwrap();
    assert_eq!(plan.primitive("end"), Some(PrimitiveKind::Date));
    let answer = plan.evaluate(data! {}).unwrap();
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
