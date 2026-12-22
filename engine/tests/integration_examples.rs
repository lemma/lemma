#![cfg(feature = "compiler")]

//! Tests for all integration test examples
//!
//! Ensures all example files in cli/tests/integrations/examples/ are valid and can be evaluated

#[path = "support/document.rs"]
pub mod document;

use lemma_engine::{data, Engine, Value};
fn load_examples() -> Engine {
    let mut engine = Engine::new();

    // Load all example files - paths relative to lemma/ crate
    let examples = [
        "../cli/tests/integrations/examples/01_simple_data.lemma",
        "../cli/tests/integrations/examples/02_rules_and_unless.lemma",
        "../cli/tests/integrations/examples/03_spec_references.lemma",
        "../cli/tests/integrations/examples/04_unit_conversions.lemma",
        "../cli/tests/integrations/examples/05_date_handling.lemma",
        "../cli/tests/integrations/examples/06_tax_calculation.lemma",
        "../cli/tests/integrations/examples/07_shipping_policy.lemma",
        "../cli/tests/integrations/examples/08_rule_references.lemma",
        "../cli/tests/integrations/examples/09_stress_test.lemma",
        "../cli/tests/integrations/examples/10_compensation_policy.lemma",
        "../cli/tests/integrations/examples/11_spec_composition.lemma",
    ];

    for path in examples {
        let content = std::fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("Failed to read {}: {}", path, e));
        engine.load((path, content.as_str())).unwrap();
    }
    engine
}

#[test]
fn test_02_rules_and_unless() {
    let response = load_examples()
        .evaluate(
            "rules_and_unless",
            "2026",
            "2026",
            data! {"base_price":100,"quantity":10,"is_premium":true,"customer_age":17},
        )
        .unwrap();
    let root = response["final_total"].explain().root().unwrap();
    assert_eq!(root.spec, "rules_and_unless");
    assert!(root.value().unwrap() == rust_decimal::Decimal::from(800));
    let age = response["age_validation"].explain().root().unwrap();
    assert!(age.value().is_none());
    assert_eq!(
        age.violations()[0].message.as_deref(),
        Some("Customer must be 18 or older")
    );
}

#[test]
fn test_03_spec_references() {
    let response = load_examples()
        .evaluate("specific_employee", "2026", "2026", data! {})
        .unwrap();
    let root = response["salary_with_bonus"].explain().root().unwrap();
    assert_eq!(root.spec, "specific_employee");
    assert!(root.value().unwrap() == rust_decimal::Decimal::from(99000));
    assert!(
        matches!(response["employee_summary"].value(), Some(Value::Text(s)) if s=="Alice Smith")
    );
}

#[test]
fn test_04_unit_conversions() {
    let engine = load_examples();
    let a = engine
        .evaluate("unit_conversions", "2026", "2026", data! {})
        .unwrap();
    assert_eq!(
        a["duration_hours"].explain().root().unwrap().spec,
        "unit_conversions"
    );
    document::assert_amount(&a["duration_hours"], "hour", 3, 2);
    document::assert_amount(&a["duration_seconds"], "second", 5400, 1);
    assert!(matches!(
        a["is_quick_processing"].value(),
        Some(Value::Boolean(true))
    ));
}

#[test]
fn test_05_date_handling() {
    let engine = load_examples();
    let a = engine
        .evaluate(
            "date_handling",
            "2026",
            "2026",
            data! {"current_date":lemma_engine::InputValue::Date("2024-06-15".into())},
        )
        .unwrap();
    assert_eq!(
        a["probation_end_date"].explain().root().unwrap().spec,
        "date_handling"
    );
    assert_eq!(a["probation_end_date"].format(), Some("2024-05-30"));
    assert!(matches!(
        a["is_probation_complete"].value(),
        Some(Value::Boolean(true))
    ));
}

#[test]
fn test_08_rule_references() {
    let engine = load_examples();
    let rules = engine
        .evaluate("rule_references", "2026", "2026", data! {})
        .unwrap();
    assert_eq!(
        rules["driving_status"].explain().root().unwrap().spec,
        "rule_references"
    );
    assert!(matches!(
        rules["can_drive_legally"].value(),
        Some(Value::Boolean(true))
    ));
    assert!(
        matches!(rules["driving_status"].value(),Some(Value::Text(s)) if s=="Can drive legally")
    );
    let a = engine
        .evaluate("eligibility_check", "2026", "2026", data! {})
        .unwrap();
    for name in ["can_travel_internationally", "eligibility_message"] {
        assert_eq!(a[name].explain().root().unwrap().spec, "eligibility_check");
        let failures = a[name].violations();
        assert_eq!(failures.len(), 1);
        assert_eq!(failures[0].path, "can_travel_internationally");
        assert_eq!(
            failures[0].message.as_deref(),
            Some("Valid travel documents required")
        );
    }
}
