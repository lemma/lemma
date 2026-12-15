#![cfg(feature = "compiler")]

use lemma_engine::{data, Engine, Outcome, Requirement};
fn assert_source(outcome: &Outcome, requirement: Requirement, path: &str) {
    assert!(outcome.value().is_none());
    let sources = outcome.violations();
    assert_eq!(sources.len(), 1);
    assert_eq!(sources[0].requirement, requirement);
    assert_eq!(sources[0].path, path);
    if requirement == Requirement::Present {
        assert!(outcome.needed().contains(path));
    }
}
#[test]
fn test_missing_data_propagation_through_rule_reference() {
    let mut engine = Engine::new();

    // Referenced spec with a rule that requires a data
    let private_spec = r#"
spec private_rules
data base_price: number
data quantity: number
rule total_before_discount: base_price * quantity
rule final_total: total_before_discount
"#;

    // Main spec that references the other spec
    let main_spec = r#"
spec rules_and_unless
uses rules: private_rules
  -> with base_price: 500
rule total: rules.final_total
"#;

    engine.load(("private.lemma", private_spec)).unwrap();
    engine.load(("main.lemma", main_spec)).unwrap();
    let answer = engine
        .evaluate("rules_and_unless", "2026", data! {})
        .unwrap();
    assert_source(&answer["total"], Requirement::Present, "rules.quantity");
    assert!(!answer["total"].needed().contains("rules.base_price"));
}

// Test that rules not depending on missing data still evaluate correctly
#[test]
fn test_rules_without_missing_data_still_evaluate() {
    let mut engine = Engine::new();

    let spec = r#"
spec test_spec
data price: number
data quantity: number
rule subtotal: price * quantity
rule message: "Order processed"
"#;

    engine.load(spec).unwrap();
    let answer = engine
        .evaluate("test_spec", "2026", data! {"price":10})
        .unwrap();
    assert_source(&answer["subtotal"], Requirement::Present, "quantity");
    assert_eq!(answer["message"].format(), Some("Order processed"));
}

// A reference whose target has no value at eval time must surface as a
// MissingData veto at any rule consuming the reference, naming the
// reference path (not the target path, which is an implementation detail).
#[test]
fn reference_with_missing_target_vetoes_as_missing_data() {
    let code = r#"
spec inner
data slot: number

spec outer
uses i: inner
rule r: i.slot
"#;
    let mut engine = Engine::new();
    engine.load(("missing.lemma", code)).unwrap();
    let answer = engine.evaluate("outer", "2026", data! {}).unwrap();
    assert_source(&answer["r"], Requirement::Present, "i.slot");
}

// Rule-target reference whose target rule returns a Veto must propagate
// that veto to any consumer.
#[test]
fn rule_target_reference_veto_propagates_to_consumer() {
    let code = r#"
spec inner
data denom: 0
rule divided: 10 / denom

spec root_spec
uses i: inner
rule out: i.divided
"#;
    let mut engine = Engine::new();
    engine.load(("missing.lemma", code)).unwrap();
    let answer = engine.evaluate("root_spec", "2026", data! {}).unwrap();
    assert_source(&answer["out"], Requirement::DivisorNotZero, "i.divided");
}

// Unary minus and reciprocal over an unbound input veto with Missing data
// (they used to abort the process: the operand passed no veto check).
#[test]
fn unary_minus_and_reciprocal_over_unbound_input_veto_with_missing_data() {
    let code = r#"
spec unary
data b: number
rule negated: -b
rule inverted: 1 / b
rule negated_explained: -b
"#;
    let mut engine = lemma_engine::Engine::new();
    engine.load(("unary.lemma", code)).expect("load");
    for explain in [false, true] {
        let response = engine
            .evaluate("unary", "2026", lemma_engine::data! {})
            .expect("evaluate");
        for rule in ["negated", "inverted", "negated_explained"] {
            let result = &response[rule];
            assert!(result.value().is_none(), "{rule}");
            let violations = result.violations();
            let [source] = violations.as_slice() else {
                panic!("one missing input expected: {violations:?}")
            };
            assert_eq!(source.path, "b");
            assert_eq!(source.requirement, lemma_engine::Requirement::Present);
            if explain {
                let root = result.explain().root().expect("unary");
                assert_eq!(root.member.as_deref(), Some(rule));
                assert_eq!(root.violations().len(), 1);
                assert_eq!(root.violations()[0].path, "b");
            }
            assert!(result.needed().contains("b"), "{rule}, explain={explain}");
        }
    }
}
