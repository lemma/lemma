include!("support/unavailable.rs");

unavailable! { fixtures;
use indexmap::IndexMap;
use lemma::DateTimeValue;
use lemma::Engine;

/// Test that when a rule in a referenced spec fails due to missing data,
/// the error message correctly shows "Missing data" instead of "Rule not found"
/// when another rule references it.
}
unavailable! { "Per-rule missing input enumeration";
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

    engine
        .load([(
            lemma::SourceType::Path(std::sync::Arc::new(std::path::PathBuf::from(
                "private.lemma",
            ))),
            private_spec.to_string(),
        )])
        .unwrap();
    engine
        .load([(
            lemma::SourceType::Path(std::sync::Arc::new(std::path::PathBuf::from("main.lemma"))),
            main_spec.to_string(),
        )])
        .unwrap();

    let now = DateTimeValue::now();
    // Evaluate with missing quantity data
    let response = engine
        .evaluate(
            None,
            "rules_and_unless",
            Some(&now),
            IndexMap::new(),
            None,
            false,
        )
        .unwrap();

    let total_rule = response
        .results
        .values()
        .find(|r| r.rule.name == "total")
        .expect("total rule should be in results");

    assert!(total_rule.vetoed, "total should be vetoed");
    assert_eq!(
        total_rule.missing_data(),
        &["rules.quantity"],
        "with binds base_price; quantity stays unbound under uses alias"
    );
    assert_eq!(
        total_rule.veto_reason.as_deref(),
        Some("Required data 'rules.quantity' was not provided."),
        "got: {:?}",
        total_rule.veto_reason
    );
}
}

// Test that rules not depending on missing data still evaluate correctly
unavailable! { "Per-rule missing input enumeration";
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

    engine
        .load([(lemma::SourceType::Volatile, spec.to_string())])
        .unwrap();

    let mut data = IndexMap::new();
    data.insert("price".to_string(), "10".into());

    let now = DateTimeValue::now();
    let response = engine
        .evaluate(None, "test_spec", Some(&now), data, None, false)
        .unwrap();

    // subtotal should fail due to missing measure
    let subtotal_rule = response
        .results
        .values()
        .find(|r| r.rule.name == "subtotal")
        .expect("subtotal rule should be in results");
    assert!(
        subtotal_rule.vetoed,
        "subtotal should be Veto due to missing quantity"
    );

    // message should still evaluate successfully (doesn't depend on missing data, None)
    let message_rule = response
        .results
        .values()
        .find(|r| r.rule.name == "message")
        .expect("message rule should be in results");
    assert!(
        !message_rule.vetoed,
        "message rule should evaluate successfully"
    );
    assert_eq!(
        message_rule
            .result
            .as_ref()
            .expect("rule result value")
            .text
            .as_deref(),
        Some("Order processed")
    );
}
}

// A reference whose target has no value at eval time must surface as a
// MissingData veto at any rule consuming the reference, naming the
// reference path (not the target path, which is an implementation detail).
unavailable! { "Per-rule missing input enumeration";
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
    engine
        .load([(
            lemma::SourceType::Path(std::sync::Arc::new(std::path::PathBuf::from(
                "missing.lemma",
            ))),
            code.to_string(),
        )])
        .unwrap();

    let now = DateTimeValue::now();
    let resp = engine
        .evaluate(None, "outer", Some(&now), IndexMap::new(), None, false)
        .expect("evaluates");

    let rr = resp.results.get("r").expect("rule 'r'");
    assert!(rr.vetoed, "expected MissingData veto");
    match rr.veto_detail.as_ref().expect("veto detail") {
        lemma::VetoType::MissingData { data, .. } => {
            assert_eq!(
                data.input_key(),
                "i.slot",
                "missing-data veto must name the slot under the import alias"
            );
        }
        other => panic!("expected MissingData veto, got: {:?}", other),
    }
}
}

// Rule-target reference whose target rule returns a Veto must propagate
// that veto to any consumer.
unavailable! { "Per-rule missing input enumeration";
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
    engine
        .load([(
            lemma::SourceType::Path(std::sync::Arc::new(std::path::PathBuf::from(
                "missing.lemma",
            ))),
            code.to_string(),
        )])
        .expect("rule-target reference must be accepted at plan time");

    let now = DateTimeValue::now();
    let resp = engine
        .evaluate(None, "root_spec", Some(&now), IndexMap::new(), None, false)
        .expect("evaluator must run; veto is a domain result, not an error");

    let rr = resp.results.get("out").expect("rule 'out'");
    assert!(rr.vetoed, "expected propagated veto");
    let s = rr.veto_reason.as_deref().expect("veto reason");
    assert!(
        s.contains("Division by zero"),
        "rule-target reference must propagate the exact veto reason of the target rule, \
         got: {s}"
    );
}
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
