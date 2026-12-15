#![cfg(feature = "compiler")]

//! An explanation reflects the same outcome, including failed conditions.
//! Short-circuited operands remain in the formula without invented reads.

#[path = "support/explain.rs"]
mod explain;

use explain::evaluate;
use lemma_engine::{data, Requirement};

#[test]
fn vetoed_unless_condition_explains_the_veto_not_a_branch() {
    let result = evaluate(
        r#"
spec condition_veto
data input: number
rule guard: input
  unless input > 1000 then veto "too large"
rule r: 1
  unless guard > 50 then 2
"#,
        "condition_veto",
        "r",
        data! {"input":2000},
        "2026",
    );
    assert!(result.value().is_none());
    let graph = result.explain();
    let root = graph.root().unwrap();
    assert!(root.value().is_none());
    let sources = result.violations();
    for causes in [sources.as_slice(), root.violations()] {
        let [cause] = causes else {
            panic!("expected a single failed guard")
        };
        assert_eq!(cause.requirement, Requirement::Stated);
        assert_eq!(cause.message.as_deref(), Some("too large"));
    }
    assert_eq!(graph.body(), "guard > 50");
    assert_eq!(graph.to_string().lines().next(), Some("r: too large"));
}

#[test]
fn missing_data_unless_condition_explains_the_missing_data() {
    let result = evaluate(
        r#"
spec condition_missing
data input: number
rule guard: input
  unless input > 1000 then veto "too large"
rule r: 1
  unless guard > 50 then 2
"#,
        "condition_missing",
        "r",
        data! {},
        "2026",
    );
    assert!(result.value().is_none());
    let graph = result.explain();
    let root = graph.root().unwrap();
    assert!(root.value().is_none());
    let sources = result.violations();
    for causes in [sources.as_slice(), root.violations()] {
        let [cause] = causes else {
            panic!("expected a single missing input")
        };
        assert_eq!(cause.requirement, Requirement::Present);
        assert_eq!(cause.path, "input");
    }
    assert_eq!(
        graph.to_string().lines().next(),
        Some("r: Required data 'input' was not provided.")
    );
}

fn huge_number() -> lemma_engine::Outcome {
    evaluate(
        r#"
spec decimal_limit
rule huge: 10 ^ 100
"#,
        "decimal_limit",
        "huge",
        data! {},
        "2026",
    )
}

#[test]
fn large_integer_keeps_exact_digits_in_the_explanation_value() {
    let result = huge_number();
    assert!(result.violations().is_empty());
    let root = result.explain().root().unwrap();
    let expected = format!("1{}", "0".repeat(100));
    assert_eq!(
        serde_json::to_value(root).unwrap()["value"],
        serde_json::json!({"type":"number","value":{"negative":false,"numerator":expected,"denominator":"1"}})
    );
}

#[test]
fn exact_large_integer_survives_explanation() {
    let result = huge_number();
    let expected = format!("1{}", "0".repeat(100));
    assert_eq!(result.format(), Some(expected.as_str()));
    let graph = result.explain();
    let root = graph.root().unwrap();
    assert!(root.violations().is_empty());
    assert_eq!(root.format(), result.format());
    let json = serde_json::to_value(root).unwrap();
    assert_eq!(json["formatted"], expected);
}

fn conjunction(flag: bool) -> lemma_engine::Outcome {
    evaluate(
        r#"
spec vision
data flag: boolean
data expensive_check: boolean
rule r: flag and expensive_check
"#,
        "vision",
        "r",
        data! {"flag":flag,"expensive_check":true},
        "2026",
    )
}

#[test]
fn explanation_narrates_both_operands_when_both_are_read() {
    let result = conjunction(true);
    assert_eq!(result.format(), Some("true"));
    let graph = result.explain();
    assert_eq!(graph.root().unwrap().reads.len(), 2);
    assert_eq!(
        graph.to_string(),
        "r: true\n└─ flag and expensive_check\n   ├─ flag: true\n   └─ expensive_check: true"
    );
}

#[test]
fn short_circuit_has_no_read_for_skipped_operand() {
    let result = conjunction(false);
    assert_eq!(result.format(), Some("false"));
    let graph = result.explain();
    assert_eq!(graph.body(), "flag and expensive_check");
    assert_eq!(graph.root().unwrap().reads.len(), 1);
    assert!(graph
        .iter()
        .all(|s| s.member.as_deref() != Some("expensive_check")));
    assert_eq!(
        graph.to_string(),
        "r: false\n└─ flag and expensive_check\n   └─ flag: false"
    );
}

#[test]
fn comparison_explanation_includes_operand_values() {
    let result = evaluate(
        r#"
spec comparison_operands
data a: number
data b: number
rule active: a >= b
"#,
        "comparison_operands",
        "active",
        data! {"a":7,"b":3},
        "2026",
    );
    assert_eq!(result.format(), Some("true"));
    let graph = result.explain();
    assert_eq!(
        graph.to_string(),
        "active: true\n└─ a >= b\n   ├─ a: 7\n   └─ b: 3"
    );
}
