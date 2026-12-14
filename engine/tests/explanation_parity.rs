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
fn decimal_limit_veto_is_visible_to_the_explanation() {
    let result = huge_number();
    let causes = result.violations();
    let [cause] = causes.as_slice() else {
        panic!("expected a decimal limit violation")
    };
    let message = "The calculated result exceeds the decimal value limit.";
    assert_eq!(cause.message.as_deref(), Some(message));
    let root = result.explain().root().unwrap();
    assert!(root.value().is_some());
    assert_eq!(serde_json::to_value(root).unwrap()["formatted"], message);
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

fn short_circuit() -> lemma_engine::Outcome {
    evaluate(
        r#"
spec vision
data flag: boolean
data expensive_check: boolean
rule r: flag and expensive_check
"#,
        "vision",
        "r",
        data! {"flag":false,"expensive_check":true},
        "2026",
    )
}

#[test]
fn explanation_narrates_operands_the_evaluator_skipped() {
    let result = short_circuit();
    assert_eq!(result.format(), Some("false"));
    assert!(result
        .explain()
        .to_string()
        .lines()
        .any(|line| line.ends_with("expensive_check: true")));
}

#[test]
fn short_circuit_has_no_read_for_skipped_operand() {
    let result = short_circuit();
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
