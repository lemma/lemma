#![cfg(feature = "compiler")]

//! Exact outcomes and dependency edges must agree before and after explanation.

#[path = "support/explain.rs"]
mod explain;

use explain::evaluate;
use lemma_engine::{data, Engine, Explanation, Requirement};

#[test]
fn explain_true_false_response_rule_value_parity() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec parity_oracle
data price: 100
data qty: 3
rule line: price * qty
rule total: line
"#,
        )
        .unwrap();
    let plan = engine.plan("parity_oracle", "2026").unwrap();
    let run = || plan.evaluate(data! {"price":100,"qty":3}).unwrap();
    let without = run();
    let with = run();
    assert_eq!(without.iter().len(), with.iter().len());
    for ((name, left), (other, right)) in without.iter().zip(with.iter()) {
        assert_eq!(name, other);
        let graph = right.explain();
        assert_eq!(graph.root().unwrap().member.as_deref(), Some(name));
        assert_eq!(left.format(), right.format());
        assert_eq!(left.format(), graph.root().unwrap().format());
        assert_eq!(
            serde_json::to_value(left.value()).unwrap(),
            serde_json::to_value(right.value()).unwrap()
        );
        assert!(left.violations().is_empty());
        assert!(right.violations().is_empty());
    }
    assert_eq!(with["total"], 300);
}

#[test]
fn folded_sqrt_product_explanation_embeds_both_sqrt_two_rules() {
    let product = evaluate(
        r#"
spec fold_embed_oracle
rule sqrt_two: sqrt 2
rule sqrt_product: sqrt_two * sqrt_two
"#,
        "fold_embed_oracle",
        "sqrt_product",
        data! {},
        "2026",
    );
    let before = product.format();
    let graph = product.explain();
    let root = graph.root().unwrap();
    assert_eq!(root.format(), before);
    assert_eq!(root.op, "mul");
    assert_eq!(root.reads.len(), 2);
    let json = serde_json::to_value(graph).unwrap();
    let steps = json["steps"].as_array().unwrap();
    assert_eq!(
        steps.iter().filter(|s| s["member"] == "sqrt_two").count(),
        1
    );
    for &read in &root.reads {
        let reference = &steps[read];
        assert_eq!(reference["expression"], "sqrt_two");
        assert!(!reference["formatted"].as_str().unwrap().is_empty());
        let &[target] = graph[read].reads.as_slice() else {
            panic!("expected a single rule reference")
        };
        assert_eq!(steps[target]["member"], "sqrt_two");
    }
    assert_eq!(before, Some("2"));
    assert_eq!(product, 2);
}

fn assert_choice<'a>(
    graph: &'a [Explanation],
    choice: &Explanation,
    guard: &str,
    held: &str,
    winner: &str,
) -> &'a Explanation {
    assert_eq!(choice.op, "choose");
    let &[condition, selected] = choice.reads.as_slice() else {
        panic!("choice must read one guard and one winner")
    };
    assert_eq!(graph[condition].expression, guard);
    assert_eq!(graph[condition].format(), Some(held));
    assert_eq!(graph[selected].expression, winner);
    assert_eq!(graph[selected].format(), choice.format());
    &graph[selected]
}

#[test]
fn static_true_unless_winner_explains_winner_not_default() {
    let out = evaluate(
        r#"
spec static_true_unless_oracle
rule out: 1 unless true then 2
"#,
        "static_true_unless_oracle",
        "out",
        data! {},
        "2026",
    );
    assert_eq!(out, 2);
    let graph = out.explain();
    assert_choice(graph, graph.root().unwrap(), "true", "true", "2");
    assert_eq!(graph.body(), "2");
}

#[test]
fn static_false_unless_explains_default_without_false_winner() {
    let out = evaluate(
        r#"
spec static_false_unless_oracle
rule out: 1 unless false then 2
"#,
        "static_false_unless_oracle",
        "out",
        data! {},
        "2026",
    );
    assert_eq!(out, 1);
    let graph = out.explain();
    assert_choice(graph, graph.root().unwrap(), "false", "false", "1");
    assert_eq!(graph.body(), "1");
}

#[test]
fn multi_hop_rule_ref_embeds_nest() {
    let c = evaluate(
        r#"
spec multi_hop_oracle
rule a: 10
rule b: a
rule c: b
"#,
        "multi_hop_oracle",
        "c",
        data! {},
        "2026",
    );
    assert_eq!(c, 10);
    let graph = c.explain();
    let json = serde_json::to_value(graph).unwrap();
    let steps = json["steps"].as_array().unwrap();
    assert_eq!(steps.iter().filter(|s| s["member"] == "b").count(), 1);
    let mut node = graph.root().unwrap();
    for (name, target) in [("c", "b"), ("b", "a")] {
        assert_eq!(node.member.as_deref(), Some(name));
        assert_eq!(node.expression, target);
        let &[read] = node.reads.as_slice() else {
            panic!("expected one rule link")
        };
        node = &graph[read];
        assert_eq!(node.member.as_deref(), Some(target));
    }
    assert_eq!(node.format(), Some("10"));
}

#[test]
fn nested_piecewise_outer_taken_explains_inner_winner() {
    let out = evaluate(
        r#"
spec nested_piecewise_oracle
data outer: true
data inner: true
rule inner_choice: 2 unless inner then 3
rule out: 1 unless outer then inner_choice
"#,
        "nested_piecewise_oracle",
        "out",
        data! {"outer":true,"inner":true},
        "2026",
    );
    assert_eq!(out, 3);
    let graph = out.explain();
    let root = graph.root().unwrap();
    let reference = assert_choice(graph, root, "outer", "true", "inner_choice");
    assert_eq!(serde_json::to_value(root).unwrap()["formatted"], "3");
    assert_eq!(
        graph
            .iter()
            .filter(|s| s.member.as_deref() == Some("inner_choice"))
            .count(),
        1
    );
    let &[read] = reference.reads.as_slice() else {
        panic!("expected inner choice")
    };
    assert_eq!(graph[read].member.as_deref(), Some("inner_choice"));
    assert_choice(graph, &graph[read], "inner", "true", "3");
}

#[test]
fn vetoed_unit_conversion_explains_with_veto_result() {
    let as_kg = evaluate(
        r#"
spec veto_conversion_oracle
data mass: measure -> unit kg: 1
data zero: 0
rule as_kg: (1 / zero) as kg
"#,
        "veto_conversion_oracle",
        "as_kg",
        data! {},
        "2026",
    );
    assert!(as_kg.value().is_none());
    let graph = as_kg.explain();
    let root = graph.root().unwrap();
    let [cause] = root.violations() else {
        panic!("expected division by zero")
    };
    assert_eq!(cause.requirement, Requirement::DivisorNotZero);
    let json = serde_json::to_value(graph).unwrap();
    assert!(json["steps"]
        .as_array()
        .unwrap()
        .iter()
        .any(|s| s["member"] == "zero" && s["formatted"] == "0"));
    assert_eq!(
        graph.to_string().lines().next(),
        Some("as_kg: Division by zero is not allowed.")
    );
}
