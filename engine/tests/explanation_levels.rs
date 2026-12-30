#![cfg(feature = "compiler")]

//! Explanations that stop after a number of levels, and continue from where they stopped.
use lemma_engine::{data, Answer, Data, Engine, ExplanationGraph, InputValue};
use std::num::NonZeroUsize;

const PART: &str = "spec part
data components: part list
data quantity: number
data own_cost: number
rule parts_cost: components -> sum(components.quantity * components.unit_cost)
rule unit_cost: own_cost + parts_cost
";

fn answer(source: &str, spec: &str, data: Data) -> Answer {
    let mut engine = Engine::new();
    engine.load(source).expect("load");
    engine
        .plan(spec)
        .expect("plan")
        .evaluate("2026", "2026", data)
        .expect("evaluate")
}

fn part(components: Vec<Data>) -> Data {
    data! {"quantity": 2, "own_cost": 3, "components": InputValue::Rows(components)}
}

fn levels(levels: usize) -> NonZeroUsize {
    NonZeroUsize::new(levels).expect("at least one level")
}

fn stops(graph: &ExplanationGraph) -> Vec<String> {
    let stops = graph.iter().filter(|step| step.more);
    stops.map(|step| step.path()).collect()
}

fn json(graph: &ExplanationGraph) -> serde_json::Value {
    serde_json::to_value(graph).expect("serialize")
}

#[test]
fn an_explanation_stops_after_the_given_levels() {
    let answer = answer(PART, "part", part(vec![part(vec![part(vec![])])]));
    let cost = &answer["unit_cost"];
    for (count, expected) in [
        (1, "parts_cost"),
        (2, "components.1.unit_cost"),
        (3, "components.1.parts_cost"),
        (4, "components.1.components.1.unit_cost"),
    ] {
        assert_eq!(stops(&cost.explain_to(levels(count))), [expected]);
    }
    let graph = cost.explain_to(levels(1));
    let stop = graph.iter().find(|step| step.more).expect("a stop");
    assert_eq!(stop.format(), Some("18"));
    assert!(stop.reads.is_empty());
    assert_eq!(
        graph.to_string(),
        "unit_cost: 21
└─ own_cost + parts_cost
   ├─ own_cost: 3
   └─ parts_cost: 18 (more)"
    );
}

#[test]
fn enough_levels_give_the_entire_explanation() {
    let answer = answer(PART, "part", part(vec![part(vec![part(vec![])])]));
    let cost = &answer["unit_cost"];
    let entire = json(cost.explain());
    assert_eq!(json(&cost.explain_to(levels(6))), entire);
    assert_ne!(json(&cost.explain_to(levels(5))), entire);
    let text = entire.to_string();
    assert!(!text.contains("\"more\""), "{text}");
}

#[test]
fn a_caller_can_continue_from_every_stop() {
    let row = || part(vec![part(vec![]), part(vec![part(vec![])])]);
    let answer = answer(PART, "part", part(vec![row(), row()]));
    let entire = answer["unit_cost"].explain();
    let mut found = std::collections::BTreeSet::new();
    let mut pending = vec!["unit_cost".to_owned()];
    while let Some(path) = pending.pop() {
        let outcome = answer.rule(&path).expect("a rule");
        let graph = outcome.explain_to(levels(1));
        let root = graph.root().expect("a root");
        assert_eq!(root.path(), path);
        assert!(!root.more);
        for step in graph.iter().filter(|step| !step.more) {
            found.insert((step.path(), step.expression(), step.op.clone()));
        }
        pending.extend(stops(&graph));
    }
    let expected = entire
        .iter()
        .map(|step| (step.path(), step.expression(), step.op.clone()))
        .collect();
    assert_eq!(found, expected);
}

#[test]
fn a_rule_that_is_read_at_two_levels_is_explained_at_the_first() {
    let source = "spec order
data amount: number
rule net: amount * 2
rule tax: net / 10
rule total: tax + net
";
    let answer = answer(source, "order", data! {"amount": 5});
    let total = &answer["total"];
    assert_eq!(stops(&total.explain_to(levels(1))), ["tax", "net"]);
    let graph = total.explain_to(levels(2));
    assert_eq!(json(&graph), json(total.explain()));
}

/// The appended list of an average has the path of the rule itself. Asking for that path gives
/// the average, so the explanation cannot stop there.
#[test]
fn an_explanation_never_stops_where_the_path_leads_elsewhere() {
    let source = include_str!("fixtures/explain/lists_with_avg.lemma");
    let answer = answer(source, "scores", Data::new());
    let average = &answer["average"];
    let graph = average.explain_to(levels(1));
    let inner = graph
        .iter()
        .find(|step| step.path() == "average" && step.op == "append")
        .expect("the appended list");
    assert!(!inner.more);
    assert!(!inner.reads.is_empty());
    assert_ne!(inner.format(), average.format());
}

#[test]
fn only_a_rule_can_be_requested_as_a_rule() {
    let answer = answer(PART, "part", part(vec![part(vec![])]));
    for rule in [
        "unit_cost",
        "Components.1.Unit_Cost",
        "components.1.parts_cost",
    ] {
        assert!(answer.rule(rule).is_ok(), "{rule}");
    }
    for other in [
        "own_cost",
        "components",
        "components.1",
        "components.1.own_cost",
        "components.2.unit_cost",
        "components.1.cost",
        "",
    ] {
        assert!(answer.rule(other).is_err(), "{other}");
    }
}

#[test]
fn rule_lookup_suggests_only_unambiguous_rules_on_the_selected_instance() {
    let tree = answer(PART, "part", part(vec![part(vec![])]));
    let Err(lemma_engine::Error::UnknownRule { path, suggestion }) =
        tree.rule("components.1.unit_cos")
    else {
        panic!("expected a rule diagnostic")
    };
    assert_eq!(path, "components.1.unit_cos");
    assert_eq!(suggestion.as_deref(), Some("components.1.unit_cost"));
    let pricing = answer(
        "spec pricing\ndata quantity: number\nrule cost: 1\nrule coat: 2",
        "pricing",
        Data::new(),
    );
    for name in ["cot", "quanity", "quantity"] {
        assert!(
            matches!(
                pricing.rule(name),
                Err(lemma_engine::Error::UnknownRule {
                    suggestion: None,
                    ..
                })
            ),
            "{name}"
        );
    }
}
