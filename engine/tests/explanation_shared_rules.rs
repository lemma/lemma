//! Shared-rule explanation graph: linear size, stack-safe format/serialize.

use lemma_engine::{data, Engine, ExplanationGraph, Outcome};
use std::fmt::Write;

fn load(code: &str) -> Engine {
    let mut engine = Engine::new();
    engine.load(code).expect("load");
    engine
}

fn evaluate_explain(engine: &Engine, spec: &str, tip: &str) -> Outcome {
    engine
        .evaluate(spec, "2026", data! {"x": 1})
        .expect("evaluate")[tip]
        .clone()
}

// The chain fixtures have one data member x and rules r1 through rN.
fn chain_rules(graph: &ExplanationGraph) -> Vec<&str> {
    graph
        .iter()
        .filter_map(|step| step.member.as_deref())
        .filter(|name| name.starts_with('r'))
        .collect()
}

#[test]
fn diamond_chain_explanation_is_linear() {
    let mut code = String::from("spec diamond\ndata x: number\nrule r1: x\n");
    for i in 2..=40 {
        writeln!(code, "rule r{i}: r{} + r{}", i - 1, i - 1).unwrap();
    }
    let engine = load(&code);
    let response = evaluate_explain(&engine, "diamond", "r40");
    let graph = response.explain();
    assert_eq!(
        chain_rules(graph),
        (1..=40).map(|i| format!("r{i}")).collect::<Vec<_>>()
    );
    let text = graph.to_string();
    let lines = text.lines().count();
    assert!(
        lines < 200,
        "ASCII must stay linear in 40 rules, got {lines} lines:\n{text}"
    );
    assert_eq!(text.matches("(see above)").count(), 39);
}

#[test]
fn see_above_on_repeated_rule_ref() {
    let engine = load(
        r#"
spec s
data x: number
rule a: x + 1
rule b: a + a
"#,
    );
    let response = evaluate_explain(&engine, "s", "b");
    let graph = response.explain();
    let members: Vec<_> = graph
        .iter()
        .filter_map(|step| step.member.as_deref())
        .collect();
    assert_eq!(members, ["x", "a", "b"]);
    let text = graph.to_string();
    assert_eq!(
        text.matches("a:").count(),
        2,
        "a appears twice (expand + see above):\n{text}"
    );
    assert_eq!(text.matches("a: 2 (see above)").count(), 1);
}

#[test]
fn self_list_double_read_is_linear_not_exponential() {
    const DEPTH: usize = 12;
    let mut engine = Engine::with_limits(lemma_engine::Limits {
        rows: DEPTH,
        steps: 5000,
    });
    engine
        .load(
            r#"
spec part
data quantity: number
data components: part list
rule unit_cost:
  1 + (components -> sum unit_cost) + (components -> max unit_cost)
"#,
        )
        .expect("load recursive part");
    let mut data = data! {"quantity": 1};
    for _ in 0..DEPTH {
        data = data! {"quantity": 1, "components": vec![data]};
    }
    let response = engine.evaluate("part", "2026", data).expect("evaluate");
    let graph = response["unit_cost"].explain();
    let rows = graph
        .iter()
        .filter(|step| step.member.as_deref() == Some("unit_cost") && !step.instance.is_empty())
        .count();
    assert_eq!(rows, DEPTH, "one unit_cost per row");
    let text = graph.to_string();
    assert!(
        text.matches("(see above)").count() >= DEPTH,
        "sum+max of same child must reuse:\n{text}"
    );
    let json = serde_json::to_string(graph).expect("serialize");
    assert!(
        json.len() < 200_000,
        "JSON must stay linear, len={}",
        json.len()
    );
}

#[test]
fn ten_thousand_rule_chain_explains_on_small_stack() {
    const N: usize = 10_000;
    let mut code = String::with_capacity(N * 24);
    write!(code, "spec deep\ndata x: number\nrule r1: x + 1\n").unwrap();
    for i in 2..=N {
        writeln!(code, "rule r{i}: r{} + 1", i - 1).unwrap();
    }
    // A chain with N additions and N name reads exceeds the default step budget.
    let mut engine = Engine::with_limits(lemma_engine::Limits {
        rows: 0,
        steps: 4 * N,
    });
    engine.load(&code).expect("load deep chain");
    let tip = format!("r{N}");
    let handle = std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(move || {
            let response = evaluate_explain(&engine, "deep", &tip);
            let graph = response.explain();
            let text = graph.to_string();
            let json = serde_json::to_string(graph).expect("json");
            (text.len(), json.len(), chain_rules(graph).len())
        })
        .expect("spawn");
    let (text_len, json_len, rules_len) = handle.join().expect("join");
    assert_eq!(rules_len, N);
    assert!(text_len > 0 && json_len > 0);
}

#[test]
fn explanation_json_is_deterministic() {
    let engine = load(
        r#"
spec s
data x: number
rule a: x
rule b: a + a
"#,
    );
    let mut first = None;
    for _ in 0..20 {
        let response = evaluate_explain(&engine, "s", "b");
        let json = serde_json::to_string(response.explain()).expect("json");
        match &first {
            None => first = Some(json),
            Some(prev) => assert_eq!(&json, prev, "explanation JSON must be byte-identical"),
        }
    }
}

#[test]
fn children_are_rule_refs_not_nested_rules() {
    let engine = load(
        r#"
spec s
data x: number
rule a: x
rule b: a + 1
"#,
    );
    let response = evaluate_explain(&engine, "s", "b");
    let json = serde_json::to_value(response.explain()).expect("json");
    let steps = json["steps"].as_array().expect("steps");
    assert_eq!(steps.last().unwrap()["member"], "b");
    for (index, step) in steps.iter().enumerate() {
        for child in step["reads"].as_array().expect("references") {
            assert!(child.as_u64().expect("numeric reference") < index as u64);
        }
    }
    let reference = steps
        .iter()
        .find(|step| step["expression"] == "a" && step["member"].is_null())
        .expect("a reference");
    let id = reference["reads"][0].as_u64().expect("a index");
    assert_eq!(steps[id as usize]["member"], "a");
}
