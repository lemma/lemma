#![cfg(feature = "compiler")]

#[path = "support/explain.rs"]
mod explain;
use explain::evaluate;
use lemma_engine::{data, InputValue, Requirement};

#[test]
fn explanation_generated_during_evaluation() {
    let outcome = evaluate(
        r#"
spec test_explanation
data base_value: 100
rule doubled: base_value * 2
"#,
        "test_explanation",
        "doubled",
        data! {},
        "2026",
    );
    let graph = outcome.explain();
    let root = graph.root().expect("rule");

    assert_eq!(outcome, 200);
    assert_eq!(root.member.as_deref(), Some("doubled"));
    assert_eq!(graph.body(), "base_value * 2");
    assert_eq!(
        graph.to_string(),
        "doubled: 200\n└─ base_value * 2\n   └─ base_value: 100"
    );
}

#[test]
fn explanation_with_rule_reference() {
    let outcome = evaluate(
        r#"
spec test_explanation_ref
data base_value: 50
rule doubled: base_value * 2
rule quadruple: doubled * 2
"#,
        "test_explanation_ref",
        "quadruple",
        data! {},
        "2026",
    );
    let graph = outcome.explain();
    let root = graph.root().expect("rule");

    assert_eq!(graph.body(), "doubled * 2");
    assert_eq!(root.op, "mul");
    let [name, literal] = root.reads[..] else {
        panic!("two operands")
    };
    let [reference] = graph[name].reads[..] else {
        panic!("reference to doubled")
    };
    assert_eq!(graph[reference].path(), "doubled");
    assert_eq!(graph[reference].body().as_deref(), Some("base_value * 2"));
    assert_eq!(graph[literal].expression(), "2");
    assert!(graph[literal].reads.is_empty());
    let json = serde_json::to_value(graph).unwrap();
    assert_eq!(json["steps"][reference]["body"], "base_value * 2");
    assert_eq!(json["steps"][literal]["reads"], serde_json::json!([]));
    assert_eq!(graph.to_string(),"quadruple: 200\n└─ doubled * 2\n   └─ doubled: 100\n      └─ base_value * 2\n         └─ base_value: 50");
}

#[test]
fn explanation_unless_branch_causes() {
    let outcome = evaluate(
        r#"
spec test_unless
data flag: false
rule out: 1 unless flag then 2
"#,
        "test_unless",
        "out",
        data! {},
        "2026",
    );
    let graph = outcome.explain();
    let root = graph.root().expect("rule");

    let [condition, winner] = root.reads[..] else {
        panic!("one cause and one result")
    };
    assert_eq!(graph[condition].expression(), "flag");
    assert_eq!(graph[condition].format(), Some("false"));
    assert_eq!(graph[winner].format(), Some("1"));
    assert_eq!(graph.body(), "1");
}

#[test]
fn explanation_user_veto() {
    let outcome = evaluate(
        r#"
spec test_veto
data price: -5
rule validated: price unless price < 0 then veto "negative"
"#,
        "test_veto",
        "validated",
        data! {},
        "2026",
    );
    let graph = outcome.explain();
    let root = graph.root().expect("rule");

    assert!(outcome.value().is_none());
    let [source] = root.violations() else {
        panic!("one stated violation")
    };
    assert_eq!(source.requirement, Requirement::Stated);
    assert_eq!(source.message.as_deref(), Some("negative"));
    assert_eq!(
        graph.to_string().lines().next(),
        Some("validated: negative")
    );
}

#[test]
fn explanation_cross_spec_rule() {
    let outcome = evaluate(
        r#"
spec helper
rule helper_value: 10

spec main
uses helper
rule use_cross_spec: helper.helper_value + 1
"#,
        "main",
        "use_cross_spec",
        data! {},
        "2026",
    );
    let graph = outcome.explain();
    let root = graph.root().expect("rule");

    assert_eq!(graph.body(), "helper.helper_value + 1");
    let child = &graph[root.reads[0]];
    assert_eq!(child.op, "project");
    let target = *child.reads.last().unwrap();
    assert_eq!(graph[target].path(), "helper.helper_value");
    assert_eq!(
        serde_json::to_value(graph).unwrap()["steps"][target]["path"],
        "helper.helper_value"
    );
    assert_eq!(
        graph.to_string(),
        "use_cross_spec: 11\n└─ helper.helper_value + 1\n   └─ helper.helper_value: 10"
    );
}

#[test]
fn explanation_explicit_alias_data_leaf_is_input_key() {
    let outcome = evaluate(
        r#"
spec item_bag
data weight: measure
  -> unit kg: 1

spec calc
uses bag: item_bag
rule total: bag.weight
"#,
        "calc",
        "total",
        data! {"bag.weight":InputValue::Amount(12.into(),"kg".into())},
        "2026",
    );
    let graph = outcome.explain();
    let root = graph.root().expect("rule");

    assert_eq!(graph[*root.reads.last().unwrap()].path(), "bag.weight");
    assert_eq!(graph.to_string(), "total: 12 kg\n└─ bag.weight: 12 kg");
}

#[test]
fn explanation_two_aliases_of_same_spec_stay_distinct() {
    let outcome = evaluate(
        r#"
spec src
data x: number

spec main
uses a: src
uses b: src
rule added: a.x + b.x
"#,
        "main",
        "added",
        data! {"a.x":1,"b.x":2},
        "2026",
    );
    let graph = outcome.explain();
    let root = graph.root().expect("rule");

    assert_eq!(root.format(), Some("3"));
    assert_eq!(
        graph.to_string(),
        "added: 3\n└─ a.x + b.x\n   ├─ a.x: 1\n   └─ b.x: 2"
    );
}

#[test]
fn explanation_missing_nested_data_matches_missing_data_key() {
    let outcome = evaluate(
        r#"
spec item_bag
data weight: measure
  -> unit kg: 1

spec calc
uses bag: item_bag
rule total: bag.weight
"#,
        "calc",
        "total",
        data! {},
        "2026",
    );
    let graph = outcome.explain();
    let root = graph.root().expect("rule");

    assert!(outcome.value().is_none());
    let [source] = root.violations() else {
        panic!("one missing input")
    };
    assert_eq!(source.requirement, Requirement::Present);
    assert_eq!(source.path, "bag.weight");
    assert!(outcome.needed().contains(&source.path));
    assert_eq!(
        graph.to_string().lines().next(),
        Some("total: Required data 'bag.weight' was not provided.")
    );
}

#[test]
fn explanation_conversion_operand_uses_input_key() {
    let outcome = evaluate(
        r#"
spec item_bag
data weight: measure
  -> unit kg: 1
  -> unit gram: 0.001

spec calc
uses bag: item_bag
rule in_grams: bag.weight as gram
"#,
        "calc",
        "in_grams",
        data! {"bag.weight":InputValue::Amount(2.into(),"kg".into())},
        "2026",
    );
    let graph = outcome.explain();
    let root = graph.root().expect("rule");

    assert_eq!(root.op, "conversion");
    let [operand] = root.reads[..] else {
        panic!("conversion reads only the amount")
    };
    let target = *graph[operand].reads.last().unwrap();
    assert_eq!(graph[target].path(), "bag.weight");
    assert_eq!(graph[target].format(), Some("2 kg"));
    assert_eq!(
        serde_json::to_value(graph).unwrap()["steps"][target]["path"],
        "bag.weight"
    );
    assert_eq!(root.format(), Some("2000 gram"));
    assert!(graph
        .to_string()
        .lines()
        .any(|line| line.trim_start_matches([' ', '│', '└', '─', '├']) == "bag.weight: 2 kg"));
}

#[test]
fn explanation_unit_conversion_steps() {
    let outcome = evaluate(
        r#"
spec t
data weight: measure -> unit kg: 1 -> unit gram: 0.001
data w: 2 kg
rule in_grams: w as gram
"#,
        "t",
        "in_grams",
        data! {},
        "2026",
    );
    let graph = outcome.explain();
    let root = graph.root().expect("rule");

    assert_eq!(root.op, "conversion");
    assert_eq!(root.format(), Some("2000 gram"));
    let [operand] = root.reads[..] else {
        panic!("one input")
    };
    assert_eq!(graph[operand].format(), Some("2 kg"));
    let doc = serde_json::to_value(graph).unwrap();
    let step = doc["steps"].as_array().unwrap().last().unwrap();
    assert_eq!(step["op"], "conversion");
    assert_eq!(step["formatted"], "2000 gram");
    assert_eq!(step["reads"], serde_json::json!([operand]));
}
