#![cfg(feature = "compiler")]

#[path = "support/explain.rs"]
mod explain;
use lemma_engine::data;

fn assert_rule_ref_field(spec: &str, name: &str, result: &str, text: &str) {
    let outcome = explain::evaluate(
        include_str!("fixtures/explain/deferred_row_field.lemma"),
        spec,
        "first_bonus",
        data! {},
        "2026",
    );
    let graph = outcome.explain();
    let doc = serde_json::to_value(graph).unwrap();
    let root = graph.root().unwrap();
    let [_, field] = root.reads[..] else {
        panic!("receiver and its selected field")
    };
    assert_eq!(graph[field].path(), "items.1.bonus");
    let [binding] = graph[field].reads[..] else {
        panic!("one binding")
    };
    let source = *graph[binding].reads.last().expect("bound rule");
    assert_eq!(doc["steps"][source]["path"], name);
    assert_eq!(doc["steps"][source]["formatted"], result);
    assert_eq!(graph.to_string(), text);
}

#[test]
fn row_field_bound_to_a_root_rule_narrates_as_the_rule() {
    assert_rule_ref_field(
        "own_rule",
        "extra",
        "5",
        include_str!("fixtures/explain/deferred_row_field_own_rule.ascii.txt"),
    )
}
#[test]
fn row_field_bound_to_a_member_rule_narrates_as_the_member_rule() {
    assert_rule_ref_field(
        "member_rule",
        "src.rate",
        "7",
        include_str!("fixtures/explain/deferred_row_field_member_rule.ascii.txt"),
    )
}
