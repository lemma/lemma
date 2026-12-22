#![cfg(feature = "compiler")]

//! Missing inputs and reads are local to the requested result.
#[path = "support/document.rs"]
pub mod document;
use document::present_paths;
use lemma_engine::{data, Answer, Data, Value};
const AND_LEFT_RULE_REF: &str = r#"
spec gate
data n: number
data secret: number
rule gate_rule: n > 0
rule main: gate_rule and secret > 0
rule pw: 0
  unless gate_rule then secret
"#;

fn evaluate_gate(data: Data) -> Answer {
    document::load_ok(AND_LEFT_RULE_REF)
        .evaluate("gate", "2026", "2026", data)
        .unwrap()
}

#[test]
fn unless_gated_dep_flag_false_empty_missing_data() {
    let answer = document::load_ok(
        r#"
spec gated
data amount: number
data flag: boolean
rule dep: amount * 2
rule total: 0
  unless flag then dep
"#,
    )
    .evaluate("gated", "2026", "2026", data! {"flag":false})
    .unwrap();
    assert_eq!(answer["total"], 0);
    assert!(present_paths(&answer, "total").is_empty());
    assert!(answer["total"]
        .explain()
        .iter()
        .all(|s| s.path() != "dep" && s.path() != "amount"));
}

#[test]
fn unless_gated_dep_flag_true_lists_amount() {
    let answer = document::load_ok(
        r#"
spec gated
data amount: number
data flag: boolean
rule dep: amount * 2
rule total: 0
  unless flag then dep
"#,
    )
    .evaluate("gated", "2026", "2026", data! {"flag":true})
    .unwrap();
    assert_eq!(present_paths(&answer, "total"), ["amount"]);
    assert!(answer["total"].value().is_none());
    assert!(answer["total"].explain().iter().any(|s| s.path() == "dep"));
}

#[test]
fn cross_spec_requested_rule_run() {
    let answer = document::load_ok(
        r#"
spec a
rule x: 7

spec b
uses a: a
rule y: a.x + 1
"#,
    )
    .evaluate("b", "2026", "2026", data! {})
    .unwrap();
    assert_eq!(answer["y"], 8);
    let graph = answer["y"].explain();
    assert_eq!(graph.iter().filter(|s| s.path() == "a.x").count(), 1);
    assert_eq!(graph.root().unwrap().path(), "y");
}

#[test]
fn rule_ref_and_left_true_lists_unbound_right_tip_run() {
    let answer = evaluate_gate(data! {"n":5});
    assert_eq!(present_paths(&answer, "main"), ["secret"]);
}

#[test]
fn rule_ref_and_left_true_lists_unbound_right_full_run() {
    let answer = evaluate_gate(data! {"n":5});
    assert_eq!(present_paths(&answer, "main"), ["secret"]);
    assert!(matches!(
        answer["gate_rule"].value(),
        Some(Value::Boolean(true))
    ));
    assert!(present_paths(&answer, "gate_rule").is_empty());
    assert_eq!(present_paths(&answer, "pw"), ["secret"]);
}

#[test]
fn rule_ref_and_missing_left_lists_both_operands() {
    let answer = evaluate_gate(data! {});
    assert_eq!(present_paths(&answer, "main"), ["n", "secret"]);
}

#[test]
fn rule_ref_and_left_false_is_false_without_missing_data() {
    let answer = evaluate_gate(data! {"n":-5});
    assert!(matches!(
        answer["main"].value(),
        Some(Value::Boolean(false))
    ));
    assert!(present_paths(&answer, "main").is_empty());
    assert!(answer["main"]
        .explain()
        .iter()
        .all(|s| s.path() != "secret"));
}

#[test]
fn rule_ref_piecewise_condition_true_lists_unbound_body() {
    let answer = evaluate_gate(data! {"n":5});
    assert_eq!(present_paths(&answer, "pw"), ["secret"]);
}

#[test]
fn full_run_lists_amount_on_dep_when_requested_total_does_not() {
    let answer = document::load_ok(
        r#"
spec gated
data amount: number
data flag: boolean
rule dep: amount * 2
rule total: 0
  unless flag then dep
"#,
    )
    .evaluate("gated", "2026", "2026", data! {"flag":false})
    .unwrap();
    assert_eq!(answer["total"], 0);
    assert!(present_paths(&answer, "total").is_empty());
    assert!(answer["total"]
        .explain()
        .iter()
        .all(|s| s.path() != "dep" && s.path() != "amount"));
    assert_eq!(present_paths(&answer, "dep"), ["amount"]);
}
