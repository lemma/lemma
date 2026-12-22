#![cfg(feature = "compiler")]

//! Sealed template inputs reject outer assignments. An open input reads its row value regardless of read order.
#[path = "support/document.rs"]
pub mod document;

use lemma_engine::{data, Requirement};

const TEMPLATE: &str = r#"
spec source
data base: number
rule out: base * 2

spec item
data rate: number
rule doubled_rate: rate * 2
uses s: source
  -> with base: doubled_rate
rule shown: s.out
"#;

fn open_order(consumer: &str) -> lemma_engine::Answer {
    let code = format!("{TEMPLATE}\n{consumer}");
    assert_eq!(
        document::load_err(&code),
        "source-1.lemma:127..150: duplicate binding for base"
    );
    let open = code.replace("  -> with base: doubled_rate\n", "");
    document::evaluate(&open, "order")
}
const LITERAL_ROW: &str = "uses item\ndata items: item list\n  -> with rate: 3, s.base: 5\n";
#[test]
fn literal_bound_slot_read_first() {
    let answer = open_order(&format!(
        "spec order\n{LITERAL_ROW}rule x_only: (items -> first).s.base\n"
    ));
    assert_eq!(answer["x_only"], 5);
}

#[test]
fn literal_bound_slot_read_after_rate() {
    let answer = open_order(&format!(
        "spec order\n{LITERAL_ROW}rule rate_then_x: (items -> first).rate + (items -> first).s.base\n"
    ));
    assert_eq!(answer["rate_then_x"], 8);
}

#[test]
fn literal_bound_slot_read_after_rule_of_row() {
    let answer = open_order(&format!(
        "spec order\n{LITERAL_ROW}rule shown_then_x: (items -> first).shown + (items -> first).s.base\n"
    ));
    assert_eq!(answer["shown_then_x"], 15);
}

#[test]
fn literal_bound_slot_both_orders_in_one_spec() {
    let answer = open_order(&format!(
        "spec order\n{LITERAL_ROW}rule rate_then_x: (items -> first).rate + (items -> first).s.base\nrule x_only: (items -> first).s.base\nrule shown: (items -> first).shown\n"
    ));
    assert_eq!(answer["x_only"], 5);
    assert_eq!(answer["rate_then_x"], 8);
    assert_eq!(answer["shown"], 10);
}
const DEFERRED_ROW: &str =
    "uses item\ndata seed: 7\nrule given: seed\ndata items: item list\n  -> with rate: 3, s.base: given\n";
#[test]
fn deferred_bound_slot_read_first() {
    let answer = open_order(&format!(
        "spec order\n{DEFERRED_ROW}rule x_only: (items -> first).s.base\n"
    ));
    assert_eq!(answer["x_only"], 7);
}

#[test]
fn deferred_bound_slot_read_after_rate() {
    let answer = open_order(&format!(
        "spec order\n{DEFERRED_ROW}rule rate_then_x: (items -> first).rate + (items -> first).s.base\n"
    ));
    assert_eq!(answer["rate_then_x"], 10);
}

#[test]
fn deferred_bound_slot_read_after_rule_of_row() {
    let answer = open_order(&format!(
        "spec order\n{DEFERRED_ROW}rule shown_then_x: (items -> first).shown + (items -> first).s.base\n"
    ));
    assert_eq!(answer["shown_then_x"], 21);
}

#[test]
fn unbound_row_slot_reads_the_template_rule() {
    let answer = document::evaluate(&format!("{TEMPLATE}\nspec order\nuses item\ndata items: item list\n  -> with rate: 3\nrule rate_then_x: (items -> first).rate + (items -> first).s.base\nrule x_only: (items -> first).s.base\n"),"order");
    assert_eq!(answer["x_only"], 6);
    assert_eq!(answer["rate_then_x"], 9);
}
const ALIAS_ROW: &str =
    "uses item\nuses a: item\n  -> with rate: 3, s.base: 5\ndata items: item list\n  -> with a\n";
#[test]
fn alias_copy_bound_slot_read_first() {
    let answer = open_order(&format!(
        "spec order\n{ALIAS_ROW}rule x_only: (items -> first).s.base\n"
    ));
    assert_eq!(answer["x_only"], 5);
}

#[test]
fn alias_copy_bound_slot_read_after_rule_of_row() {
    let answer = open_order(&format!(
        "spec order\n{ALIAS_ROW}rule shown_then_x: (items -> first).shown + (items -> first).s.base\n"
    ));
    assert_eq!(answer["shown_then_x"], 15);
}
/// A slot bound to a rule of a sibling import (`-> with slot: src.computed`) whose own
/// data is missing reports that data as missing. The missing-data walk reads the target
/// as a member cell of the owner plan, where `uses` hops live.
const SIBLING_RULE: &str = r#"
spec source_spec
data x: number
rule computed: x * 2

spec inner
data slot: number

spec outer
uses src: source_spec
uses i: inner
  -> with slot: src.computed
rule r: i.slot
"#;

#[test]
fn slot_bound_to_sibling_rule_reports_its_missing_data() {
    let answer = document::evaluate(SIBLING_RULE, "outer");
    let result = &answer["r"];
    assert!(result.value().is_none());
    assert!(result.needed().contains("src.x"));
    assert!(result
        .violations()
        .iter()
        .any(|v| v.path == "src.x" && v.requirement == Requirement::Present));
}

#[test]
fn slot_bound_to_sibling_rule_evaluates_with_its_data() {
    let engine = document::load_ok(SIBLING_RULE);
    let response = engine
        .evaluate("outer", "2026", "2026", data! {"src.x": 5})
        .unwrap();
    assert!(response["r"].violations().is_empty());
    assert_eq!(response["r"], 10);
}
