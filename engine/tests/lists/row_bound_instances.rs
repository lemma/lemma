//! An instance produced inside a row supplied by evaluation data carries that row:
//! its fields are read in the row's context and it publishes under the row.

unavailable! { fixtures;
use crate::lists::{
    data, evaluate, evaluate_at, evaluate_explain, list, lit, load_err, load_ok, map, now, value,
};
use lemma::format_explanation;

}
use crate::document;
const ORDER: &str = r#"
spec item
data target: number

spec box
uses item
data items: item list

spec line
data amount: number
uses i1: item
  -> with target: base
uses holder: box
  -> with items: i1
rule base: amount * 10
rule picked: holder.items
rule pick: i1

spec order
uses line
data lines: line list
rule last_picks: (lines -> last).picked
rule last_total: last_picks -> sum last_picks.target
rule first_pick: (lines -> first).pick
rule first_target: first_pick.target
rule totals: lines -> sum (lines.picked -> sum lines.picked.target)
rule high: last_picks -> where target > 15
rule low: last_picks -> where target < 15
"#;

fn two_lines() -> lemma_engine::Data {
    lemma_engine::data! {"lines":[{"amount":1},{"amount":2}]}
}
unavailable! { fixtures;
fn row_instances(response: &lemma::Response, rule: &str) -> Vec<(Option<String>, usize)> {
    response
        .results
        .get(rule)
        .unwrap_or_else(|| panic!("rule {rule}"))
        .result
        .as_ref()
        .unwrap_or_else(|| panic!("result of {rule}"))
        .list
        .as_ref()
        .expect("list arm")
        .iter()
        .map(|item| {
            let row = item.row.as_ref().expect("row arm");
            (row.instance.clone(), row.index)
        })
        .collect()
}
}
#[test]
fn row_field_on_a_row_bound_instance_reads_in_its_row() {
    let engine = document::load_ok(ORDER);
    let response = engine
        .evaluate("order", "2026-10-05", two_lines())
        .expect("evaluate");
    assert_eq!(response["last_total"], 20);
    assert_eq!(response["totals"], 30);
}

#[test]
fn member_of_a_row_bound_instance_reads_in_its_row() {
    let engine = document::load_ok(ORDER);
    let response = engine
        .evaluate("order", "2026-10-05", two_lines())
        .expect("evaluate");
    assert_eq!(response["first_target"], 10);
}

unavailable! { "Formatted rule result strings";
#[test]
fn row_bound_instances_publish_under_their_row() {
    let engine = load_ok(ORDER);
    let response = evaluate(&engine, "order", two_lines());
    let picks = row_instances(&response, "last_picks");
    assert_eq!(picks.len(), 1);
    let (instance, index) = &picks[0];
    assert_eq!(instance, &Some("lines.2.holder.items.1".to_string()));
    let row = &response.rows[*index];
    assert_eq!(row.spec, "line");
    let base = row
        .rules
        .get("base")
        .and_then(|entry| entry.result.as_ref())
        .and_then(|value| value.result.clone())
        .expect("base of the row");
    assert_eq!(base, "20");
}
}

unavailable! { "Formatted rule result strings";
#[test]
fn where_over_row_bound_instances_keeps_the_matching_rows() {
    let engine = load_ok(ORDER);
    let response = evaluate(&engine, "order", two_lines());
    let high = row_instances(&response, "high");
    assert_eq!(high.len(), 1);
    let (instance, index) = &high[0];
    assert_eq!(instance, &Some("lines.2.holder.items.1".to_string()));
    assert_eq!(response.rows[*index].spec, "line");
    assert!(row_instances(&response, "low").is_empty());
}
}

#[test]
fn explanation_names_the_row_of_a_row_bound_read() {
    let engine = document::load_ok(ORDER);
    let answer = engine
        .evaluate("order", "2026-10-05", two_lines())
        .expect("evaluate");
    assert_eq!(answer["last_total"].format(), Some("20"));
    assert_eq!(answer["totals"].format(), Some("30"));
    assert_eq!(answer["first_target"].format(), Some("10"));
    let text = answer["last_total"].explain().to_string();
    for line in [
        "last_picks: lines.2.holder.items.1",
        "2. picked: holder.items.1",
        "2. base: 20",
        "amount: 2",
    ] {
        assert!(text.lines().any(|s| s.ends_with(line)), "{text}");
    }
}
unavailable! { fixtures;
const NESTED: &str = r#"
spec item
data target: number

spec line
data amount: number
uses i1: item
  -> with target: base
rule base: amount * 10
rule pick: i1

spec shipment
uses line
data lines: line list
rule first_pick: (lines -> first).pick

spec order
uses shipment
data shipments: shipment list
rule picked: (shipments -> first).first_pick
rule target: picked.target
"#;
}
unavailable! { "Literal and nested input bindings";
#[test]
fn row_bound_instance_of_a_nested_row_reads_in_that_row() {
    let engine = load_ok(NESTED);
    let response = evaluate(
        &engine,
        "order",
        data(&[(
            "shipments",
            list(vec![map(&[(
                "lines",
                list(vec![map(&[("amount", lit("3"))])]),
            )])]),
        )]),
    );
    assert_eq!(value(&response, "target"), "30");
    let picked = response
        .results
        .get("picked")
        .expect("picked")
        .result
        .as_ref()
        .expect("picked result")
        .row
        .as_ref()
        .expect("row arm");
    assert_eq!(picked.instance, Some("lines.1.i1".to_string()));
    assert_eq!(response.rows[picked.index].spec, "line");
}
}
const DEFAULTED_FIELD_FROM_RULE: &str = r#"
spec pack
data pack_price: number
data units_per_pack: number
rule pack_unit_cost: pack_price / units_per_pack

spec part
data kind: text
data price: number
  -> with 0
data fixed_cost: number
  -> with 0
rule contribution: price
rule fixed: fixed_cost

spec assembly
uses part
data parts: part list
rule fixed_total: parts -> sum fixed
rule kind_b: parts -> where kind is "B" -> sum contribution
rule all_parts: parts -> sum contribution

spec test
uses pack_source: pack
  -> with pack_price: 21
  -> with units_per_pack: 3
uses item_a: part
  -> with kind: "B"
  -> with price: 10
  -> with fixed_cost: 500
uses item_b: part
  -> with kind: "B"
  -> with price: pack_source.pack_unit_cost
uses a: assembly
  -> with parts: item_a, item_b
rule a_fixed_total: a.fixed_total
rule b_kind_b: a.kind_b
rule c_all_parts: a.all_parts
"#;

#[test]
fn filtered_sum_reads_rule_bound_field_after_a_pass_that_skipped_it() {
    let engine = document::load_ok(DEFAULTED_FIELD_FROM_RULE);
    let response = engine
        .evaluate("test", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["a_fixed_total"], 500);
    assert_eq!(response["b_kind_b"], 17);
}

#[test]
fn sum_reads_rule_bound_field_after_a_pass_that_skipped_it() {
    let engine = document::load_ok(DEFAULTED_FIELD_FROM_RULE);
    let response = engine
        .evaluate("test", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["a_fixed_total"], 500);
    assert_eq!(response["c_all_parts"], 17);
}
const FILTER_EXCLUDES_FIRST_ROW: &str = r#"
spec pack
data pack_price: number
data units_per_pack: number
rule pack_unit_cost: pack_price / units_per_pack

spec part
data kind: text
data price: number
  -> with 0
data fixed_cost: number
  -> with 0
rule contribution: price
rule fixed: fixed_cost

spec assembly
uses part
data parts: part list
data divisor: number
rule fixed_total: parts -> sum fixed
rule kind_b: parts -> where kind is "B" -> sum contribution
rule guarded:
  (parts -> where kind is "B" -> sum contribution) / divisor
  unless parts -> where kind is "B" -> count is 0
    then 0

spec test
uses pack_source: pack
  -> with pack_price: 21
  -> with units_per_pack: 3
uses item_a: part
  -> with kind: "A"
  -> with price: 10
  -> with fixed_cost: 500
uses item_b: part
  -> with kind: "B"
  -> with price: pack_source.pack_unit_cost
uses a: assembly
  -> with parts: item_a, item_b
  -> with divisor: 1
rule a_fixed_total: a.fixed_total
rule b_kind_b: a.kind_b
rule c_guarded: a.guarded
"#;
#[test]
fn filtered_sum_of_only_rule_bound_row_after_a_pass_that_skipped_it() {
    let engine = document::load_ok(FILTER_EXCLUDES_FIRST_ROW);
    let response = engine
        .evaluate("test", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["a_fixed_total"], 500);
    assert_eq!(response["b_kind_b"], 7);
}

#[test]
fn guarded_filtered_sum_of_only_rule_bound_row_after_a_pass_that_skipped_it() {
    let engine = document::load_ok(FILTER_EXCLUDES_FIRST_ROW);
    let response = engine
        .evaluate("test", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["a_fixed_total"], 500);
    assert_eq!(response["c_guarded"], 7);
}

#[test]
fn filtered_sum_of_only_rule_bound_row_alone() {
    let engine = document::load_ok(FILTER_EXCLUDES_FIRST_ROW);
    let response = engine
        .evaluate("test", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["b_kind_b"], 7);
}

#[test]
fn only_rule_bound_row_is_order_independent_across_all_rules() {
    let engine = document::load_ok(FILTER_EXCLUDES_FIRST_ROW);
    let response = engine
        .evaluate("test", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["a_fixed_total"], 500);
    assert_eq!(response["b_kind_b"], 7);
    assert_eq!(response["c_guarded"], 7);
}

#[test]
fn rule_bound_field_is_order_independent_across_all_rules() {
    let engine = document::load_ok(DEFAULTED_FIELD_FROM_RULE);
    let response = engine
        .evaluate("test", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["a_fixed_total"], 500);
    assert_eq!(response["b_kind_b"], 17);
    assert_eq!(response["c_all_parts"], 17);
}
unavailable! { fixtures;
const MISSING_CALLER_RULE: &str = "Reference 'no_such_rule' not found";

fn assert_missing_caller_rule(code: &str) {
    let message = load_err(code);
    assert!(
        message.contains(MISSING_CALLER_RULE),
        "expected missing reference, got: {message}"
    );
}

/// A reached sum must report the caller's missing reference. `label_price` is named
/// by `-> with`, and `total` reaches `box.primary`.
const BARE_SUM_SHOW_EDGE: &str = r#"
spec part
data price: number
rule contribution: price

spec assembly
uses part
data parts: part list
rule primary: parts -> sum contribution

spec calc
uses label: part
  -> with price: label_price
uses box: assembly
  -> with parts: label
rule label_price: no_such_rule
rule total: box.primary
"#;

const WHERE_SUM_SHOW_EDGE: &str = r#"
spec part
data kind: text
data price: number
rule contribution: price

spec assembly
uses part
data parts: part list
rule primary: parts -> where kind is "Primair" -> sum contribution

spec calc
uses foil: part
  -> with kind: "Primair"
  -> with price: 1
uses label: part
  -> with kind: "Secundair"
  -> with price: label_price
uses box: assembly
  -> with parts: foil, label
rule label_price: no_such_rule
rule total: box.primary
"#;

const DIVIDED_SUM_SHOW_EDGE: &str = r#"
spec part
data price: number
rule contribution: price

spec assembly
uses part
data parts: part list
data divisor: number
rule primary: (parts -> sum contribution) / divisor

spec calc
uses label: part
  -> with price: label_price
uses box: assembly
  -> with parts: label
  -> with divisor: 1
rule label_price: no_such_rule
rule total: box.primary
"#;

/// The same binding, once `label_price` converts, is a Show node. Dividing the sum
/// does not change that: this form loads.
}
const DIVIDED_SUM_WITH_CALLER_RULE: &str = r#"
spec part
data price: number
rule contribution: price

spec assembly
uses part
data parts: part list
data divisor: number
rule primary: (parts -> sum contribution) / divisor

spec calc
uses label: part
  -> with price: label_price
uses box: assembly
  -> with parts: label
  -> with divisor: 1
rule label_price: 2
rule total: box.primary
"#;
unavailable! { "Resolved spec, dependency and constraint inspection";
#[test]
fn bare_sum_show_edge() {
    assert_missing_caller_rule(BARE_SUM_SHOW_EDGE);
}
}

unavailable! { "Resolved spec, dependency and constraint inspection";
#[test]
fn where_sum_show_edge() {
    assert_missing_caller_rule(WHERE_SUM_SHOW_EDGE);
}
}

unavailable! { "Resolved spec, dependency and constraint inspection";
#[test]
fn divided_sum_show_edge() {
    assert_missing_caller_rule(DIVIDED_SUM_SHOW_EDGE);
}
}

#[test]
fn divided_sum_with_caller_rule_loads() {
    let engine = document::load_ok(DIVIDED_SUM_WITH_CALLER_RULE);
    let response = engine
        .evaluate("calc", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["total"], 2);
}
