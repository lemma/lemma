//! An instance produced inside a row supplied by evaluation data carries that row:
//! its fields are read in the row's context and it publishes under the row.

use crate::lists::*;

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

#[test]
fn row_field_on_a_row_bound_instance_reads_in_its_row() {
    let engine = document::load_ok(ORDER);
    let response = engine
        .evaluate("order", "2026-10-05", "2026-10-05", two_lines())
        .expect("evaluate");
    assert_eq!(response["last_total"], 20);
    assert_eq!(response["totals"], 30);
}

#[test]
fn member_of_a_row_bound_instance_reads_in_its_row() {
    let engine = document::load_ok(ORDER);
    let response = engine
        .evaluate("order", "2026-10-05", "2026-10-05", two_lines())
        .expect("evaluate");
    assert_eq!(response["first_target"], 10);
}

#[test]
fn row_bound_instances_publish_under_their_row() {
    let engine = load_ok(ORDER);
    let response = evaluate(&engine, "order", two_lines());
    assert!(matches!(
        response["last_picks"].value(),
        Some(Value::List { len: 1 })
    ));
    assert_instance(
        &response,
        "last_picks.1.target",
        "item",
        "lines.2.holder.items.1",
        "20",
    );
    assert_eq!(value(&response, "lines.2.base"), "20");
}

#[test]
fn where_over_row_bound_instances_keeps_the_matching_rows() {
    let engine = load_ok(ORDER);
    let response = evaluate(&engine, "order", two_lines());
    assert!(matches!(
        response["high"].value(),
        Some(Value::List { len: 1 })
    ));
    assert_instance(
        &response,
        "high.1.target",
        "item",
        "lines.2.holder.items.1",
        "20",
    );
    assert_eq!(value(&response, "lines.2.base"), "20");
    assert!(matches!(
        response["low"].value(),
        Some(Value::List { len: 0 })
    ));
}

#[test]
fn explanation_names_the_row_of_a_row_bound_read() {
    let engine = document::load_ok(ORDER);
    let answer = engine
        .evaluate("order", "2026-10-05", "2026-10-05", two_lines())
        .expect("evaluate");
    assert_eq!(answer["last_total"].format(), Some("20"));
    assert_eq!(answer["totals"].format(), Some("30"));
    assert_eq!(answer["first_target"].format(), Some("10"));
    let text = answer["last_total"].explain().to_string();
    for line in [
        "last_picks: list (1)",
        "lines.2.picked: list (1)",
        "lines.2.holder.items: lines.2.holder.items.1",
        "lines.2.base: 20",
        "lines.2.amount: 2",
    ] {
        assert!(text.lines().any(|s| s.ends_with(line)), "{text}");
    }
}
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
#[test]
fn row_bound_instance_of_a_nested_row_reads_in_that_row() {
    let engine = load_ok(NESTED);
    let response = evaluate(
        &engine,
        "order",
        data([(
            "shipments",
            InputValue::Rows(vec![data([(
                "lines",
                InputValue::Rows(vec![data([("amount", InputValue::Integer(3))])]),
            )])]),
        )]),
    );
    assert_eq!(value(&response, "target"), "30");
    assert_instance(
        &response,
        "picked.target",
        "item",
        "shipments.1.lines.1.i1",
        "30",
    );
}
const DEFAULTED_FIELD_FROM_RULE: &str = r#"
spec pack
data pack_price: number
data units_per_pack: number
rule pack_unit_cost: pack_price / units_per_pack

spec part
data kind: text
data price: number
  -> default 0
data fixed_cost: number
  -> default 0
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
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["a_fixed_total"], 500);
    assert_eq!(response["b_kind_b"], 17);
}

#[test]
fn sum_reads_rule_bound_field_after_a_pass_that_skipped_it() {
    let engine = document::load_ok(DEFAULTED_FIELD_FROM_RULE);
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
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
  -> default 0
data fixed_cost: number
  -> default 0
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
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["a_fixed_total"], 500);
    assert_eq!(response["b_kind_b"], 7);
}

#[test]
fn guarded_filtered_sum_of_only_rule_bound_row_after_a_pass_that_skipped_it() {
    let engine = document::load_ok(FILTER_EXCLUDES_FIRST_ROW);
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["a_fixed_total"], 500);
    assert_eq!(response["c_guarded"], 7);
}

#[test]
fn filtered_sum_of_only_rule_bound_row_alone() {
    let engine = document::load_ok(FILTER_EXCLUDES_FIRST_ROW);
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["b_kind_b"], 7);
}

#[test]
fn only_rule_bound_row_is_order_independent_across_all_rules() {
    let engine = document::load_ok(FILTER_EXCLUDES_FIRST_ROW);
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["a_fixed_total"], 500);
    assert_eq!(response["b_kind_b"], 7);
    assert_eq!(response["c_guarded"], 7);
}

#[test]
fn rule_bound_field_is_order_independent_across_all_rules() {
    let engine = document::load_ok(DEFAULTED_FIELD_FROM_RULE);
    let response = engine
        .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["a_fixed_total"], 500);
    assert_eq!(response["b_kind_b"], 17);
    assert_eq!(response["c_all_parts"], 17);
}
fn assert_missing_caller_rule(code: &str) {
    let start = code.find("no_such_rule").unwrap();
    let end = start + "no_such_rule".len();
    assert_eq!(
        load_err(code),
        format!("source-1.lemma:{start}..{end}: Spec 'calc' has no property 'no_such_rule'.")
    );
}

/// A reached sum must report the caller's missing reference. `label_price` is named
/// by `-> add`, and `total` reaches `box.primary`.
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
#[test]
fn bare_sum_show_edge() {
    assert_missing_caller_rule(BARE_SUM_SHOW_EDGE);
}

#[test]
fn where_sum_show_edge() {
    assert_missing_caller_rule(WHERE_SUM_SHOW_EDGE);
}

#[test]
fn divided_sum_show_edge() {
    assert_missing_caller_rule(DIVIDED_SUM_SHOW_EDGE);
}

#[test]
fn divided_sum_with_caller_rule_loads() {
    let engine = document::load_ok(DIVIDED_SUM_WITH_CALLER_RULE);
    let response = engine
        .evaluate("calc", "2026-10-05", "2026-10-05", lemma_engine::data! {})
        .expect("evaluate");
    assert_eq!(response["total"], 2);
}
