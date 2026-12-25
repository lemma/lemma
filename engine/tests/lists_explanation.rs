#![cfg(feature = "compiler")]

//! Exact ASCII explanation trees for lists_explain (from coffee_order_lists).

#[path = "support/explain.rs"]
mod fixture;

use lemma_engine::{data, Outcome};

const SPEC: &str = include_str!("fixtures/explain/lists_explain.lemma");
const CENSUS: &str = include_str!("fixtures/explain/lists_census.lemma");
const EMPTY_AVG: &str = include_str!("fixtures/explain/lists_empty_avg.lemma");
const WITH_AVG: &str = include_str!("fixtures/explain/lists_with_avg.lemma");
const CATALOG_KEY: &str = include_str!("fixtures/explain/lists_catalog_key.lemma");

fn explain_spec(source: &str, spec: &str, rule: &str) -> Outcome {
    fixture::evaluate(source, spec, rule, data! {}, "2026")
}

fn explain(rule: &str) -> Outcome {
    explain_spec(SPEC, "coffee_order", rule)
}

#[test]
fn selected_price_ascii() {
    assert_eq!(
        explain("selected_price").explain().to_string(),
        include_str!("fixtures/explain/lists_selected_price.ascii.txt")
    );
}

#[test]
fn total_ascii() {
    assert_eq!(
        explain("total").explain().to_string(),
        include_str!("fixtures/explain/lists_total.ascii.txt")
    );
}

#[test]
fn any_large_ascii() {
    assert_eq!(
        explain("any_large").explain().to_string(),
        include_str!("fixtures/explain/lists_any_large.ascii.txt")
    );
}

#[test]
fn large_where_ascii() {
    assert_eq!(
        explain("large").explain().to_string(),
        include_str!("fixtures/explain/lists_large_where.ascii.txt")
    );
}

#[test]
fn census_where_rules_ascii() {
    assert_eq!(
        explain_spec(CENSUS, "household", "selected")
            .explain()
            .to_string(),
        include_str!("fixtures/explain/lists_census.ascii.txt")
    );
}

#[test]
fn empty_avg_ascii() {
    assert_eq!(
        explain_spec(EMPTY_AVG, "scores", "average")
            .explain()
            .to_string(),
        include_str!("fixtures/explain/lists_empty_avg.ascii.txt")
    );
}

#[test]
fn with_then_avg_ascii() {
    assert_eq!(
        explain_spec(WITH_AVG, "scores", "average")
            .explain()
            .to_string(),
        include_str!("fixtures/explain/lists_with_avg.ascii.txt")
    );
}

#[test]
fn total_json_is_list_command_sum() {
    let explanation = explain("total");
    let json = serde_json::to_value(explanation.explain()).expect("serialize");
    let child = json["steps"].as_array().unwrap().last().unwrap();
    assert_eq!(child["expression"], "menu -> sum price");
    assert_eq!(child["op"], "sum");
    assert_eq!(
        child["pipeline"],
        serde_json::json!({
            "input":"menu", "commands":[{"op":"sum","stage":"sum price"}]
        })
    );
}

#[test]
fn catalog_key_json_is_list_command_key() {
    let explanation = explain_spec(CATALOG_KEY, "catalog", "items");
    let json = serde_json::to_value(explanation.explain()).expect("serialize");
    let root = json["steps"].as_array().unwrap().last().unwrap();
    let pipeline = &root["pipeline"];
    assert_eq!(pipeline["input"], "row list");
    let [key, with] = pipeline["commands"].as_array().unwrap().as_slice() else {
        panic!("expected key and with")
    };
    assert_eq!(key["op"], "key");
    assert_eq!(key["stage"], "key name");
    assert_eq!(with["op"], "with");
    assert_eq!(with["stage"], r#"with name: "Ada", score: 10"#);
    assert_eq!(
        root["expression"],
        r#"row list -> key name -> with name: "Ada", score: 10"#
    );
}

const RULE_CATALOG: &str = include_str!("fixtures/explain/lists_rule_catalog.lemma");
const RULE_CATALOG_SINGLE: &str = include_str!("fixtures/explain/lists_rule_catalog_single.lemma");
const RULE_VALUE_LIST: &str = include_str!("fixtures/explain/lists_rule_value_list.lemma");

#[test]
fn rule_catalog_find_ascii() {
    assert_eq!(
        explain_spec(RULE_CATALOG, "catalog", "chosen_score")
            .explain()
            .to_string(),
        include_str!("fixtures/explain/lists_rule_catalog.ascii.txt")
    );
}

#[test]
fn rule_catalog_with_one_row_ascii() {
    assert_eq!(
        explain_spec(RULE_CATALOG_SINGLE, "catalog", "chosen_score")
            .explain()
            .to_string(),
        include_str!("fixtures/explain/lists_rule_catalog_single.ascii.txt")
    );
}

#[test]
fn rule_value_list_keeps_its_values_ascii() {
    assert_eq!(
        explain_spec(RULE_VALUE_LIST, "fares_spec", "total")
            .explain()
            .to_string(),
        include_str!("fixtures/explain/lists_rule_value_list.ascii.txt")
    );
}

#[test]
fn rule_catalog_json_keeps_the_full_definition() {
    let explanation = explain_spec(RULE_CATALOG, "catalog", "chosen_score");
    let json = serde_json::to_value(explanation.explain()).expect("serialize");
    let steps = json["steps"].as_array().expect("steps");
    let items = steps
        .iter()
        .find(|step| step["member"] == "items" && !step["body"].is_null())
        .expect("the items rule");
    assert_eq!(items["value"]["type"], "list");
    assert_eq!(items["value"]["value"]["len"], 4);
    let body = items["body"].as_str().expect("body");
    assert!(
        body.contains(r#"with name: "Ada", score: 10, note: "first""#),
        "{body}"
    );
    assert!(
        body.contains(r#"with name: "Di", score: 40, note: "fourth""#),
        "{body}"
    );
}
