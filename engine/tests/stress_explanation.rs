#![cfg(feature = "compiler")]

//! Exact ASCII explanation trees for stress_explain (from 09_stress_test).

#[path = "support/explain.rs"]
mod fixture;

use lemma_engine::{Data, Outcome};

const SPEC: &str = include_str!("fixtures/explain/stress_explain.lemma");

fn explain(spec: &str, rule: &str, data: Data) -> Outcome {
    fixture::evaluate(SPEC, spec, rule, data, "2026")
}

fn order_data(prefix: &str, tier: &str, payment: &str, fragile: bool, express: bool) -> Data {
    let mut data = Data::new();
    for (name, value) in [
        ("base_price", 100),
        ("quantity", 10),
        ("delivery_distance", 50),
        ("loyalty_points", 0),
        ("package_weight", 5),
    ] {
        data.insert(format!("{prefix}{name}"), value);
    }
    data.insert(format!("{prefix}customer_tier"), tier);
    data.insert(format!("{prefix}payment_method"), payment);
    data.insert(format!("{prefix}is_fragile"), fragile);
    data.insert(format!("{prefix}is_express"), express);
    data
}

#[test]
fn payment_cash_fragile_ascii() {
    let explanation = explain(
        "stress_test",
        "payment_allowed",
        order_data("", "vip", "cash", true, false),
    );
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/stress_payment_cash_fragile.ascii.txt")
    );
}

#[test]
fn payment_express_noncredit_ascii() {
    let explanation = explain(
        "stress_test",
        "payment_allowed",
        order_data("", "vip", "debit", false, true),
    );
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/stress_payment_express_noncredit.ascii.txt")
    );
}

#[test]
fn payment_ok_ascii() {
    let explanation = explain(
        "stress_test",
        "payment_allowed",
        order_data("", "vip", "credit", false, true),
    );
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/stress_payment_ok.ascii.txt")
    );
}

#[test]
fn grand_total_vip_express_ascii() {
    let explanation = explain(
        "stress_test",
        "grand_total",
        order_data("", "vip", "credit", false, true),
    );
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/stress_grand_total_vip_express.ascii.txt")
    );
}

#[test]
fn rush_and_cap_ok_ascii() {
    let explanation = explain(
        "stress_test_extended",
        "rush_and_cap_ok",
        order_data("order.", "vip", "credit", false, true),
    );
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/stress_rush_and_cap_ok.ascii.txt")
    );
}

#[test]
fn rush_and_cap_ok_import_rule_is_rule_ref() {
    let explanation = explain(
        "stress_test_extended",
        "rush_and_cap_ok",
        order_data("order.", "vip", "credit", false, true),
    );
    let graph = explanation.explain();
    let winning = graph
        .iter()
        .find(|step| {
            step.expression() == "order.is_rush and discount_within_cap"
                && step.format() == Some("true")
        })
        .expect("held import and cause");
    let names: Vec<_> = winning
        .reads
        .iter()
        .map(|&id| {
            let reference = &graph[id];
            let target = match (reference.op.as_str(), reference.reads.as_slice()) {
                ("name", &[target]) | ("project", &[_, target]) => &graph[target],
                _ => panic!("expected a rule reference for {}", reference.expression()),
            };
            assert_eq!(target.path(), reference.expression());
            assert!(target.body().is_some());
            target.path()
        })
        .collect();
    assert_eq!(names, ["order.is_rush", "discount_within_cap"]);
}

// Imported formulas qualify their references with the consumer's alias.
#[test]
fn rush_and_cap_ok_import_rule_body_is_underlying_expression() {
    let explanation = explain(
        "stress_test_extended",
        "rush_and_cap_ok",
        order_data("order.", "vip", "credit", false, true),
    );
    let is_rush = explanation
        .explain()
        .iter()
        .find(|r| r.path() == "order.is_rush")
        .expect("order.is_rush in rules table");
    assert_eq!(
        is_rush.body().expect("imported formula"),
        "order.is_express and order.estimated_delivery_days <= 2",
        "ImportRule body must be the source rule expression, not the ref name"
    );
    let savings = explanation
        .explain()
        .iter()
        .find(|r| r.path() == "order.savings_percent")
        .expect("order.savings_percent in rules table");
    assert_eq!(
        savings.body().expect("imported formula"),
        "(order.savings_total / order.subtotal) as percent",
        "ImportRule body must be the source rule expression, not the ref name"
    );
}

#[test]
fn final_status_import_rule_bodies_are_underlying_expressions() {
    let explanation = explain(
        "stress_test_extended",
        "final_status",
        order_data("order.", "vip", "credit", false, true),
    );
    for (key, expected_body) in [
        (
            "order.savings_percent",
            "(order.savings_total / order.subtotal) as percent",
        ),
        (
            "order.grand_total",
            "order.final_before_fees + order.processing_fee",
        ),
        ("order.subtotal", "order.base_price * order.quantity"),
    ] {
        let rule = explanation
            .explain()
            .iter()
            .find(|r| r.path() == key)
            .unwrap_or_else(|| panic!("{key} in rules table"));
        assert_eq!(
            rule.body().expect("imported formula"),
            expected_body,
            "{key}: ImportRule body must be source expression, not ref name"
        );
    }
}
