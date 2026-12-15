#![cfg(feature = "compiler")]

//! Exact ASCII explanation trees for shipping_explain (from 07_shipping_policy).

#[path = "support/explain.rs"]
mod fixture;

use lemma_engine::{data, Data, Outcome};

const SPEC: &str = include_str!("fixtures/explain/shipping_explain.lemma");

fn explain(rule: &str, data: Data) -> Outcome {
    fixture::evaluate(SPEC, "shipping_policy", rule, data, "2026")
}

fn base(country: &str, tier: &str, weight: i64, total: i64, hazardous: bool) -> Data {
    data! {
        "destination_country": country,
        "customer_tier": tier,
        "item_weight": weight,
        "order_total": total,
        "is_expedited": false,
        "is_hazardous": hazardous,
        "is_po_box": false,
    }
}

#[test]
fn final_shipping_nl_gold_ascii() {
    let explanation = explain("final_shipping", base("NL", "gold", 2, 50, false));
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/shipping_final_nl_gold.ascii.txt")
    );
}

#[test]
fn final_shipping_free_eligible_ascii() {
    let explanation = explain("final_shipping", base("NL", "gold", 2, 150, false));
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/shipping_free_eligible.ascii.txt")
    );
}

#[test]
fn hazardous_intl_veto_ascii() {
    let explanation = explain("hazardous_fee", base("DE", "standard", 2, 50, true));
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/shipping_hazardous_intl_veto.ascii.txt")
    );
}

#[test]
fn hazardous_is_not_nl_ascii() {
    let explanation = explain("hazardous_fee", base("BE", "standard", 2, 50, true));
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/shipping_is_not_nl.ascii.txt")
    );
}
