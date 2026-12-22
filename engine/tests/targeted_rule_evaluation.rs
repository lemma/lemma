#![cfg(feature = "compiler")]

//! On-demand rule lookup, declared order and explanation dependencies.
use lemma_engine::{data, Answer, Engine};

fn pipeline() -> (lemma_engine::Plan, Answer) {
    let mut engine = Engine::new();
    engine
        .load((
            "order_pipeline.lemma",
            include_str!("../benches/specs/order_pipeline.lemma"),
        ))
        .unwrap();
    let plan = engine.plan("bench_order_pipeline").unwrap();
    let answer = plan
        .evaluate(
            "2026",
            "2026",
            data! {
            "customer_tier":"gold",
            "payment_method":"credit",
            "shipping_zone":"national",
            "quantity":12,
            "unit_price":85,
            "package_weight":rust_decimal::Decimal::new(35,1),
            "delivery_distance":180,
            "loyalty_points":6500,
            "coupon_percent":10,
            "is_fragile":true,
            "is_express":true,
            "is_hazardous":false,
            "is_gift":false,
            "is_first_time":false
            },
        )
        .unwrap();
    (plan, answer)
}

#[test]
fn targeted_eval_one_rule_explain_false() {
    let (_, answer) = pipeline();
    let grand_total = answer.get("grand_total").unwrap();
    assert!(grand_total.violations().is_empty());
    assert!(grand_total.value().is_some());
    assert!(grand_total
        .explain()
        .iter()
        .all(|step| step.member.as_deref() != Some("is_high_value")));
}

#[test]
fn explain_true_subset_full_embed() {
    let (_, answer) = pipeline();
    let graph = answer["grand_total"].explain();
    assert_eq!(graph.root().unwrap().member.as_deref(), Some("grand_total"));
    let json = serde_json::to_value(graph).unwrap();
    assert!(json["steps"]
        .as_array()
        .unwrap()
        .iter()
        .any(|step| step["member"] == "pre_tax_total"));
}

#[test]
fn empty_rule_name_has_no_outcome() {
    let (_, answer) = pipeline();
    assert!(answer.get("").is_none());
}

#[test]
fn unknown_rule_has_no_outcome() {
    let (_, answer) = pipeline();
    assert!(answer.get("not_a_real_rule").is_none());
}

#[test]
fn all_local_rules_explain_false() {
    let (plan, answer) = pipeline();
    let names = plan
        .show("2026")
        .unwrap()
        .declaration
        .rules
        .iter()
        .map(|rule| rule.name.as_str())
        .collect::<Vec<_>>();
    let returned = answer
        .iter()
        .filter_map(|(name, _)| names.contains(&name).then_some(name))
        .collect::<Vec<_>>();
    assert_eq!(returned, names);
    assert!(answer.get("grand_total").is_some());
    assert!(answer.get("is_high_value").is_some());
}

const SHOW_ORDER_SOURCE: &str = r#"
spec tariff
data weight: number
rule surcharge: weight * 2
rule handling: surcharge + 3

spec invoice
uses parcel: tariff
data base: number
rule net: base + parcel.handling
rule vat: net * 21 percent
rule gross: net + vat
"#;

fn invoice() -> Answer {
    let mut engine = Engine::new();
    engine.load(SHOW_ORDER_SOURCE).unwrap();
    engine
        .evaluate(
            "invoice",
            "2026",
            "2026",
            data! {"base":100,"parcel.weight":4},
        )
        .unwrap()
}

#[test]
fn requested_rules_come_back_in_show_order() {
    let answer = invoice();
    let requested = ["gross", "net"];
    for name in requested {
        assert!(answer[name].value().is_some());
    }
    let returned = answer
        .iter()
        .filter_map(|(name, _)| requested.contains(&name).then_some(name))
        .collect::<Vec<_>>();
    assert_eq!(returned, ["net", "gross"]);
}

#[test]
fn a_rule_requested_twice_comes_back_once() {
    let answer = invoice();
    for name in ["vat", "net", "vat"] {
        assert!(answer[name].value().is_some());
    }
    let returned = answer
        .iter()
        .filter_map(|(name, _)| matches!(name, "vat" | "net").then_some(name))
        .collect::<Vec<_>>();
    assert_eq!(returned, ["net", "vat"]);
}

#[test]
fn every_local_rule_comes_back_in_show_order() {
    let answer = invoice();
    assert_eq!(
        answer.iter().map(|(name, _)| name).collect::<Vec<_>>(),
        ["parcel", "base", "net", "vat", "gross"]
    );
}

#[test]
fn ratio_canonical_matches_rule_result_value() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec ratio_canonical
rule rate: 23 percent
"#,
        )
        .unwrap();
    let answer = engine
        .evaluate("ratio_canonical", "2026", "2026", data! {})
        .unwrap();
    let rate = &answer["rate"];
    assert_eq!(
        rate.explain().root().unwrap().member.as_deref(),
        Some("rate")
    );
    assert_eq!(rate.format(), Some("23%"));
}
