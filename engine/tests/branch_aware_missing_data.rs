#![cfg(feature = "compiler")]

use lemma_engine::{data, Answer, Engine, Requirement};
fn evaluate(code: &str, spec: &str, inputs: lemma_engine::Data) -> Answer {
    let mut engine = Engine::new();
    engine.load(code).unwrap();
    engine
        .evaluate(spec, "2026-06-01T12:00:00Z", "2026-06-01T12:00:00Z", inputs)
        .unwrap()
}
fn assert_missing(answer: &Answer, rule: &str, path: &str) {
    let outcome = &answer[rule];
    assert!(outcome.value().is_none());
    assert!(
        outcome.needed().contains(path),
        "{rule} {path}: {outcome:?}"
    );
    let sources = outcome.violations();
    assert!(!sources.is_empty());
    assert!(sources
        .iter()
        .all(|v| v.requirement == Requirement::Present));
}

const COFFEE: &str = include_str!("fixtures/coffee_order.lemma");
#[test]
fn missing_data_empty_when_all_datas_provided() {
    let answer = evaluate(
        COFFEE,
        "coffee_order",
        data! {"sku":"latte","size":"medium","number_of_cups":1,"has_loyalty_card":false,"age":30},
    );
    let mut engine = Engine::new();
    engine.load(COFFEE).unwrap();
    for rule in &engine
        .plan("coffee_order")
        .unwrap()
        .show("2026")
        .unwrap()
        .declaration
        .rules
    {
        let outcome = &answer[rule.name.as_str()];
        assert!(outcome.needed().is_empty(), "{outcome:?}");
    }
}

#[test]
fn missing_data_includes_product_when_no_inputs() {
    let answer = evaluate(COFFEE, "coffee_order", data! {});
    assert_missing(&answer, "base_price", "sku");
    let sources = answer["base_price"].violations();
    assert_eq!(sources.len(), 1);
    assert_eq!(sources[0].path, "sku");
}

// --- F2 (minimal): dependent rule must propagate Missing data, not default veto arm ---

#[test]
fn rule_ref_dependent_propagates_missing_data_not_default_veto_message() {
    let code = r#"
spec pricing
data sku: text
  -> option "latte"
rule base_price: veto "Unknown product"
  unless sku is "latte" then 3
rule total: base_price * 2
"#;
    let answer = evaluate(code, "pricing", data! {});
    for rule in ["base_price", "total"] {
        assert_missing(&answer, rule, "sku");
    }
}

#[test]
fn coffee_order_dependent_rules_propagate_missing_product_not_default_veto() {
    let answer = evaluate(COFFEE, "coffee_order", data! {});
    for rule in [
        "base_price",
        "price_per_cup",
        "subtotal",
        "discount_amount",
        "total",
    ] {
        assert_missing(&answer, rule, "sku");
    }
}

// --- F1 (minimal): arithmetic on rule ref must not use default unless literal when dependency vetoes ---

#[test]
fn rule_ref_in_product_vetoes_when_periods_rule_missing_data_not_default_twelve() {
    let code = r#"
spec payroll
data gross: number
data pay_period: text
  -> option "month"
  -> option "week"
rule periods_per_year: 12
  unless pay_period is "week" then 52
rule gross_annual: gross * periods_per_year
"#;
    let answer = evaluate(code, "payroll", data! {"gross":5000});
    for rule in ["periods_per_year", "gross_annual"] {
        assert_missing(&answer, rule, "pay_period");
    }
}

#[test]
fn net_salary_per_period_outputs_veto_when_pay_period_missing() {
    let answer = evaluate(
        include_str!("fixtures/nl/tax/net_salary.lemma"),
        "net_salary",
        data! {"gross_salary":lemma_engine::InputValue::Amount(5000.into(),"eur".into())},
    );
    for rule in ["periods_per_year", "net_salary", "payroll_tax_per_period"] {
        assert_missing(&answer, rule, "pay_period");
    }
}

// --- missing_data of a rule depends only on that rule, not on the other requested rules ---

const SHIPPING: &str = r#"
spec shipping
data weight: number
data distance: number
data express: boolean
rule fee:
  0
  unless weight > 5 or distance > 5 then 10
  unless express then 20
rule heavy: weight > 5
"#;

fn shipping() -> lemma_engine::Answer {
    let mut engine = lemma_engine::Engine::new();
    engine.load(SHIPPING).expect("shipping spec");
    engine
        .evaluate(
            "shipping",
            "2026",
            "2026",
            lemma_engine::data! {"weight": 10},
        )
        .expect("evaluate")
}

#[test]
fn missing_data_does_not_depend_on_other_requested_rules() {
    for (rules, explain) in [
        (&["fee"][..], false),
        (&["fee"][..], true),
        (&["fee", "heavy"][..], false),
        (&["heavy", "fee"][..], false),
    ] {
        let answer = shipping();
        for &rule in rules {
            let outcome = &answer[rule];
            if explain {
                assert!(outcome.explain().root().is_some());
            }
            if rule == "heavy" {
                assert_eq!(outcome.format(), Some("true"));
            } else {
                let missing = ["weight", "distance", "express"]
                    .into_iter()
                    .filter(|input| outcome.needed().contains(input))
                    .collect::<Vec<_>>();
                assert_eq!(missing, ["express"], "{rules:?}, explain={explain}");
            }
        }
        assert!(answer["fee"].needed().contains("express"));
    }
}

#[test]
fn explanation_does_not_depend_on_other_requested_rules() {
    let explain = |rules: &[&str]| {
        let answer = shipping();
        for &rule in rules {
            assert!(answer[rule].explain().root().is_some());
        }
        serde_json::to_string(answer["fee"].explain()).expect("explanation serializes")
    };
    let alone = explain(&["fee"]);
    assert_eq!(explain(&["fee", "heavy"]), alone);
    assert_eq!(explain(&["heavy", "fee"]), alone);
}

#[test]
fn missing_data_through_uses_does_not_depend_on_other_requested_rules() {
    let code = r#"
spec parcel
data weight: number
data distance: number
data express: boolean
rule fee:
  0
  unless weight > 5 or distance > 5 then 10
  unless express then 20
rule heavy: weight > 5

spec order
uses parcel: parcel
  -> with weight: 10
rule fee: parcel.fee
rule heavy: parcel.heavy
"#;
    for rules in [&["fee"][..], &["fee", "heavy"], &["heavy", "fee"]] {
        let answer = evaluate(code, "order", data! {});
        for &rule in rules {
            assert!(!answer[rule].explain().is_empty());
        }
        assert_missing(&answer, "fee", "parcel.express");
        assert!(!answer["fee"].needed().contains("parcel.distance"));
        let sources = answer["fee"].violations();
        assert_eq!(sources.len(), 1);
        assert_eq!(sources[0].path, "parcel.express");
    }
}
