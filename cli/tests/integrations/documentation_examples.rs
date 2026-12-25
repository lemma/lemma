//! Tests for example files under cli/documentation/mcp/examples/
//!
//! Ensures all example files in documentation/examples/ are valid and can be evaluated

use indexmap::IndexMap;
use lemma_engine::{Engine, Outcome, Value};
use rust_decimal::Decimal;
use std::str::FromStr;
fn decimal_lit(s: &str) -> Decimal {
    Decimal::from_str(s).expect("exact decimal")
}

fn get_rule_value(
    engine: &Engine,
    spec: &str,
    rule: &str,
    data: IndexMap<String, String>,
) -> Outcome {
    let target = lemma_cli::evaluation::Target::new(engine, spec, "2026-06-01T12:00:00Z").unwrap();
    let now = ["now=2026-06-01T12:00:00Z".to_string()];
    let input = lemma_cli::evaluation::bind(&target, serde_json::json!(data), &now).unwrap();
    let answer = target
        .plan
        .evaluate(target.effective_at, &input.evaluation_at, input.data)
        .unwrap();
    let outcome = answer.get(rule).expect("declared rule");
    let tree = outcome.explain();
    assert!(outcome.violations().is_empty(), "{tree}");
    outcome
}

fn assert_measure(outcome: &Outcome, magnitude: &str, unit: &str) {
    let Value::Amount(value, dimension) = outcome.value().unwrap() else {
        panic!("expected amount")
    };
    assert!(Value::Number(value) == decimal_lit(magnitude));
    assert_eq!(dimension.len(), 1);
    assert_eq!(dimension[0].1, 1);
    assert!(outcome.amount_in(unit).is_some());
    assert_eq!(
        outcome.format().unwrap().split_whitespace().last(),
        Some(unit)
    );
}

fn load_specs_folder_examples() -> Engine {
    lemma_cli::workspace::compile_workspace(
        &std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("documentation/mcp/examples"),
    )
    .unwrap()
}

#[test]
fn test_01_coffee_order() {
    let engine = load_specs_folder_examples();

    let mut data = IndexMap::new();
    data.insert("drink".to_string(), "latte".into());
    data.insert("size".to_string(), "large".into());
    data.insert("number_of_cups".to_string(), "2".into());
    data.insert("has_loyalty_card".to_string(), "true".into());
    data.insert("age".to_string(), "70".into());

    let total = get_rule_value(&engine, "coffee_order", "total", data);

    // latte base_price (3.50 eur) * large size_multiplier (120%) = 4.20 eur per cup
    // 4.20 eur * 2 cups = 8.40 eur subtotal
    // loyalty_discount 10% + age_discount 10% = combined_discount 20%
    // discount_amount = 8.40 * 20% = 1.68 eur
    // total = 8.40 - 1.68 = 6.72 eur
    assert_measure(&total, "6.72", "eur");
}

#[test]
fn test_02_library_fees() {
    let engine = load_specs_folder_examples();

    let mut data = IndexMap::new();
    data.insert("due_date".to_string(), "2024-01-01".into());
    data.insert("return_date".to_string(), "2024-01-06".into());
    data.insert("book_type".to_string(), "regular".into());
    data.insert("is_first_offense".to_string(), "false".into());

    let final_fee = get_rule_value(&engine, "library_fees", "final_fee", data.clone());
    assert_measure(&final_fee, "1.25", "eur");

    let can_checkout = get_rule_value(&engine, "library_fees", "can_checkout", data);
    assert!(matches!(can_checkout.value(), Some(Value::Boolean(true))));
}

#[test]
fn test_03_recipe_scaling() {
    let engine = load_specs_folder_examples();

    let mut data = IndexMap::new();
    data.insert("original_servings".to_string(), "4".into());
    data.insert("desired_servings".to_string(), "8".into());
    data.insert("recipe_name".to_string(), "chocolate_cake".into());

    let scaling_factor = get_rule_value(&engine, "recipe_scaling", "scaling_factor", data.clone());
    assert!(scaling_factor.value().unwrap() == decimal_lit("2"));

    let baking_time = get_rule_value(&engine, "recipe_scaling", "baking_time", data.clone());
    assert_measure(&baking_time, "2400", "minute");

    let oven_temp = get_rule_value(&engine, "recipe_scaling", "oven_temperature", data);
    assert_measure(&oven_temp, "175", "celsius");
}

#[test]
fn test_04_membership_benefits() {
    let engine = load_specs_folder_examples();

    // Test premium_membership spec (has rules, no data needed)
    let discount_rate = get_rule_value(
        &engine,
        "premium_membership",
        "discount_rate",
        IndexMap::new(),
    );
    let Some(Value::Ratio(rate)) = discount_rate.value() else {
        panic!("expected ratio")
    };
    assert!(Value::Number(rate) == decimal_lit("0.10"));

    // Test membership_benefits spec (references premium_membership)
    let mut benefits_data = IndexMap::new();
    benefits_data.insert("monthly_spend".to_string(), "150".into());
    let discount = get_rule_value(
        &engine,
        "membership_benefits",
        "discount",
        benefits_data.clone(),
    );
    assert!(discount.value().unwrap() == decimal_lit("15"));

    let shipping_cost = get_rule_value(
        &engine,
        "membership_benefits",
        "shipping_cost",
        benefits_data.clone(),
    );
    assert!(shipping_cost.value().unwrap() == decimal_lit("0"));

    let total_points = get_rule_value(
        &engine,
        "membership_benefits",
        "total_points",
        benefits_data,
    );
    assert!(total_points.value().unwrap() == decimal_lit("325"));
}

#[test]
fn test_05_weather_clothing() {
    let engine = load_specs_folder_examples();

    let mut data = IndexMap::new();
    data.insert("temperature".to_string(), "15 celsius".into());
    data.insert("is_raining".to_string(), "false".into());
    data.insert("wind_speed".to_string(), "10".into());

    let clothing_layer =
        get_rule_value(&engine, "weather_clothing", "clothing_layer", data.clone());
    assert!(matches!(clothing_layer.value(),Some(Value::Text(text)) if text=="light"));
    let needs_jacket = get_rule_value(&engine, "weather_clothing", "needs_jacket", data);
    assert!(matches!(needs_jacket.value(), Some(Value::Boolean(false))));
}

#[test]
fn test_nl_tax_net_salary() {
    let engine = load_specs_folder_examples();

    let mut data = IndexMap::new();
    data.insert("gross_salary".to_string(), "5000 eur".into());
    data.insert("pay_period".to_string(), "month".into());
    data.insert("income_source".to_string(), "employment".into());
    data.insert("pension_contribution".to_string(), "0 eur".into());
    data.insert("payroll_tax_credit".to_string(), "true".into());
    for rule in ["net_salary", "gross_annual_salary"] {
        assert!(get_rule_value(&engine, "net_salary", rule, data.clone())
            .value()
            .is_some());
    }
}
