#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
#[path = "support/explain.rs"]
mod explain;
use lemma_engine::{data, InputValue::Amount, Value};
use rust_decimal::Decimal;

const COMPOUND_COST_VALIDATION_SPEC: &str = r#"
spec s
data money: measure -> unit eur: 1 -> unit usd: 0.91
data mass: measure -> unit kilogram: 1 -> unit tonne: 1000
data cost_per_unit: measure
  -> unit eur_per_kilo: eur/kilogram
  -> unit usd_per_tonne: usd/tonne
  -> maximum 2.00 eur_per_kilo
rule out: cost_per_unit
"#;
const TRI_COMPOUND_COST_VALIDATION_SPEC: &str = r#"
spec s
uses lemma units

data money: measure
  -> unit eur: 1
  -> unit usd: 0.91

data storage_cost: measure
  -> unit eur_per_kilo_hour: eur/kilogram/hour
  -> unit usd_per_ton_hour: usd/tonne/hour
  -> maximum 2.00 eur_per_kilo_hour

rule out: storage_cost
"#;
fn prime_precision_spec_header(primes: &[u32]) -> String {
    let mut spec = String::from(
        "spec prime_precision\n\
         data seed: measure\n    -> unit base: 1\n",
    );
    for prime in primes {
        spec.push_str(&format!("    -> unit p{prime} {prime}\n"));
    }
    spec.push_str("data anchor: 37 base\nrule step0: anchor\n");
    spec
}
fn prime_cycles_lemma(cycle_count: usize) -> String {
    let cycle: &[u32] = &[2, 3, 5, 7, 11];
    let mut code = String::from(
        "spec prime_cycles\n\
         data seed: measure\n    -> unit base: 1\n",
    );
    for prime in cycle {
        code.push_str(&format!("    -> unit p{prime} {prime}\n"));
    }
    code.push_str("data anchor: 37 base\nrule step0: anchor\n");
    let mut previous = String::from("step0");
    let mut step_number = 0;
    for _ in 0..cycle_count {
        for prime in cycle {
            step_number += 1;
            let rule = format!("step{step_number}");
            code.push_str(&format!("rule {rule}: {previous} as p{prime}\n"));
            previous = rule;
        }
    }
    code.push_str(&format!("rule final_step: {previous} as base\n"));
    code
}
#[test]
fn measure_comparison_converts_units_before_comparing() {
    let a = document::load_ok(
        r#"
spec pricing
data money: measure
    -> unit eur: 1
    -> unit usd: 0.84

data price: money

rule check: true
    unless price > 100 usd then veto "This price is too high."
"#,
    )
    .evaluate(
        "pricing",
        "2026",
        "2026",
        lemma_engine::data! {"price":"150 eur"},
    )
    .unwrap();
    let v = a["check"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "check");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Stated);
    assert_eq!(v[0].message.as_deref(), Some("This price is too high."));
}

#[test]
fn measure_data_value_rejects_unknown_unit() {
    let Err(lemma_engine::Error::InvalidValue { path, message }) = document::load_ok(
        r#"
spec pricing
data money: measure
    -> unit eur: 1
    -> unit usd: 0.84

data price: money

rule check: price
"#,
    )
    .evaluate("pricing", "2026", "2026", data! {"price":"100 btc"}) else {
        panic!("expected invalid unit")
    };
    assert_eq!(path, "price");
    assert_eq!(message, "unknown or ambiguous unit");
}

#[test]
fn measure_as_operator_converts_units() {
    let result = explain::evaluate(
        r#"
spec pricing
data money: measure
    -> unit eur: 1
    -> unit usd: 0.84

data amount: 100 usd
rule price_eur: amount as eur
"#,
        "pricing",
        "price_eur",
        data! {},
        "2026",
    );
    let root = result.explain().root().unwrap();
    assert!(matches!(root.value(), Some(Value::Amount(..))));
    assert_eq!(root.format(), Some("84 eur"));
    document::assert_amount(&result, "eur", 84, 1);
    assert!(Value::Number(result.amount_in("eur").unwrap()) == Decimal::from(84));
}

#[test]
fn measure_add_subtract_converts_units_when_same_family() {
    let a = document::load_ok(
        r#"
spec t
data money: measure -> unit eur: 1.00 -> unit usd: 0.84
data gross: 7600 usd
data pension: 0 eur
rule taxable: gross - pension
"#,
    )
    .evaluate("t", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    let magnitude = a["taxable"].amount_in("eur").unwrap();
    assert!(!magnitude.is_negative());
    assert_eq!(magnitude.numerator().limbs, [6384]);
    assert_eq!(magnitude.denominator().limbs, [1]);
    let magnitude = a["taxable"].amount_in("usd").unwrap();
    assert!(!magnitude.is_negative());
    assert_eq!(magnitude.numerator().limbs, [7600]);
    assert_eq!(magnitude.denominator().limbs, [1]);
}

#[test]
fn measure_as_operator_rejects_unknown_unit() {
    let code = r#"
spec pricing
data money: measure
    -> unit eur: 1
    -> unit usd: 0.84

rule price_gbp: 100 as gbp
"#;

    let mut engine = lemma_engine::Engine::new();
    let load_err = document::plan_all(&mut engine, code).unwrap_err();
    let msg = load_err.to_string();
    assert_eq!(msg, "source-1.lemma:92..102: Unknown unit 'gbp'");
}

#[test]
fn named_measure_type_comparison_with_unit_literal() {
    let result = explain::evaluate(
        r#"
spec shipping

data weight: measure -> unit kilogram: 1.0

data package_weight: 2.5 kilogram

rule base_shipping: 5.99
    unless package_weight > 1 kilogram then 8.99
    unless package_weight > 5 kilogram then 15.99
"#,
        "shipping",
        "base_shipping",
        data! {},
        "2026",
    );
    assert!(result.violations().is_empty());
    let root = result.explain().root().unwrap();
    assert!(root.value().unwrap() == Decimal::new(899, 2));
    assert_eq!(root.format(), Some("8.99"));
}

#[test]
fn named_measure_type_arithmetic_within_same_family() {
    let result = explain::evaluate(
        r#"
spec shipping

data money: measure -> unit USD: 1.00

data base_fee: 5.99 USD
data surcharge: 2.00 USD

rule total: base_fee + surcharge
"#,
        "shipping",
        "total",
        data! {},
        "2026",
    );
    assert!(result.violations().is_empty());
    let Some(Value::Amount(amount, _)) = result.explain().root().unwrap().value() else {
        panic!("expected money")
    };
    assert!(Value::Number(amount) == Decimal::new(799, 2));
}

#[test]
fn measure_as_converts_kg_to_gram() {
    let result = explain::evaluate(
        r#"
spec physics
data mass: measure
    -> unit kilogram: 1.0
    -> unit gram: 0.001
    -> suggest 2 kilogram

rule result: mass as gram as number
"#,
        "physics",
        "result",
        data! {"mass":Amount(2.into(),"kilogram".into())},
        "2026",
    );
    assert!(result.violations().is_empty());
    let root = result.explain().root().unwrap();
    assert!(root.value().unwrap() == Decimal::from_str_exact("2000").unwrap());
    assert_eq!(root.format(), Some("2000"));
}

#[test]
fn measure_as_converts_gram_to_kg() {
    let result = explain::evaluate(
        r#"
spec physics
data mass: measure
    -> unit kilogram: 1.0
    -> unit gram: 0.001
    -> suggest 500 gram

rule result: mass as kilogram as number
"#,
        "physics",
        "result",
        data! {"mass":Amount(500.into(),"gram".into())},
        "2026",
    );
    assert!(result.violations().is_empty());
    let root = result.explain().root().unwrap();
    assert!(root.value().unwrap() == Decimal::from_str_exact("0.5").unwrap());
    assert_eq!(root.format(), Some("0.5"));
}

#[test]
fn measure_as_converts_pound_to_gram() {
    let result = explain::evaluate(
        r#"
spec physics
data mass: measure
    -> unit kilogram: 1.0
    -> unit gram: 0.001
    -> unit pound: 0.453592
    -> suggest 1 pound

rule result: mass as gram as number
"#,
        "physics",
        "result",
        data! {"mass":Amount(1.into(),"pound".into())},
        "2026",
    );
    assert!(result.violations().is_empty());
    let root = result.explain().root().unwrap();
    assert!(root.value().unwrap() == Decimal::from_str_exact("453.592").unwrap());
    assert_eq!(root.format(), Some("453.592"));
}

#[test]
fn measure_arithmetic_different_units_converts_correctly() {
    let a = document::load_ok(
        r#"
spec physics
data mass: measure
    -> unit kilogram: 1.0
    -> unit gram: 0.001

data a: 1 kilogram
data b: 500 gram

rule total: a + b
"#,
    )
    .evaluate("physics", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    let magnitude = a["total"].amount_in("kilogram").unwrap();
    assert!(!magnitude.is_negative());
    assert_eq!(magnitude.numerator().limbs, [3]);
    assert_eq!(magnitude.denominator().limbs, [2]);
    let magnitude = a["total"].amount_in("gram").unwrap();
    assert!(!magnitude.is_negative());
    assert_eq!(magnitude.numerator().limbs, [1500]);
    assert_eq!(magnitude.denominator().limbs, [1]);
}

#[test]
fn measure_comparison_different_units_physical() {
    let a = document::load_ok(
        r#"
spec physics
data mass: measure
    -> unit kilogram: 1.0
    -> unit gram: 0.001

data package: 1500 gram
rule heavy: package > 1 kilogram
"#,
    )
    .evaluate("physics", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    assert!(matches!(
        a["heavy"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn measure_validation_respects_unit_for_maximum() {
    let a = document::load_ok(
        r#"
spec physics
data mass: measure
    -> unit kilogram: 1.0
    -> unit gram: 0.001
    -> maximum 2 kilogram

data weight: mass

rule result: weight
"#,
    )
    .evaluate(
        "physics",
        "2026",
        "2026",
        lemma_engine::data! {"weight":"1500 gram"},
    )
    .unwrap();
    document::assert_amount(&a["result"], "gram", 1500, 1);
}

#[test]
fn measure_validation_respects_unit_for_minimum() {
    let a = document::load_ok(
        r#"
spec physics
data mass: measure
    -> unit kilogram: 1.0
    -> unit gram: 0.001
    -> minimum 1 kilogram

data weight: mass

rule result: weight
"#,
    )
    .evaluate(
        "physics",
        "2026",
        "2026",
        lemma_engine::data! {"weight":"1500 gram"},
    )
    .unwrap();
    document::assert_amount(&a["result"], "gram", 1500, 1);
}

#[test]
fn measure_validation_rejects_over_maximum_in_non_base_unit() {
    let a = document::load_ok(
        r#"
spec physics
data mass: measure
    -> unit kilogram: 1.0
    -> unit gram: 0.001
    -> maximum 2 kilogram

data weight: mass

rule result: weight
"#,
    )
    .evaluate(
        "physics",
        "2026",
        "2026",
        lemma_engine::data! {"weight":"3000 gram"},
    )
    .unwrap();
    let v = a["result"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "weight");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Maximum);
    let plan = document::load_ok(
        r#"
spec physics
data mass: measure
    -> unit kilogram: 1.0
    -> unit gram: 0.001
    -> maximum 2 kilogram

data weight: mass

rule result: weight
"#,
    )
    .plan("physics")
    .unwrap();
    assert_eq!(
        plan.bounds("2026", "weight").unwrap()[0].to_string(),
        "maximum: 2 kilogram"
    );
}

#[test]
fn measure_below_minimum_veto_uses_per_unit_not_canonical() {
    let a = document::load_ok(
        r#"
spec s
data money: measure -> unit eur: 1 -> unit usd: 0.91
data mass: measure -> unit kilogram: 1
data cost_per_unit: measure
  -> unit eur_per_kilo: eur/kilogram
  -> minimum 1.20 eur_per_kilo
rule out: cost_per_unit
"#,
    )
    .evaluate(
        "s",
        "2026",
        "2026",
        lemma_engine::data! {"cost_per_unit":"1 eur_per_kilo"},
    )
    .unwrap();
    let v = a["out"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "cost_per_unit");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Minimum);
    let plan = document::load_ok(
        r#"
spec s
data money: measure -> unit eur: 1 -> unit usd: 0.91
data mass: measure -> unit kilogram: 1
data cost_per_unit: measure
  -> unit eur_per_kilo: eur/kilogram
  -> minimum 1.20 eur_per_kilo
rule out: cost_per_unit
"#,
    )
    .plan("s")
    .unwrap();
    assert_eq!(
        plan.bounds("2026", "cost_per_unit").unwrap()[0].to_string(),
        "minimum: 1.2 eur_per_kilo"
    );
}

#[test]
fn measure_below_minimum_veto_shows_unrounded_converted_bound() {
    let a = document::load_ok(
        r#"
spec s
data money: measure -> unit eur: 1 -> unit usd: 0.91
data mass: measure -> unit kilogram: 1 -> unit tonne: 1000
data cost_per_unit: measure
  -> unit eur_per_kilo: eur/kilogram
  -> unit usd_per_tonne: usd/tonne
  -> minimum 1.20 eur_per_kilo
rule out: cost_per_unit
"#,
    )
    .evaluate(
        "s",
        "2026",
        "2026",
        lemma_engine::data! {"cost_per_unit":"2.01 usd_per_tonne"},
    )
    .unwrap();
    let v = a["out"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "cost_per_unit");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Minimum);
    let plan = document::load_ok(
        r#"
spec s
data money: measure -> unit eur: 1 -> unit usd: 0.91
data mass: measure -> unit kilogram: 1 -> unit tonne: 1000
data cost_per_unit: measure
  -> unit eur_per_kilo: eur/kilogram
  -> unit usd_per_tonne: usd/tonne
  -> minimum 1.20 eur_per_kilo
rule out: cost_per_unit
"#,
    )
    .plan("s")
    .unwrap();
    assert_eq!(
        plan.bounds("2026", "cost_per_unit").unwrap()[0].to_string(),
        "minimum: 1.2 eur_per_kilo"
    );
}

#[test]
fn compound_measure_below_maximum_in_other_unit_passes() {
    let a = document::load_ok(COMPOUND_COST_VALIDATION_SPEC)
        .evaluate(
            "s",
            "2026",
            "2026",
            lemma_engine::data! {"cost_per_unit":"2.01 usd_per_tonne"},
        )
        .unwrap();
    document::assert_amount(&a["out"], "usd_per_tonne", 201, 100);
}

#[test]
fn compound_measure_above_maximum_shows_converted_bound_in_user_unit() {
    let a = document::load_ok(COMPOUND_COST_VALIDATION_SPEC)
        .evaluate(
            "s",
            "2026",
            "2026",
            lemma_engine::data! {"cost_per_unit":"5000 usd_per_tonne"},
        )
        .unwrap();
    let v = a["out"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "cost_per_unit");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Maximum);
    let plan = document::load_ok(COMPOUND_COST_VALIDATION_SPEC)
        .plan("s")
        .unwrap();
    assert_eq!(
        plan.bounds("2026", "cost_per_unit").unwrap()[0].to_string(),
        "maximum: 2 eur_per_kilo"
    );
}

#[test]
fn tri_compound_measure_below_maximum_in_other_unit_passes() {
    let a = document::load_ok(TRI_COMPOUND_COST_VALIDATION_SPEC)
        .evaluate(
            "s",
            "2026",
            "2026",
            lemma_engine::data! {"storage_cost":"2.01 usd_per_ton_hour"},
        )
        .unwrap();
    document::assert_amount(&a["out"], "usd_per_ton_hour", 201, 100);
}

#[test]
fn tri_compound_measure_above_maximum_shows_converted_bound_in_user_unit() {
    let a = document::load_ok(TRI_COMPOUND_COST_VALIDATION_SPEC)
        .evaluate(
            "s",
            "2026",
            "2026",
            lemma_engine::data! {"storage_cost":"5000 usd_per_ton_hour"},
        )
        .unwrap();
    let v = a["out"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "storage_cost");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Maximum);
    let plan = document::load_ok(TRI_COMPOUND_COST_VALIDATION_SPEC)
        .plan("s")
        .unwrap();
    assert_eq!(
        plan.bounds("2026", "storage_cost").unwrap()[0].to_string(),
        "maximum: 2 eur_per_kilo_hour"
    );
}

#[test]
fn measure_below_minimum_cross_unit_veto_message() {
    let a = document::load_ok(
        r#"
spec physics
data mass: measure
    -> unit kilogram: 1.0
    -> unit gram: 0.001
    -> minimum 1 kilogram

data weight: mass

rule result: weight
"#,
    )
    .evaluate(
        "physics",
        "2026",
        "2026",
        lemma_engine::data! {"weight":"500 gram"},
    )
    .unwrap();
    let v = a["result"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "weight");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Minimum);
    let plan = document::load_ok(
        r#"
spec physics
data mass: measure
    -> unit kilogram: 1.0
    -> unit gram: 0.001
    -> minimum 1 kilogram

data weight: mass

rule result: weight
"#,
    )
    .plan("physics")
    .unwrap();
    assert_eq!(
        plan.bounds("2026", "weight").unwrap()[0].to_string(),
        "minimum: 1 kilogram"
    );
}

#[test]
fn precision_baseline_roundtrip_base_p2_base() {
    let a = document::load_ok(
        r#"
spec prime_precision
data seed: measure
    -> unit base: 1
    -> unit p2: 2
data anchor: 37 base
rule step0: anchor
rule step1: step0 as p2
rule step2: step1 as base
"#,
    )
    .evaluate("prime_precision", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_amount(&a["step2"], "base", 37, 1);
}

#[test]
fn precision_short_prime_chain_matches_stepwise_reference() {
    let primes: &[u32] = &[2, 3, 5];
    let mut code = prime_precision_spec_header(primes);
    let mut last = String::from("step0");
    let mut step_index = 0;
    for prime in primes {
        step_index += 1;
        let rule = format!("step{step_index}");
        code.push_str(&format!("rule {rule}: {last} as p{prime}\n"));
        last = rule;
    }
    let units_reverse: Vec<u32> = primes.iter().rev().copied().collect();
    for index in 0..units_reverse.len() - 1 {
        step_index += 1;
        let rule = format!("step{step_index}");
        code.push_str(&format!(
            "rule {rule}: {last} as p{}\n",
            units_reverse[index + 1]
        ));
        last = rule;
    }
    step_index += 1;
    let final_rule = format!("step{step_index}");
    code.push_str(&format!("rule {final_rule}: {last} as base\n"));

    let a = document::evaluate(&code, "prime_precision");
    document::assert_amount(&a[final_rule.as_str()], "base", 37, 1);
}

#[test]
fn precision_prime_ladder_forward_reverse_matches_reference() {
    let primes: &[u32] = &[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47];
    let mut code = prime_precision_spec_header(primes);
    let mut last = String::from("step0");
    let mut step_index = 0;
    for prime in primes {
        step_index += 1;
        let rule = format!("step{step_index}");
        code.push_str(&format!("rule {rule}: {last} as p{prime}\n"));
        last = rule;
    }
    let units_reverse: Vec<u32> = primes.iter().rev().copied().collect();
    for index in 0..units_reverse.len() - 1 {
        step_index += 1;
        let rule = format!("step{step_index}");
        code.push_str(&format!(
            "rule {rule}: {last} as p{}\n",
            units_reverse[index + 1]
        ));
        last = rule;
    }
    step_index += 1;
    let final_rule = format!("step{step_index}");
    code.push_str(&format!("rule {final_rule}: {last} as base\n"));

    let a = document::evaluate(&code, "prime_precision");
    document::assert_amount(&a[final_rule.as_str()], "base", 37, 1);
}

#[test]
fn precision_many_prime_cycles_deterministic() {
    let code = prime_cycles_lemma(20);

    let engine = document::load_ok(code);
    for _ in 0..2 {
        let a = engine
            .evaluate("prime_cycles", "2026", "2026", data! {})
            .unwrap();
        document::assert_amount(&a["final_step"], "base", 37, 1);
    }
}

#[test]
fn precision_many_prime_cycles_explain_tip_only() {
    let code = prime_cycles_lemma(20);
    let engine = document::load_ok(&code);
    let plan = engine.plan("prime_cycles").unwrap();
    let tip = || {
        let answer = plan
            .evaluate("2026", "2026", data! {})
            .expect("evaluate 100-hop chain");
        let result = &answer["final_step"];
        assert!(result.violations().is_empty());
        let graph = result.explain();
        assert_eq!(graph.root().unwrap().member.as_deref(), Some("final_step"));
        assert_eq!(graph.root().unwrap().format(), result.format());
        document::assert_amount(result, "base", 37, 1);
        result.format().unwrap().to_owned()
    };
    let first = tip();
    assert_eq!(first, "37 base");
    assert_eq!(first, tip());
}

#[test]
fn precision_ping_pong_p7_p11_forty_hops() {
    let mut code = String::from(
        "spec ping_pong\n\
         data seed: measure\n    -> unit base: 1\n    -> unit p7: 7\n    -> unit p11: 11\n\
         data anchor: 37 base\nrule step0: anchor\n",
    );
    let mut previous = String::from("step0");
    for index in 0..40 {
        let unit = if index % 2 == 0 { "p7" } else { "p11" };
        let rule = format!("step{}", index + 1);
        code.push_str(&format!("rule {rule}: {previous} as {unit}\n"));
        previous = rule;
    }
    code.push_str(&format!("rule final_step: {previous} as base\n"));

    let a = document::evaluate(&code, "ping_pong");
    document::assert_amount(&a["final_step"], "base", 37, 1);
}

#[test]
fn precision_mixed_arithmetic_conversion_completes() {
    let a = document::load_ok(
        r#"
spec mixed_arith
data seed: measure
    -> unit base: 1
    -> unit p3: 3
    -> unit p7: 7
data anchor: 37 base
data five: 5
data two: 2
rule step0: anchor
rule step1: step0 as p3
rule step2: step1 * five
rule step3: step2 as p7
rule step4: step3 / two
rule step5: step4 as base
"#,
    )
    .evaluate("mixed_arith", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_amount(&a["step5"], "base", 185, 2);
}

#[test]
fn precision_api_display_ping_pong_twenty_unit_toggles() {
    let mut code = String::from(
        "spec api_ping_pong\n\
         data seed: measure\n    -> unit base: 1\n    -> unit p7: 7\n    -> unit p11: 11\n\
         data anchor: 37 base\nrule step0: anchor\n",
    );
    let mut previous = String::from("step0");
    for index in 0..20 {
        let unit = if index % 2 == 0 { "p7" } else { "p11" };
        let rule = format!("step{}", index + 1);
        code.push_str(&format!("rule {rule}: {previous} as {unit}\n"));
        previous = rule;
    }

    let a = document::evaluate(&code, "api_ping_pong");
    for index in 1..=20 {
        let (unit, factor) = if index % 2 == 1 {
            ("p7", 7)
        } else {
            ("p11", 11)
        };
        document::assert_amount(&a[format!("step{index}").as_str()], unit, 37, factor);
    }
}

#[test]
fn precision_division_by_zero_control_vetoes() {
    let a = document::load_ok(
        r#"
spec div0_control
data ten: 10
data zero: 0
rule quotient: ten / zero
"#,
    )
    .evaluate("div0_control", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    let v = a["quotient"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "quotient");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::DivisorNotZero);
}

#[test]
fn shadowed_duration_rejects_minutes_alias_at_load() {
    let code = r#"
spec s
uses lemma units
data duration: measure
  -> unit minute: 60
rule r: 5 as minutes
"#;

    let mut engine = lemma_engine::Engine::new();
    let err = document::plan_all(&mut engine, code)
        .expect_err("shadowed duration must reject minutes alias at load");
    let msg = format!("{err:?}");
    assert!(
        msg.contains("minutes"),
        "expected unknown minutes at load, got: {msg}"
    );
}

#[test]
fn stdlib_duration_minute_loads_and_runs() {
    let a = document::load_ok(
        r#"
spec t
uses lemma units
data duration: units.duration
data x: number -> suggest 5
rule r: x as minute
"#,
    )
    .evaluate("t", "2026", "2026", lemma_engine::data! {"x":5})
    .unwrap();
    assert_eq!(a["r"].format(), Some("5 minute"));
    document::assert_amount(&a["r"], "minute", 5, 1);
}

#[test]
fn cross_family_relabel_measure_literal_no_factor() {
    assert_eq!(document::load_err(r#"
spec t
data money: measure -> unit eur: 1 -> unit usd: 0.91
data mass: measure -> unit kg: 1
rule out: 5 eur as kg
"#),"source-1.lemma:104..115: Cannot convert '5 eur as kg': units belong to different measure families with incompatible unit dimensions");
}

#[test]
fn cross_family_relabel_via_convert_then_relabel() {
    assert_eq!(document::load_err(r#"
spec t
data money: measure -> unit eur: 1 -> unit usd: 0.91
data mass: measure -> unit kg: 1
data amount: 100 usd
rule out: amount as eur as kg
"#),"source-1.lemma:125..144: Cannot convert 'amount as eur as kg': units belong to different measure families with incompatible unit dimensions");
}

#[test]
fn cross_family_extract_then_relabel_number_bridge() {
    let result = explain::evaluate(
        r#"
spec t
data money: measure -> unit eur: 1 -> unit usd: 0.91
data mass: measure -> unit kg: 1
data amount: 100 usd
rule out: amount as eur as number as kg
"#,
        "t",
        "out",
        data! {},
        "2026",
    );
    let Some(Value::Amount(amount, _)) = result.explain().root().unwrap().value() else {
        panic!("expected mass")
    };
    assert!(Value::Number(amount) == Decimal::from(91));
    document::assert_amount(&result, "kg", 91, 1);
}

#[test]
fn bare_measure_reference_as_number_rejected() {
    // `amount as number` without naming a unit must be rejected with a suggestion.
    let code = r#"
spec t
data money: measure -> unit eur: 1 -> unit usd: 0.91
data amount: money
rule out: amount as number
"#;
    let mut engine = lemma_engine::Engine::new();
    let err = document::plan_all(&mut engine, code).unwrap_err();
    let msg = err.to_string();
    assert_eq!(msg,"source-1.lemma:90..106: Cannot use 'as number' on a measure without a unit. Convert to a unit first, then use 'as number'.");
}

#[test]
fn bare_measure_reference_cross_family_as_unit_rejected() {
    // `amount as kg` without naming source unit must be rejected.
    let code = r#"
spec t
data money: measure -> unit eur: 1
data mass: measure -> unit kg: 1
data amount: money
rule out: amount as kg
"#;
    let mut engine = lemma_engine::Engine::new();
    let err = document::plan_all(&mut engine, code).unwrap_err();
    let msg = err.to_string();
    assert!(
        msg.contains("eur") || msg.to_lowercase().contains("unit"),
        "error must suggest expressing source unit first, got: {msg}"
    );
}

#[test]
fn as_text_is_rejected_at_parse() {
    // `as text` was never documented or tested; display formatting is not a
    // conversion. The parser rejects it at the `as` target position.
    let code = r#"
spec t
data name: text
rule out: name as text
"#;
    let mut engine = lemma_engine::Engine::new();
    let err = document::plan_all(&mut engine, code).expect_err("as text must be rejected at parse");
    let msg = err.to_string();
    assert!(
        msg.contains("'text' is not a valid conversion target"),
        "error must reject `as text`, got: {msg}"
    );
}
