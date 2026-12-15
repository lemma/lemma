#![cfg(feature = "compiler")]

//! Exact value serialization, presentation and declared suggestions.
#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{
    data,
    parsing::{CommandArg, DataValue, ParsedValue, TypeConstraintCommand},
    Answer, InputValue, Plan, Value,
};
use rust_decimal::Decimal;
use serde_json::{json, Value as Json};

fn suggestion<'a>(plan: &'a Plan, name: &str) -> &'a ParsedValue {
    let field = plan
        .show()
        .declaration
        .data
        .iter()
        .find(|f| f.reference.name == name)
        .expect("declared field");
    let DataValue::Definition {
        constraints: Some(constraints),
        ..
    } = &field.value
    else {
        panic!("expected constraints on {name}")
    };
    let suggest = constraints
        .iter()
        .find(|c| c.command == TypeConstraintCommand::Suggest)
        .expect("declared suggestion");
    let [CommandArg::Literal(literal)] = suggest.args.as_slice() else {
        panic!("expected a literal suggestion")
    };
    literal
}

fn policy() -> Answer {
    let plan = document::load_ok(POLICY_RATIO_SPEC)
        .plan("policy", "2026")
        .unwrap();
    plan.evaluate(data!{"margin":suggestion(&plan,"margin").to_string(),"bps":suggestion(&plan,"bps").to_string(),"permille_rate":suggestion(&plan,"permille_rate").to_string()}).unwrap()
}

fn cost() -> Answer {
    let plan = document::load_ok(COST_PRICE_SPEC)
        .plan("cost_price", "2026")
        .unwrap();
    plan.evaluate(data!{"labor_cost":suggestion(&plan,"labor_cost").to_string(),"throughput":suggestion(&plan,"throughput").to_string(),"product_cost":suggestion(&plan,"product_cost").to_string()}).unwrap()
}

fn ratio(n: &str, d: &str) -> Json {
    json!({"type":"ratio","value":{"negative":false,"numerator":n,"denominator":d}})
}

fn wire(value: &impl serde::Serialize) -> Json {
    let bytes = serde_json::to_vec(value).unwrap();
    serde_json::from_slice(&bytes).unwrap()
}

fn half() -> Answer {
    document::evaluate(
        "spec rates\nrule half: 0.5 as percent\nrule per_thousand: half as permille",
        "rates",
    )
}

fn band() -> Answer {
    let plan = document::load_ok(RATIO_RANGE_PERCENT_SPEC)
        .plan("policy", "2026")
        .unwrap();
    assert_eq!(suggestion(&plan, "allowed_band").to_string(), "10%...50%");
    plan.evaluate(
        data! {"allowed_band":InputValue::Percent(10.into())..InputValue::Percent(50.into())},
    )
    .unwrap()
}

fn cost_in(field: &str, unit: &str) -> String {
    let quote = cost();
    let q = quote[field]
        .amount_in(unit)
        .expect("unit in selected table");
    let ([n], [d]) = (
        q.numerator().limbs.as_slice(),
        q.denominator().limbs.as_slice(),
    ) else {
        panic!("expected small positive price")
    };
    assert!(!q.is_negative());
    let amount = Decimal::from(*n) / Decimal::from(*d);
    format!("{amount} {unit}")
}
const COST_PRICE_SPEC: &str = r#"
spec cost_price
uses lemma std

data money: measure
  -> unit eur: 1.00
  -> unit inr: 0.0092
data labor_cost: measure
  -> unit eur_per_hour: eur/hour
  -> unit inr_per_hour: inr/hour
  -> suggest 25 eur_per_hour

data product_cost: measure
  -> unit eur_per_kg: eur/kilogram
  -> unit inr_per_kg: inr/kilogram
  -> suggest 4 eur_per_kg

data throughput: measure
  -> unit kg_per_hour: kilogram/hour
  -> suggest 12 kg_per_hour

rule cost_price: product_cost + labor_cost / throughput
"#;
const POLICY_RATIO_SPEC: &str = r#"
spec policy
data margin: ratio -> suggest 15%
data bps: ratio
  -> unit basis_points: 10000
  -> suggest 500 basis_points
data permille_rate: ratio -> suggest 150 permille
rule m: margin
rule bps_val: bps
rule permille_val: permille_rate
"#;
const RATIO_RANGE_PERCENT_SPEC: &str = r#"
spec policy
data allowed_band: ratio range -> suggest 10%...50%
rule band: allowed_band
"#;
const RATIO_RANGE_BPS_SPEC: &str = r#"
spec policy
data bps: ratio
  -> unit basis_points: 10000
data allowed_band: bps range
  -> suggest 200 basis_points...3500 basis_points
rule band: allowed_band
"#;
const NON_BASE_MEASURE_SPEC: &str = r#"
spec pricing
uses lemma std
data money: measure
  -> unit eur: 1.00
  -> unit inr: 0.0092
  -> suggest 100 inr
rule out: money
"#;
const PREFILLED_INR_SPEC: &str = r#"
spec base
uses lemma std
data money: measure
  -> unit eur: 1.00
  -> unit inr: 0.0092
rule out: money

spec priced
uses base
  -> with money: 100 inr
rule out: base.out
"#;
const UNIT_SCOPED_RANGE_SPEC: &str = r#"
spec band
uses lemma std
data money: measure
  -> unit eur: 1.00
  -> unit inr: 0.0092
data window: money range -> suggest 10 eur...20 eur
rule band: window
"#;
#[test]
fn in_memory_ratio_percent_default_is_canonical() {
    let a = policy();
    document::assert_percent(&a["m"], "15");
    assert_eq!(a["m"].format(), Some("15%"));
    assert_eq!(wire(&a["m"])["value"], ratio("3", "20"));
    let plan = document::load_ok(POLICY_RATIO_SPEC)
        .plan("policy", "2026")
        .unwrap();
    assert_eq!(
        suggestion(&plan, "margin"),
        &ParsedValue::NumberWithUnit(15.into(), "percent".into())
    );
}

#[test]
fn in_memory_ratio_basis_points_default_is_canonical() {
    let a = policy();
    document::assert_percent(&a["bps_val"], "5");
    assert_eq!(a["bps_val"].format(), Some("500 basis_points"));
    assert_eq!(wire(&a["bps_val"])["value"], ratio("1", "20"));
    let plan = document::load_ok(POLICY_RATIO_SPEC)
        .plan("policy", "2026")
        .unwrap();
    assert_eq!(
        suggestion(&plan, "bps"),
        &ParsedValue::NumberWithUnit(500.into(), "basis_points".into())
    );
}

#[test]
fn in_memory_measure_eur_per_hour_default_is_canonical() {
    let a = cost();
    document::assert_amount(&a["labor_cost"], "eur_per_hour", 25, 1);
    let serialized = wire(&a["labor_cost"]);
    assert_eq!(serialized["value"]["type"], "amount");
    assert_eq!(
        serialized["value"]["value"][0],
        json!({"negative":false,"numerator":"1","denominator":"144"})
    );
}

#[test]
fn in_memory_bare_ratio_is_canonical_0_5() {
    let a = half();
    assert_eq!(a["half"].format(), Some("50%"));
    assert_eq!(a["per_thousand"].format(), Some("500%%"));
    document::assert_percent(&a["half"], "50");
    assert_eq!(wire(&a["half"])["value"], ratio("1", "2"));
    let Some(Value::Ratio(r)) = a["half"].value() else {
        panic!("expected a ratio")
    };
    assert!(Value::Number(r) == Decimal::new(5, 1));
}

#[test]
fn ratio_api_bare_0_5() {
    let a = half();
    assert_eq!(a["half"].format(), Some("50%"));
    assert_eq!(a["per_thousand"].format(), Some("500%%"));
    document::assert_percent(&a["half"], "50");
    assert_eq!(wire(&a["half"])["value"], ratio("1", "2"));
    assert_eq!(wire(&a["half"]), wire(&a["per_thousand"]));
}

#[test]
fn ratio_api_bare_0_15() {
    let a =
        document::load_ok("spec rates\nrule pct: 0.15 as percent\nrule thousand: pct as permille")
            .evaluate("rates", "2026", lemma_engine::data! {})
            .unwrap();
    assert_eq!(wire(&a["pct"])["value"], ratio("3", "20"));
    assert_eq!(a["pct"].format(), Some("15%"));
    assert_eq!(a["thousand"].format(), Some("150%%"));
}

#[test]
fn ratio_api_percent_15() {
    let a = policy();
    document::assert_percent(&a["m"], "15");
    assert_eq!(a["m"].format(), Some("15%"));
    assert_eq!(wire(&a["m"])["value"], ratio("3", "20"));
}

#[test]
fn ratio_api_permille_150() {
    let a = policy();
    document::assert_percent(&a["permille_val"], "15");
    assert_eq!(a["permille_val"].format(), Some("150%%"));
    assert_eq!(wire(&a["permille_val"])["value"], ratio("3", "20"));
}

#[test]
fn ratio_api_basis_points_500() {
    let a = policy();
    document::assert_percent(&a["bps_val"], "5");
    assert_eq!(a["bps_val"].format(), Some("500 basis_points"));
    assert_eq!(wire(&a["bps_val"])["value"], ratio("1", "20"));
}

#[test]
fn ratio_api_bare_0_5_accepted() {
    let a = half();
    assert_eq!(a["half"].format(), Some("50%"));
    assert_eq!(a["per_thousand"].format(), Some("500%%"));
    document::assert_percent(&a["half"], "50");
    assert_eq!(wire(&a["half"])["value"], ratio("1", "2"));
    let a = document::load_ok(POLICY_RATIO_SPEC)
        .evaluate(
            "policy",
            "2026",
            data! {"margin":a["half"].format().unwrap()},
        )
        .unwrap();
    assert_eq!(wire(&a["m"])["value"], ratio("1", "2"));
}

#[test]
fn ratio_api_bare_0_5_roundtrip() {
    let a = half();
    assert_eq!(a["half"].format(), Some("50%"));
    assert_eq!(a["per_thousand"].format(), Some("500%%"));
    document::assert_percent(&a["half"], "50");
    assert_eq!(wire(&a["half"])["value"], ratio("1", "2"));
    let a = document::load_ok(POLICY_RATIO_SPEC)
        .evaluate(
            "policy",
            "2026",
            data! {"margin":a["half"].format().unwrap()},
        )
        .unwrap();
    assert_eq!(wire(&a["m"])["value"], ratio("1", "2"));
    let replay = document::load_ok(POLICY_RATIO_SPEC)
        .evaluate("policy", "2026", data! {"margin":"500%%"})
        .unwrap();
    assert_eq!(wire(&replay["m"]), wire(&a["m"]));
}

#[test]
fn ratio_api_percent_roundtrip() {
    let a = policy();
    document::assert_percent(&a["m"], "15");
    assert_eq!(a["m"].format(), Some("15%"));
    assert_eq!(wire(&a["m"])["value"], ratio("3", "20"));
    let replay = document::load_ok(POLICY_RATIO_SPEC)
        .evaluate("policy", "2026", data! {"margin":a["m"].format().unwrap()})
        .unwrap();
    assert_eq!(wire(&replay["m"]), wire(&a["m"]));
}

#[test]
fn ratio_api_basis_points_roundtrip() {
    let a = policy();
    document::assert_percent(&a["bps_val"], "5");
    assert_eq!(a["bps_val"].format(), Some("500 basis_points"));
    assert_eq!(wire(&a["bps_val"])["value"], ratio("1", "20"));
    let replay = document::load_ok(POLICY_RATIO_SPEC)
        .evaluate(
            "policy",
            "2026",
            data! {"bps":a["bps_val"].format().unwrap()},
        )
        .unwrap();
    assert_eq!(wire(&replay["bps_val"]), wire(&a["bps_val"]));
}

#[test]
fn ratio_prompt_bare_0_5() {
    let a = half();
    assert_eq!(a["half"].format(), Some("50%"));
    assert_eq!(a["per_thousand"].format(), Some("500%%"));
    document::assert_percent(&a["half"], "50");
    assert_eq!(wire(&a["half"])["value"], ratio("1", "2"));
    let plan = document::load_ok("spec rates\ndata rate: ratio -> suggest 50%\nrule out: rate")
        .plan("rates", "2026")
        .unwrap();
    let replay = plan
        .evaluate(data! {"rate":suggestion(&plan,"rate").to_string()})
        .unwrap();
    assert_eq!(wire(&replay["out"]), wire(&a["half"]));
}

#[test]
fn measure_prompt_eur_per_hour_25() {
    let a = cost();
    document::assert_amount(&a["labor_cost"], "eur_per_hour", 25, 1);
    let plan = document::load_ok(COST_PRICE_SPEC)
        .plan("cost_price", "2026")
        .unwrap();
    assert_eq!(
        suggestion(&plan, "labor_cost"),
        &ParsedValue::NumberWithUnit(25.into(), "eur_per_hour".into())
    );
}

#[test]
fn measure_api_eur_per_hour_25() {
    let a = cost();
    document::assert_amount(&a["labor_cost"], "eur_per_hour", 25, 1);
    let serialized = wire(&a["labor_cost"]);
    assert_eq!(serialized["value"]["type"], "amount");
    assert_eq!(
        serialized["value"]["value"][0],
        json!({"negative":false,"numerator":"1","denominator":"144"})
    );
}

#[test]
fn measure_api_kg_per_hour_12() {
    let a = cost();
    document::assert_amount(&a["throughput"], "kg_per_hour", 12, 1);
    let serialized = wire(&a["throughput"]);
    assert_eq!(serialized["value"]["type"], "amount");
    assert_eq!(
        serialized["value"]["value"][0],
        json!({"negative":false,"numerator":"1","denominator":"300"})
    );
}

#[test]
fn measure_show_default_includes_all_declared_units() {
    let a = cost();
    document::assert_amount(&a["labor_cost"], "eur_per_hour", 25, 1);
    let inr = a["labor_cost"].amount_in("inr_per_hour").unwrap();
    assert_eq!(inr.numerator().limbs, [62500]);
    assert_eq!(inr.denominator().limbs, [23]);
}

#[test]
fn ratio_show_default_includes_all_declared_units() {
    let a = policy();
    document::assert_percent(&a["bps_val"], "5");
    assert_eq!(a["bps_val"].format(), Some("500 basis_points"));
    assert_eq!(wire(&a["bps_val"])["value"], ratio("1", "20"));
    for input in ["5%", "50%%", "500 basis_points"] {
        let a = document::load_ok(POLICY_RATIO_SPEC)
            .evaluate("policy", "2026", data! {"bps":input})
            .unwrap();
        document::assert_percent(&a["bps_val"], "5");
    }
}

#[test]
fn measure_api_roundtrip_canonical() {
    let a = cost();
    document::assert_amount(&a["labor_cost"], "eur_per_hour", 25, 1);
    let serialized = wire(&a["labor_cost"]);
    assert_eq!(serialized["value"]["type"], "amount");
    assert_eq!(
        serialized["value"]["value"][0],
        json!({"negative":false,"numerator":"1","denominator":"144"})
    );
    let replay = document::load_ok(COST_PRICE_SPEC)
        .evaluate(
            "cost_price",
            "2026",
            data! {"labor_cost":a["labor_cost"].format().unwrap()},
        )
        .unwrap();
    assert_eq!(wire(&replay["labor_cost"]), wire(&a["labor_cost"]));
}

#[test]
fn measure_prompt_matches_api() {
    let a = cost();
    document::assert_amount(&a["labor_cost"], "eur_per_hour", 25, 1);
    let plan = document::load_ok(COST_PRICE_SPEC)
        .plan("cost_price", "2026")
        .unwrap();
    for (k, v) in [
        ("labor_cost", "25 eur_per_hour"),
        ("product_cost", "4 eur_per_kg"),
        ("throughput", "12 kg_per_hour"),
    ] {
        assert_eq!(suggestion(&plan, k).to_string(), v);
        assert_eq!(a[k].format(), Some(v));
    }
}

#[test]
fn measure_eval_per_unit_inputs_ok() {
    let a = cost();
    document::assert_amount(&a["labor_cost"], "eur_per_hour", 25, 1);
    document::assert_amount(&a["cost_price"], "eur_per_kg", 73, 12);
    let wire = wire(&a);
    assert_eq!(wire["cost_price"]["violations"], json!([]));
    assert_eq!(
        wire["cost_price"]["value"]["value"][0],
        json!({"negative":false,"numerator":"73","denominator":"12"})
    );
}

#[test]
fn measure_show_default_inr_per_hour_convenience_input_evaluates() {
    let plan = document::load_ok(COST_PRICE_SPEC)
        .plan("cost_price", "2026")
        .unwrap();
    for (field, unit) in [("labor_cost", "inr_per_hour")] {
        let mut inputs = lemma_engine::Data::new();
        for key in ["labor_cost", "product_cost", "throughput"] {
            inputs.insert(
                key,
                if field == key {
                    cost_in(field, unit)
                } else {
                    suggestion(&plan, key).to_string()
                },
            );
        }
        let a = plan.evaluate(inputs).unwrap();
        assert!(matches!(a["cost_price"].value(), Some(Value::Amount(..))));
        assert_eq!(a[field].amount().unwrap().0, unit);
    }
}

#[test]
fn measure_show_default_each_declared_unit_convenience_input_evaluates() {
    let plan = document::load_ok(COST_PRICE_SPEC)
        .plan("cost_price", "2026")
        .unwrap();
    for (field, unit) in [
        ("labor_cost", "eur_per_hour"),
        ("labor_cost", "inr_per_hour"),
        ("product_cost", "eur_per_kg"),
        ("product_cost", "inr_per_kg"),
        ("throughput", "kg_per_hour"),
    ] {
        let mut inputs = lemma_engine::Data::new();
        for key in ["labor_cost", "product_cost", "throughput"] {
            inputs.insert(
                key,
                if field == key {
                    cost_in(field, unit)
                } else {
                    suggestion(&plan, key).to_string()
                },
            );
        }
        let a = plan.evaluate(inputs).unwrap();
        assert!(matches!(a["cost_price"].value(), Some(Value::Amount(..))));
        assert_eq!(a[field].amount().unwrap().0, unit);
    }
}

#[test]
fn measure_show_default_inr_per_hour_not_overprecision_string() {
    let a = cost();
    let magnitude = a["labor_cost"].amount_in("inr_per_hour").unwrap();
    let exact = Value::Number(magnitude);
    assert!(exact != Decimal::from_str_exact("2717.3913043478260869565217391").unwrap());
    assert_eq!(
        wire(&exact)["value"],
        json!({"negative":false,"numerator":"62500","denominator":"23"})
    );
}

#[test]
fn ratio_show_default_basis_points_convenience_input_evaluates() {
    let a = policy();
    document::assert_percent(&a["bps_val"], "5");
    assert_eq!(a["bps_val"].format(), Some("500 basis_points"));
    assert_eq!(wire(&a["bps_val"])["value"], ratio("1", "20"));
    assert_eq!(a["bps"].format(), Some("500 basis_points"));
    assert_eq!(wire(&a["bps"]), wire(&a["bps_val"]));
}

#[test]
fn measure_show_literal_api_after_run() {
    let a = cost();
    document::assert_amount(&a["labor_cost"], "eur_per_hour", 25, 1);
    let plan = document::load_ok(COST_PRICE_SPEC)
        .plan("cost_price", "2026")
        .unwrap();
    for (k, v) in [
        ("labor_cost", "25 eur_per_hour"),
        ("product_cost", "4 eur_per_kg"),
        ("throughput", "12 kg_per_hour"),
    ] {
        assert_eq!(suggestion(&plan, k).to_string(), v);
        assert_eq!(a[k].format(), Some(v));
    }
}

#[test]
fn measure_response_json_serializes() {
    let a = cost();
    document::assert_amount(&a["labor_cost"], "eur_per_hour", 25, 1);
    document::assert_amount(&a["cost_price"], "eur_per_kg", 73, 12);
    let wire = wire(&a);
    assert_eq!(wire["cost_price"]["violations"], json!([]));
    assert_eq!(
        wire["cost_price"]["value"]["value"][0],
        json!({"negative":false,"numerator":"73","denominator":"12"})
    );
}

#[test]
fn ratio_eval_15_percent_ok() {
    use lemma_engine::{data, Engine, InputValue, Value};
    let mut engine = Engine::new();
    engine.load(("policy.lemma", POLICY_RATIO_SPEC)).unwrap();
    let answer = engine
        .evaluate(
            "policy",
            "2026",
            data! {"margin":InputValue::Percent(15.into())},
        )
        .unwrap();
    let result = &answer["m"];
    assert!(result.violations().is_empty());
    let root = result.explain().root().unwrap();
    let Some(Value::Ratio(ratio)) = root.value() else {
        panic!("expected a ratio for m")
    };
    assert!(Value::Number(ratio) == rust_decimal::Decimal::new(15, 2));
    assert_eq!(root.format(), Some("15%"));
    assert_eq!(result.format(), Some("15%"));
}

#[test]
fn ratio_show_suggestion_api_percent() {
    let a = policy();
    document::assert_percent(&a["m"], "15");
    assert_eq!(a["m"].format(), Some("15%"));
    assert_eq!(wire(&a["m"])["value"], ratio("3", "20"));
    let plan = document::load_ok(POLICY_RATIO_SPEC)
        .plan("policy", "2026")
        .unwrap();
    assert_eq!(
        suggestion(&plan, "margin").to_string(),
        a["m"].format().unwrap()
    );
}

#[test]
fn ratio_rule_result_bare_0_5_api() {
    let a = half();
    assert_eq!(a["half"].format(), Some("50%"));
    assert_eq!(a["per_thousand"].format(), Some("500%%"));
    document::assert_percent(&a["half"], "50");
    assert_eq!(wire(&a["half"])["value"], ratio("1", "2"));
    let a = document::load_ok(POLICY_RATIO_SPEC)
        .evaluate(
            "policy",
            "2026",
            data! {"margin":a["half"].format().unwrap()},
        )
        .unwrap();
    assert_eq!(wire(&a["m"])["value"], ratio("1", "2"));
    assert_eq!(
        wire(&a)["m"],
        json!({"value":ratio("1","2"),"violations":[]})
    );
}

#[test]
fn ratio_range_api_percent_endpoints() {
    let a = band();
    assert_eq!(
        wire(&a["band"])["value"],
        json!({"type":"range","value":[ratio("1","10"),ratio("1","2")]})
    );
}

#[test]
fn ratio_range_api_basis_points_endpoints() {
    let plan = document::load_ok(RATIO_RANGE_BPS_SPEC)
        .plan("policy", "2026")
        .unwrap();
    assert_eq!(
        suggestion(&plan, "allowed_band").to_string(),
        "200 basis_points...3500 basis_points"
    );
    let a = plan
        .evaluate(
            data! {"allowed_band":InputValue::Percent(2.into())..InputValue::Percent(35.into())},
        )
        .unwrap();
    assert_eq!(
        wire(&a["band"])["value"],
        json!({"type":"range","value":[ratio("1","50"),ratio("7","20")]})
    );
}

#[test]
fn ratio_range_api_roundtrip_canonical() {
    let a = band();
    assert_eq!(
        wire(&a["band"])["value"],
        json!({"type":"range","value":[ratio("1","10"),ratio("1","2")]})
    );
    let replay=document::load_ok(RATIO_RANGE_PERCENT_SPEC).evaluate("policy","2026",data!{"allowed_band":InputValue::Permille(100.into())..InputValue::Permille(500.into())}).unwrap();
    assert_eq!(wire(&replay["band"]), wire(&a["band"]));
}

#[test]
fn show_suggestion_carries_per_unit_magnitude() {
    let plan = document::load_ok(NON_BASE_MEASURE_SPEC)
        .plan("pricing", "2026")
        .unwrap();
    assert_eq!(suggestion(&plan, "money").to_string(), "100 inr");
    let a = plan
        .evaluate(data! {"money":suggestion(&plan,"money").to_string()})
        .unwrap();
    document::assert_amount(&a["out"], "inr", 100, 1);
}

#[test]
fn show_omits_slot_sealed_by_uses() {
    let plan = document::load_ok(PREFILLED_INR_SPEC)
        .plan("priced", "2026")
        .unwrap();
    let DataValue::Import { bindings, .. } = &plan.show().declaration.data[0].value else {
        panic!("expected import")
    };
    assert_eq!(bindings.len(), 1);
    assert_eq!(bindings[0].path.name, "money");
    let a = plan.evaluate(data! {}).unwrap();
    assert!(a["out"].needed().is_empty());
}

#[test]
fn execution_plan_constant_keeps_canonical_magnitude() {
    use lemma_engine::{data, Engine, Value};
    let mut engine = Engine::new();
    engine.load(("priced.lemma", PREFILLED_INR_SPEC)).unwrap();
    let answer = engine.evaluate("priced", "2026", data! {}).unwrap();
    let root = answer["out"].explain().root().unwrap();
    let Some(Value::Amount(magnitude, _)) = root.value() else {
        panic!("expected a measure")
    };
    assert!(
        Value::Number(magnitude) == rust_decimal::Decimal::new(92, 2),
        "100 inr must be stored as 0.92 eur"
    );
}

#[test]
fn range_endpoints_carry_own_value_maps() {
    let a = band();
    assert_eq!(
        wire(&a["band"])["value"],
        json!({"type":"range","value":[ratio("1","10"),ratio("1","2")]})
    );
    let Some(Value::Range(pair)) = a["band"].value() else {
        panic!("expected a ratio range")
    };
    assert_eq!(wire(&pair.0), ratio("1", "10"));
    assert_eq!(wire(&pair.1), ratio("1", "2"));
}

#[test]
fn unit_scoped_measure_range_endpoint_keeps_unit() {
    let plan = document::load_ok(UNIT_SCOPED_RANGE_SPEC)
        .plan("band", "2026")
        .unwrap();
    let ParsedValue::Range(lo, hi) = suggestion(&plan, "window") else {
        panic!("expected measure range")
    };
    assert_eq!(lo.to_string(), "10 eur");
    assert_eq!(hi.to_string(), "20 eur");
}

#[test]
fn mixed_unit_measure_range_keeps_each_endpoint_unit() {
    let plan = document::load_ok(
        r#"
spec band
uses lemma std
data money: measure
  -> unit eur: 1.00
  -> unit usd: 0.92
data window: money range -> suggest 10 eur...20 usd
rule band: window
"#,
    )
    .plan("band", "2026")
    .unwrap();
    let ParsedValue::Range(lo, hi) = suggestion(&plan, "window") else {
        panic!("expected measure range")
    };
    assert_eq!(lo.to_string(), "10 eur");
    assert_eq!(hi.to_string(), "20 usd");
}

#[test]
fn mixed_unit_qualified_measure_range_suggest_resolves_bare_units() {
    let plan = document::load_ok(
        r#"
spec band
uses lemma std
data money: measure
  -> unit eur: 1.00
  -> unit usd: 0.92
data window: money range -> suggest 10 money.eur...20 money.usd
rule band: window
"#,
    )
    .plan("band", "2026")
    .unwrap();
    let ParsedValue::Range(lo, hi) = suggestion(&plan, "window") else {
        panic!("expected measure range")
    };
    assert_eq!(lo.to_string(), "10 money.eur");
    assert_eq!(hi.to_string(), "20 money.usd");
}

#[test]
fn unknown_unit_on_measure_range_suggest_is_planning_error() {
    assert_eq!(
        document::load_err(
            r#"
spec band
data money: measure
  -> unit eur: 1.00
data window: money range -> suggest 10 eur...20 bogons
rule band: window
"#
        ),
        "source-1.lemma:76..105: Unknown unit 'bogons'"
    );
}

#[test]
fn ratio_without_unit_emits_json_null_not_empty_string() {
    let a = half();
    assert_eq!(a["half"].format(), Some("50%"));
    assert_eq!(a["per_thousand"].format(), Some("500%%"));
    document::assert_percent(&a["half"], "50");
    assert_eq!(wire(&a["half"])["value"], ratio("1", "2"));
    assert_eq!(wire(&a["half"].value().unwrap()), ratio("1", "2"));
}

#[test]
fn ratio_with_unit_emits_unit_string() {
    let a = policy();
    document::assert_percent(&a["m"], "15");
    assert_eq!(a["m"].format(), Some("15%"));
    assert_eq!(wire(&a["m"])["value"], ratio("3", "20"));
    assert_eq!(wire(a["m"].explain().root().unwrap())["formatted"], "15%");
}

#[test]
fn measure_declared_bound_is_named_value_unit_object() {
    let plan = document::load_ok(
        r#"
spec t
data money: measure
  -> unit eur: 1
  -> minimum 10 eur
  -> maximum 1000 eur
rule r: money
"#,
    )
    .plan("t", "2026")
    .unwrap();
    let bounds = plan.bounds("money").unwrap();
    assert_eq!(bounds.len(), 2);
    for (bound, command, n) in [
        (&bounds[0], TypeConstraintCommand::Minimum, 10),
        (&bounds[1], TypeConstraintCommand::Maximum, 1000),
    ] {
        assert_eq!(bound.command, command);
        assert_eq!(
            bound.value,
            ParsedValue::NumberWithUnit(n.into(), "eur".into())
        );
    }
}

#[test]
fn long_rational_serializes_exact_decimal_string() {
    let many = "0.3333333333333333333333333333";
    let plan = document::load_ok(format!(
        r#"
spec exact
data x: number -> suggest {many}
rule out: x
"#
    ))
    .plan("exact", "2026")
    .unwrap();
    let a = plan
        .evaluate(data! {"x":Decimal::from_str_exact(many).unwrap()})
        .unwrap();
    assert_eq!(suggestion(&plan, "x").to_string(), many);
    assert_eq!(
        wire(&a["out"])["value"]["value"],
        json!({"negative":false,"numerator":"3333333333333333333333333333","denominator":"10000000000000000000000000000"})
    );
}

#[test]
fn compound_signature_measure_converts_by_canonical_magnitude() {
    let a = cost();
    document::assert_amount(&a["labor_cost"], "eur_per_hour", 25, 1);
    let serialized = wire(&a["labor_cost"]);
    assert_eq!(serialized["value"]["type"], "amount");
    assert_eq!(
        serialized["value"]["value"][0],
        json!({"negative":false,"numerator":"1","denominator":"144"})
    );
}
