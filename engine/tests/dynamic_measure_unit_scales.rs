#![cfg(feature = "compiler")]

//! Dynamic measure unit scales: `-> unit <name>: <ref>` references a `number`
//! data field or rule as the unit's scale factor. Values written in such a unit
//! are stored unscaled and settled inside the dependency-ordered walk.

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{
    data, Engine, InputValue,
    InputValue::{Amount, List},
    Requirement, Value,
};
use rust_decimal::Decimal;

fn assert_missing_scale(response: &lemma_engine::Answer, name: &str, path: &str) {
    let result = &response[name];
    assert!(
        result.value().is_none(),
        "{name}: expected missing {path}, got {result:?}"
    );
    assert!(
        result
            .violations()
            .iter()
            .any(|v| v.requirement == Requirement::Present && v.path == path),
        "{name}: expected {path}, got {:?}",
        result.violations()
    );
}

#[test]
fn scale_target_must_be_number() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec t
data flag: boolean
data money: measure
    -> unit eur: 1
    -> unit gbp: flag
"#;
    let msg = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        msg.to_lowercase().contains("number"),
        "error must say target must be number, got: {msg}"
    );
}

#[test]
fn dropped_scale_rule_reports_conversion_error() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec t
uses lemma std
data money: measure
    -> unit eur: 1
data price: measure
    -> unit eur_per_kg: basis_eur_per_kg
rule basis_eur_per_kg:
    eur / kilogram
"#;
    let msg = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert_eq!(msg, "source-1.lemma:150..153: t lacks eur required by t");
}

#[test]
fn dropped_scale_rule_on_used_spec_reports_conversion_error() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec amounts
uses lemma std
data money: measure
    -> unit eur: 1
data price: measure
    -> unit eur_per_kg: basis_eur_per_kg
rule basis_eur_per_kg:
    eur / kilogram

spec quote
uses amounts
"#;
    let msg = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert_eq!(
        msg,
        "source-1.lemma:156..159: amounts lacks eur required by amounts"
    );
}

#[test]
fn uses_qualified_scale_target_must_be_number() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
repo r

spec rate_src
data rate: boolean

spec consumer
uses rs: rate_src
data money: measure
    -> unit eur: 1
    -> unit gbp: rs.rate
"#;
    let msg = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        msg.to_lowercase().contains("number"),
        "uses-qualified scale target must be rejected when not a number, got: {msg}"
    );
}

#[test]
fn bare_name_ambiguous_as_data_and_unit_is_planning_error() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec t
data meter: number
data length: measure
    -> unit meter: 1
data money: measure
    -> unit eur: 1
    -> unit gbp: meter
"#;
    let msg = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        msg.to_lowercase().contains("ambiguous"),
        "local data that also names a unit path must be rejected as ambiguous, got: {msg}"
    );
}

#[test]
fn unknown_bare_name_keeps_single_unit_diagnostic() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec t
data money: measure
    -> unit eur: 1
    -> unit gbp: no_such_thing
"#;
    let msg = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        msg.contains("gbp") && msg.contains("Unknown unit 'no_such_thing'"),
        "error must name gbp and the unknown factor no_such_thing, got: {msg}"
    );
}

#[test]
fn amounts_money_with_dynamic_units_and_minimum_loads() {
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(
        &mut engine,
        r#"
spec amounts
data usd_rate: number
data gbp_rate: number
data money: measure
    -> unit eur: 1.00
    -> unit usd: usd_rate
    -> unit gbp: gbp_rate
    -> minimum 0 eur
"#,
    )
    .expect("plan");
}

#[test]
fn amounts_price_per_mass_with_dynamic_compound_units_loads() {
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(
        &mut engine,
        r#"
spec amounts
uses lemma std
data usd_rate: number
data gbp_rate: number
data money: measure
    -> unit eur: 1.00
    -> unit usd: usd_rate
    -> unit gbp: gbp_rate
data price_per_mass: measure
    -> unit eur_per_kg: eur/kilogram
    -> unit gbp_per_kg: gbp/kilogram
    -> unit milli_gbp_per_kg: 0.001 gbp/kilogram
    -> minimum 0 eur_per_kg
"#,
    )
    .expect("plan");
}

#[test]
fn dynamic_unit_in_compound_unit_loads() {
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(
        &mut engine,
        r#"
spec t
uses lemma std
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data price: measure
    -> unit eur_per_kg: eur/kilogram
    -> unit gbp_per_kg: gbp/kilogram
"#,
    )
    .expect("plan");
}

#[test]
fn dynamic_unit_squared_compound_loads() {
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(
        &mut engine,
        r#"
spec t
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data money_squared: measure
    -> unit gbp_squared: gbp * gbp
"#,
    )
    .expect("plan");
}

#[test]
fn two_distinct_dynamic_units_in_compound_loads() {
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(
        &mut engine,
        r#"
spec bedragen
uses lemma std
data eur_usd_rate: number
data pack_in_kilogram: number
data money: measure
    -> unit eur: 1.00
    -> unit usd: eur_per_usd
data pack_mass: std.mass
    -> unit pack: pack_in_kilogram
data mass_price: measure
    -> unit eur_per_kg: eur/kilogram
    -> unit usd_per_kg: usd/kilogram
    -> unit eur_per_ce: eur/pack
    -> unit usd_per_ce: usd/pack
rule eur_per_usd:
    1 / eur_usd_rate
"#,
    )
    .expect("plan");
}

#[test]
fn convert_two_distinct_dynamic_compound_units() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec bedragen
uses lemma std
data usd_rate: number
data pack_in_kilogram: number
data money: measure
    -> unit eur: 1.00
    -> unit usd: usd_rate
data pack_mass: std.mass
    -> unit pack: pack_in_kilogram
data mass_price: measure
    -> unit eur_per_kg: eur/kilogram
    -> unit usd_per_ce: usd/pack
rule in_eur: 1 usd_per_ce as eur_per_kg
rule in_usd_ce: 1.6 eur_per_kg as usd_per_ce
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            "bedragen",
            "2026",
            "2026",
            data! {"usd_rate":Decimal::new(8,1), "pack_in_kilogram":Decimal::new(5,1)},
        )
        .unwrap();
    // 1 usd_per_ce = 0.8 / 0.5 = 1.6 eur_per_kg
    let eur = response["in_eur"]
        .amount_in("eur_per_kg")
        .expect("eur_per_kg");
    assert!(Value::Number(eur) == Decimal::new(16, 1));
    let usd_ce = response["in_usd_ce"]
        .amount_in("usd_per_ce")
        .expect("usd_per_ce");
    assert!(Value::Number(usd_ce) == Decimal::new(1, 0));
}

#[test]
fn unbound_either_scale_on_two_dynamic_compound_is_missing_data() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec bedragen
uses lemma std
data usd_rate: number
data pack_in_kilogram: number
data money: measure
    -> unit eur: 1.00
    -> unit usd: usd_rate
data pack_mass: std.mass
    -> unit pack: pack_in_kilogram
data mass_price: measure
    -> unit usd_per_ce: usd/pack
rule x: 1 usd_per_ce
"#,
        )
        .unwrap();
    let missing_usd = engine
        .evaluate(
            "bedragen",
            "2026",
            "2026",
            data! {"pack_in_kilogram":Decimal::new(5,1)},
        )
        .unwrap();
    assert_missing_scale(&missing_usd, "x", "usd_rate");
    let missing_ce = engine
        .evaluate(
            "bedragen",
            "2026",
            "2026",
            data! {"usd_rate":Decimal::new(8,1)},
        )
        .unwrap();
    assert_missing_scale(&missing_ce, "x", "pack_in_kilogram");
}

#[test]
fn zero_either_scale_on_two_dynamic_compound_vetoes() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec bedragen
uses lemma std
data usd_rate: number
data pack_in_kilogram: number
data money: measure
    -> unit eur: 1.00
    -> unit usd: usd_rate
data pack_mass: std.mass
    -> unit pack: pack_in_kilogram
data mass_price: measure
    -> unit usd_per_ce: usd/pack
rule x: 1 usd_per_ce
"#,
        )
        .unwrap();
    let zero_usd = engine
        .evaluate(
            "bedragen",
            "2026",
            "2026",
            data! {"usd_rate":Decimal::new(0,0), "pack_in_kilogram":Decimal::new(5,1)},
        )
        .unwrap();
    let r = &zero_usd["x"];
    assert!(
        !r.violations().is_empty(),
        "non-positive usd scale must veto"
    );
    assert!(
        r.violations()
            .iter()
            .all(|v| v.requirement == Requirement::ScalePositive),
        "non-positive scale is a computation veto"
    );
    let zero_ce = engine
        .evaluate(
            "bedragen",
            "2026",
            "2026",
            data! {"usd_rate":Decimal::new(8,1), "pack_in_kilogram":Decimal::new(0,0)},
        )
        .unwrap();
    let r = &zero_ce["x"];
    assert!(
        !r.violations().is_empty(),
        "non-positive ce scale must veto"
    );
    assert!(
        r.violations()
            .iter()
            .all(|v| v.requirement == Requirement::ScalePositive),
        "non-positive scale is a computation veto"
    );
}

#[test]
fn two_uses_two_dynamic_compound_settles_each_instance() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo r

spec bedragen
uses lemma std
data eur_usd_rate: number
data pack_in_kilogram: number
data money: measure
    -> unit eur: 1.00
    -> unit usd: eur_per_usd
data pack_mass: std.mass
    -> unit pack: pack_in_kilogram
data mass_price: measure
    -> unit eur_per_kg: eur/kilogram
    -> unit usd_per_ce: usd/pack
rule eur_per_usd:
    1 / eur_usd_rate

spec quote
uses a: bedragen
    -> with eur_usd_rate: 1.25
    -> with pack_in_kilogram: 0.5
uses b: bedragen
    -> with eur_usd_rate: 2
    -> with pack_in_kilogram: 0.25
rule left: 1 a.mass_price.usd_per_ce as a.mass_price.eur_per_kg
rule right: 1 b.mass_price.usd_per_ce as b.mass_price.eur_per_kg
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(("r", "quote"), "2026", "2026", data! {})
        .unwrap();
    // a: eur_per_usd = 0.8; ce = 0.5 → 0.8/0.5 = 1.6
    let left = response["left"]
        .amount_in("eur_per_kg")
        .expect("eur_per_kg");
    assert!(Value::Number(left) == Decimal::new(16, 1));
    // b: eur_per_usd = 0.5; ce = 0.25 → 0.5/0.25 = 2
    let right = response["right"]
        .amount_in("eur_per_kg")
        .expect("eur_per_kg");
    assert!(Value::Number(right) == Decimal::new(2, 0));
}

#[test]
fn minimum_in_dynamic_unit_loads() {
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(
        &mut engine,
        r#"
spec t
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
    -> minimum 0 gbp
"#,
    )
    .expect("plan");
}

#[test]
fn maximum_in_dynamic_unit_loads() {
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(
        &mut engine,
        r#"
spec t
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
    -> maximum 100 gbp
"#,
    )
    .expect("plan");
}

#[test]
fn suggest_in_dynamic_unit_loads() {
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(
        &mut engine,
        r#"
spec t
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
    -> suggest 0 gbp
"#,
    )
    .expect("plan");
}

#[test]
fn option_in_dynamic_unit_loads() {
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(
        &mut engine,
        r#"
spec t
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
    -> option 10 gbp
"#,
    )
    .expect("plan");
}

#[test]
fn option_in_dynamic_unit_on_data_slot_loads() {
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(
        &mut engine,
        r#"
spec t
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data amount: money
    -> option 10 gbp
"#,
    )
    .expect("plan");
}

#[test]
fn option_in_dynamic_unit_accepts_matching_gbp() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
    -> option 10 gbp
data amount: money
rule out: amount
"#,
        )
        .unwrap();
    let ok = engine
        .evaluate(
            "fx",
            "2026",
            "2026", data! {"rate":Decimal::new(86,2), "amount":Amount(Decimal::new(10,0).into(),"gbp".into())},
        )
        .unwrap();
    assert!(
        ok["out"].violations().is_empty(),
        "10 gbp must match option 10 gbp"
    );
    let bad = engine
        .evaluate(
            "fx",
            "2026",
            "2026", data! {"rate":Decimal::new(86,2), "amount":Amount(Decimal::new(5,0).into(),"gbp".into())},
        )
        .unwrap();
    let bad_rule = &bad["out"];
    assert!(
        !bad_rule.violations().is_empty(),
        "5 gbp must not match option 10 gbp"
    );
    assert_eq!(bad_rule.violations()[0].requirement, Requirement::Options);
}

#[test]
fn option_in_dynamic_unit_accepts_canonical_eur_equivalent() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
    -> option 10 gbp
data amount: money
rule out: amount
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            "fx",
            "2026",
            "2026", data! {"rate":Decimal::new(86,2), "amount":Amount(Decimal::new(86,1).into(),"eur".into())},
        )
        .unwrap();
    assert!(
        response["out"].violations().is_empty(),
        "8.6 eur must match option 10 gbp when rate is 0.86"
    );
}

#[test]
fn option_in_dynamic_unit_unbound_rate_is_missing_data() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
    -> option 10 gbp
data amount: money
rule out: amount
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            "fx",
            "2026",
            "2026",
            data! {"amount":Amount(Decimal::new(10,0).into(),"gbp".into())},
        )
        .unwrap();
    assert_missing_scale(&response, "out", "rate");
}

#[test]
fn child_cannot_change_inherited_scale() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec t
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data child: money
    -> unit gbp: 0.9
"#;
    let msg = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        msg.contains("gbp") && (msg.contains("already defined") || msg.contains("inherited")),
        "child overriding an inherited scale must name gbp, got: {msg}"
    );
}

#[test]
fn child_identical_scale_redeclare_is_allowed() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec t
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data child: money
    -> unit gbp: rate
rule total: 100 gbp
"#,
        )
        .unwrap();
    let response = engine
        .evaluate("t", "2026", "2026", data! {"rate":Decimal::new(86,2)})
        .unwrap();
    assert!(Value::Number(response["total"].amount_in("eur").expect("eur")) == Decimal::new(86, 0));
}

#[test]
fn cycle_through_local_rule_scale_is_planning_error() {
    let code = r#"
spec t
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
rule rate: 1 gbp as eur as number
rule total: 100 gbp
"#;
    let cycle = document::planning_cycle(code);
    assert_eq!(cycle.rules, ["rate"]);
    assert_eq!(
        &code[cycle.sites[0].start..cycle.sites[0].end],
        "-> unit gbp: rate"
    );
}

#[test]
fn ratio_unit_rejects_reference_scale() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec t
data rate: number
data pct: ratio
    -> unit percent: rate
"#;
    let msg = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert_eq!(
        msg,
        "source-1.lemma:46..67: a ratio unit needs a positive literal factor"
    );
}

// =============================================================================
// Evaluation: literals and defaults
// =============================================================================

#[test]
fn rule_literal_in_dynamic_unit_scales() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
rule total: 100 gbp
"#,
        )
        .unwrap();
    let response = engine
        .evaluate("fx", "2026", "2026", data! {"rate":Decimal::new(86,2)})
        .unwrap();
    // 100 gbp * 0.86 = 86 eur canonical.
    let eur = response["total"].amount_in("eur").expect("eur");
    assert!(Value::Number(eur) == Decimal::new(86, 0));
}

#[test]
fn convert_between_literal_and_dynamic_compound_units() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec amounts
uses lemma std
data gbp_rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: gbp_rate
data price_per_mass: measure
    -> unit eur_per_kg: eur/kilogram
    -> unit gbp_per_kg: gbp/kilogram
rule in_gbp: 2 eur_per_kg as gbp_per_kg
rule in_eur: 1 gbp_per_kg as eur_per_kg
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            "amounts",
            "2026",
            "2026",
            data! {"gbp_rate":Decimal::new(86,2)},
        )
        .unwrap();
    document::assert_amount(&response["in_gbp"], "gbp_per_kg", 100, 43);
    assert_eq!(
        response["in_gbp"].format(),
        Some("2.3255813953488372093023255814 gbp_per_kg")
    );
    let eur = response["in_eur"]
        .amount_in("eur_per_kg")
        .expect("eur_per_kg");
    assert!(Value::Number(eur) == Decimal::new(86, 2));
}

#[test]
fn milliscale_dynamic_compound_cancels_rate() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec amounts
uses lemma std
data gbp_rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: gbp_rate
data price_per_mass: measure
    -> unit eur_per_kg: eur/kilogram
    -> unit gbp_per_kg: gbp/kilogram
    -> unit milli_gbp_per_kg: 0.001 gbp/kilogram
rule tiny: 1000 milli_gbp_per_kg as gbp_per_kg
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            "amounts",
            "2026",
            "2026",
            data! {"gbp_rate":Decimal::new(86,2)},
        )
        .unwrap();
    let gbp = response["tiny"]
        .amount_in("gbp_per_kg")
        .expect("gbp_per_kg");
    assert!(Value::Number(gbp) == Decimal::new(1, 0));
}

#[test]
fn unbound_scale_on_dynamic_compound_is_missing_data() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec amounts
uses lemma std
data gbp_rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: gbp_rate
data price_per_mass: measure
    -> unit eur_per_kg: eur/kilogram
    -> unit gbp_per_kg: gbp/kilogram
rule x: 1 gbp_per_kg
"#,
        )
        .unwrap();
    let response = engine
        .evaluate("amounts", "2026", "2026", data! {})
        .unwrap();
    assert_missing_scale(&response, "x", "gbp_rate");
}

#[test]
fn zero_scale_on_dynamic_compound_vetoes() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec amounts
uses lemma std
data gbp_rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: gbp_rate
data price_per_mass: measure
    -> unit eur_per_kg: eur/kilogram
    -> unit gbp_per_kg: gbp/kilogram
rule x: 1 gbp_per_kg
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            "amounts",
            "2026",
            "2026",
            data! {"gbp_rate":Decimal::new(0,0)},
        )
        .unwrap();
    let r = &response["x"];
    assert!(!r.violations().is_empty(), "zero scale must veto");
    assert!(
        r.violations()
            .iter()
            .all(|v| v.requirement == Requirement::ScalePositive),
        "zero scale is a computation veto"
    );
}

#[test]
fn minimum_on_literal_sibling_enforces_with_dynamic_compounds() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec amounts
uses lemma std
data gbp_rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: gbp_rate
data price_per_mass: measure
    -> unit eur_per_kg: eur/kilogram
    -> unit gbp_per_kg: gbp/kilogram
    -> minimum 1.20 eur_per_kg
data price: price_per_mass
rule out: price
"#,
        )
        .unwrap();
    let response = engine.evaluate("amounts","2026","2026", data! {"gbp_rate":Decimal::new(86,2), "price":Amount(Decimal::new(1,0).into(),"eur_per_kg".into())}).unwrap();
    let r = &response["out"];
    assert!(!r.violations().is_empty(), "below minimum must veto");
    assert_eq!(r.violations()[0].requirement, Requirement::Minimum);
}

#[test]
fn minimum_in_dynamic_unit_enforces_once_rate_settled() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
    -> minimum 10 gbp
data amount: money
rule out: amount
"#,
        )
        .unwrap();
    let below = engine
        .evaluate(
            "fx",
            "2026",
            "2026", data! {"rate":Decimal::new(86,2), "amount":Amount(Decimal::new(5,0).into(),"gbp".into())},
        )
        .unwrap();
    let below_rule = &below["out"];
    assert!(
        !below_rule.violations().is_empty(),
        "5 gbp below minimum 10 gbp must veto"
    );
    let ok = engine
        .evaluate(
            "fx",
            "2026",
            "2026", data! {"rate":Decimal::new(86,2), "amount":Amount(Decimal::new(10,0).into(),"gbp".into())},
        )
        .unwrap();
    assert!(
        ok["out"].violations().is_empty(),
        "10 gbp at minimum must succeed"
    );
}

#[test]
fn range_literal_in_dynamic_unit_scales() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
rule band: 10 gbp ... 100 gbp
"#,
        )
        .unwrap();
    let response = engine
        .evaluate("fx", "2026", "2026", data! {"rate":Decimal::new(86,2)})
        .unwrap();
    let Some(Value::Range(range)) = response["band"].value() else {
        panic!("expected range")
    };
    let (Value::Amount(left, _), Value::Amount(right, _)) = range.into_pair() else {
        panic!("expected money endpoints")
    };
    assert!(Value::Number(left) == Decimal::new(86, 1));
    assert!(Value::Number(right) == Decimal::from(86));
}

#[test]
fn spec_default_in_dynamic_unit_scales() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data amount: 50 gbp
rule total: amount
"#,
        )
        .unwrap();
    let response = engine
        .evaluate("fx", "2026", "2026", data! {"rate":Decimal::new(86,2)})
        .unwrap();
    let eur = response["total"].amount_in("eur").expect("eur");
    assert!(Value::Number(eur) == Decimal::new(43, 0));
}

#[test]
fn with_binding_in_dynamic_unit_scales() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo fx_repo

spec priced
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data amount: money

spec fx
uses p: priced
    -> with amount: 50 gbp
rule total: p.amount
"#,
        )
        .unwrap();
    let plan = engine.plan(("fx_repo", "fx")).unwrap();
    let missing = plan.evaluate("2026", "2026", data! {}).unwrap();
    assert_eq!(missing["total"].violations()[0].path, "p.rate");
    let response = plan
        .evaluate("2026", "2026", data! {"p.rate": Decimal::new(86,2)})
        .unwrap();
    let eur = response["total"].amount_in("eur").expect("eur column");
    assert!(Value::Number(eur) == Decimal::from(43));
}

#[test]
fn request_input_in_dynamic_unit_scales() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data amount: money
rule total: amount
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            "fx",
            "2026",
            "2026", data! {"rate":Decimal::new(86,2), "amount":Amount(Decimal::new(50,0).into(),"gbp".into())},
        )
        .unwrap();
    let eur = response["total"].amount_in("eur").expect("eur");
    assert!(Value::Number(eur) == Decimal::new(43, 0));
}

// =============================================================================
// Evaluation: conversions
// =============================================================================

#[test]
fn as_dynamic_unit_scales() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
rule total: 100 eur as gbp
"#,
        )
        .unwrap();
    let response = engine
        .evaluate("fx", "2026", "2026", data! {"rate":Decimal::new(86,2)})
        .unwrap();
    document::assert_amount(&response["total"], "gbp", 5000, 43);
    assert_eq!(
        response["total"].format(),
        Some("116.2790697674418604651162790698 gbp")
    );
}

#[test]
fn as_number_with_dynamic_binding_unit_scales() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data amount: money
rule total: amount as gbp as number
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            "fx",
            "2026",
            "2026", data! {"rate":Decimal::new(86,2), "amount":Amount(Decimal::new(86,0).into(),"eur".into())},
        )
        .unwrap();
    assert_eq!(response["total"], 100);
}

#[test]
fn abs_works_with_dynamic_unit() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
rule total: abs(-50 gbp)
"#,
        )
        .unwrap();
    let response = engine
        .evaluate("fx", "2026", "2026", data! {"rate":Decimal::new(86,2)})
        .unwrap();
    let eur = response["total"].amount_in("eur").expect("eur");
    assert!(Value::Number(eur) == Decimal::new(43, 0));
}

// =============================================================================
// Evaluation: scale outcomes
// =============================================================================

#[test]
fn unbound_scale_gives_missing_data() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
rule total: 100 gbp
"#,
        )
        .unwrap();
    let response = engine.evaluate("fx", "2026", "2026", data! {}).unwrap();
    assert_missing_scale(&response, "total", "rate");
}

#[test]
fn vetoed_scale_propagates_veto() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx2
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data blocked: true
rule rate: 0.86 unless blocked then veto "rate unavailable"
rule total: 100 gbp
"#,
        )
        .unwrap();
    let response = engine.evaluate("fx2", "2026", "2026", data! {}).unwrap();
    let r = &response["total"];
    assert!(!r.violations().is_empty(), "vetoed scale must propagate");
    assert_eq!(
        r.violations()[0].message.as_deref(),
        Some("rate unavailable"),
        "veto reason from the scale rule must surface"
    );
}

#[test]
fn zero_scale_gives_computation_veto() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
rule total: 100 gbp
"#,
        )
        .unwrap();
    let response = engine
        .evaluate("fx", "2026", "2026", data! {"rate":Decimal::new(0,0)})
        .unwrap();
    let r = &response["total"];
    assert!(!r.violations().is_empty(), "zero scale must veto");
    assert!(
        r.violations()
            .iter()
            .all(|v| v.requirement == Requirement::ScalePositive),
        "zero scale is a computation veto, not missing data"
    );
    assert_eq!(r.violations()[0].path, "");
    assert!(r.value().is_none(), "zero scale must not yield a value");
}

#[test]
fn negative_scale_gives_computation_veto() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
rule total: 100 gbp
"#,
        )
        .unwrap();
    let response = engine
        .evaluate("fx", "2026", "2026", data! {"rate":Decimal::new(-5,1)})
        .unwrap();
    let r = &response["total"];
    assert!(!r.violations().is_empty(), "negative scale must veto");
    assert!(
        r.violations()
            .iter()
            .all(|v| v.requirement == Requirement::ScalePositive),
        "negative scale is a computation veto"
    );
    assert_eq!(r.violations()[0].path, "");
    assert!(r.value().is_none(), "negative scale must not yield a value");
}

// =============================================================================
// Response: per-column measure map
// =============================================================================

#[test]
fn flat_fee_omits_dynamic_column_when_scale_missing() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
rule flat_fee: 10 eur
"#,
        )
        .unwrap();
    let response = engine.evaluate("fx", "2026", "2026", data! {}).unwrap();
    let m = &response["flat_fee"];
    // eur is the binding unit and always present; gbp is dynamic and omitted when
    // its scale is missing (the rule's own value still succeeds).
    assert!(m.amount_in("eur").is_some(), "eur column must be present");
    assert!(
        m.amount_in("gbp").is_none(),
        "gbp column must be omitted when scale missing"
    );
}

#[test]
fn binding_unit_column_always_present() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
rule total: 100 gbp
"#,
        )
        .unwrap();
    let response = engine
        .evaluate("fx", "2026", "2026", data! {"rate":Decimal::new(86,2)})
        .unwrap();
    let m = &response["total"];
    assert!(
        m.amount_in("eur").is_some(),
        "eur (binding) column must be present"
    );
    assert!(
        m.amount_in("gbp").is_some(),
        "gbp column must be present when scale bound"
    );
}

// =============================================================================
// All-dynamic family
// =============================================================================

#[test]
fn all_dynamic_family_rule_vetoes_when_scale_missing() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit gbp: rate
    -> unit usd: rate
rule total: 100 gbp
"#,
        )
        .unwrap();
    let response = engine.evaluate("fx", "2026", "2026", data! {}).unwrap();
    assert_missing_scale(&response, "total", "rate");
}

#[test]
fn all_dynamic_family_rule_succeeds_when_scale_bound() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit gbp: rate
    -> unit usd: rate
rule total: 100 gbp
"#,
        )
        .unwrap();
    let response = engine
        .evaluate("fx", "2026", "2026", data! {"rate":Decimal::new(86,2)})
        .unwrap();
    let r = &response["total"];
    assert!(r.violations().is_empty(), "must succeed when scale bound");
    let m = &response["total"];
    assert!(
        Value::Number(m.amount_in("gbp").expect("gbp")) == Decimal::new(100, 0),
        "written gbp magnitude"
    );
    assert!(
        Value::Number(m.amount_in("usd").expect("usd")) == Decimal::new(100, 0),
        "same rate settles usd column"
    );
}

#[test]
fn all_dynamic_unused_first_unit_scale_does_not_veto_settled_value() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data usd_rate: number
data gbp_rate: number
data money: measure
    -> unit usd: usd_rate
    -> unit gbp: gbp_rate
rule total: 100 gbp
"#,
        )
        .unwrap();
    let response = engine
        .evaluate("fx", "2026", "2026", data! {"gbp_rate":Decimal::new(86,2)})
        .unwrap();
    let r = &response["total"];
    assert!(
        r.violations().is_empty(),
        "settled gbp value must not veto when unused first unit usd_rate is unbound, got {:?}",
        r.violations()
    );
    let m = &response["total"];
    assert!(m.amount_in("gbp").is_some(), "gbp column must be present");
    assert!(
        m.amount_in("usd").is_none(),
        "usd column must be omitted when usd_rate is unbound"
    );
    assert!(
        Value::Number(m.amount_in("gbp").expect("gbp")) == Decimal::new(100, 0),
        "written gbp magnitude stays until its own scale is used for other columns"
    );
}

#[test]
fn all_dynamic_family_cycle_is_planning_error() {
    let code = r#"
spec t
data money: measure
    -> unit gbp: rate
    -> unit usd: rate
rule rate: 1 gbp as gbp as number
rule total: 100 gbp
"#;
    let cycle = document::planning_cycle(code);
    assert_eq!(cycle.rules, ["rate"]);
    assert_eq!(
        &code[cycle.sites[0].start..cycle.sites[0].end],
        "-> unit gbp: rate"
    );
}

// =============================================================================
// uses-qualified scale
// =============================================================================

#[test]
fn uses_qualified_scale_resolves() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo fx_repo

spec rate_src
data rate: number

spec consumer
uses rs: rate_src
data money: measure
    -> unit eur: 1
    -> unit gbp: rs.rate
rule total: 100 gbp
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            ("fx_repo", "consumer"),
            "2026",
            "2026",
            data! {"rs.rate":Decimal::new(86,2)},
        )
        .unwrap();
    let eur = response["total"].amount_in("eur").expect("eur");
    assert!(Value::Number(eur) == Decimal::new(86, 0));
}

#[test]
fn two_aliases_with_different_scales_conflict() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
repo r

spec rates_a
data rate: number

spec rates_b
data rate: number

spec t
uses a: rates_a
uses b: rates_b
data money: measure
    -> unit eur: 1
    -> unit gbp: a.rate
data money_b: money
    -> unit gbp: b.rate
"#;
    let msg = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert_eq!(
        msg,
        "source-1.lemma:199..218: cannot redefine inherited unit gbp"
    );
}

#[test]
fn cycle_through_uses_binding_is_planning_error() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
repo r

spec inner
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data rate: number
rule out: 100 gbp

spec t
uses i: inner
    -> with rate: out
rule out: i.out as number
"#;
    let msg = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        msg.contains("Circular dependency") && msg.contains("out") && msg.contains("i.out"),
        "cycle through a uses binding must name out and i.out, got: {msg}"
    );
}

#[test]
fn conversion_narration_names_the_scale_reference() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
rule total: 100 eur as gbp
"#,
        )
        .unwrap();
    let answer = engine
        .evaluate("fx", "2026", "2026", data! {"rate":Decimal::new(86,2)})
        .unwrap();
    let explanation = answer["total"].explain().to_string();
    assert!(
        explanation
            .lines()
            .any(|line| line.ends_with("1 gbp is 0.86 eur (rate)")),
        "{explanation}"
    );
}

#[test]
fn as_unit_then_as_number_with_dynamic_unit() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit gbp: rate
data amount: money
rule total: amount as gbp as number
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            "fx",
            "2026",
            "2026", data! {"rate":Decimal::new(86,2), "amount":Amount(Decimal::new(100,0).into(),"gbp".into())},
        )
        .unwrap();
    assert_eq!(response["total"], 100);
}

#[test]
fn as_number_without_unit_on_dynamic_measure_is_planning_error() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec fx
data rate: number
data money: measure
    -> unit gbp: rate
data amount: money
rule total: amount as number
"#;
    let msg = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        msg.contains("as number") && msg.contains("without a unit"),
        "bare as number on a measure must require an explicit unit, got: {msg}"
    );
}

#[test]
fn step_rounding_with_dynamic_unit_step() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
rule total: 100 eur -> round 1 gbp
"#,
        )
        .unwrap();
    let response = engine
        .evaluate("fx", "2026", "2026", data! {"rate":Decimal::new(86,2)})
        .unwrap();
    let gbp = response["total"].amount_in("gbp").expect("gbp");
    assert!(Value::Number(gbp) == Decimal::new(116, 0));
}

#[test]
fn data_reference_chain_settles_unscaled_source() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo r

spec src
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data amount: 100 gbp

spec fx
uses s: src
rule total: s.amount
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            ("r", "fx"),
            "2026",
            "2026",
            data! {"s.rate":Decimal::new(86,2)},
        )
        .unwrap();
    let eur = response["total"].amount_in("eur").expect("eur");
    assert!(Value::Number(eur) == Decimal::new(86, 0));
}

#[test]
fn spec_written_list_rows_in_dynamic_unit_scale() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data items: money list
    -> with 50 gbp, 50 gbp
rule total: items -> sum
"#,
        )
        .unwrap();
    let response = engine
        .evaluate("fx", "2026", "2026", data! {"rate":Decimal::new(86,2)})
        .unwrap();
    let eur = response["total"].amount_in("eur").expect("eur");
    assert!(Value::Number(eur) == Decimal::new(86, 0));
}

#[test]
fn request_range_in_dynamic_unit_scales() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data band: money range
rule width: upper(band) - lower(band)
"#,
        )
        .unwrap();
    let response = engine.evaluate("fx","2026","2026", data! {"rate":Decimal::new(86,2), "band":InputValue::Range(Box::new((Amount(Decimal::new(10,0).into(),"gbp".into()),Amount(Decimal::new(100,0).into(),"gbp".into()))))}).unwrap();
    let eur = response["width"].amount_in("eur").expect("eur");
    assert!(Value::Number(eur) == Decimal::new(774, 1));
}

#[test]
fn request_list_rows_in_dynamic_unit_scales() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data items: money list
rule total: items -> sum
"#,
        )
        .unwrap();
    let mut request = data! {"rate":Decimal::new(86,2)};
    request.insert(
        "items",
        List(vec![
            Amount(Decimal::new(50, 0).into(), "gbp".into()),
            Amount(Decimal::new(50, 0).into(), "gbp".into()),
        ]),
    );
    let response = engine.evaluate("fx", "2026", "2026", request).unwrap();
    let eur = response["total"].amount_in("eur").expect("eur");
    assert!(Value::Number(eur) == Decimal::new(86, 0));
}

#[test]
fn settle_scalar_range_and_list_unscaled_values() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data amount: money
data band: money range
data items: money list
rule scalar: amount
rule span: upper(band) - lower(band)
rule total: items -> sum
"#,
        )
        .unwrap();
    let mut request = data! {"rate":Decimal::new(86,2), "amount":Amount(Decimal::new(100,0).into(),"gbp".into()), "band":InputValue::Range(Box::new((Amount(Decimal::new(10,0).into(),"gbp".into()),Amount(Decimal::new(100,0).into(),"gbp".into()))))};
    request.insert(
        "items",
        List(vec![
            Amount(Decimal::new(50, 0).into(), "gbp".into()),
            Amount(Decimal::new(50, 0).into(), "gbp".into()),
        ]),
    );
    let response = engine.evaluate("fx", "2026", "2026", request).unwrap();
    assert!(
        Value::Number(response["scalar"].amount_in("eur").expect("eur")) == Decimal::new(86, 0)
    );
    assert!(Value::Number(response["span"].amount_in("eur").expect("eur")) == Decimal::new(774, 1));
    assert!(Value::Number(response["total"].amount_in("eur").expect("eur")) == Decimal::new(86, 0));
}

#[test]
fn qualified_compound_unit_without_numeric_prefix_stays_compound() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec t
uses lemma std
data pay: measure
    -> unit my_hour: std.duration.hour
"#;
    let msg = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        msg.contains("cannot use a single unit from another measure")
            && msg.contains("hour")
            && msg.contains("duration"),
        "qualified unit path must stay a compound unit, got: {msg}"
    );
    assert!(
        !msg.contains("nested uses hops"),
        "must not treat std.duration.hour as a scale reference, got: {msg}"
    );
}

#[test]
fn options_checked_data_in_dynamic_family() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data amount: money
    -> option 10 eur
    -> option 20 eur
rule total: amount
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            "fx",
            "2026",
            "2026", data! {"rate":Decimal::new(86,2), "amount":Amount(Decimal::new(10,0).into(),"eur".into())},
        )
        .unwrap();
    let eur = response["total"].amount_in("eur").expect("eur");
    assert!(Value::Number(eur) == Decimal::new(10, 0));
}

#[test]
fn needed_by_rules_names_the_scale_input() {
    let a = document::evaluate(
        r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
rule total: 100 gbp
"#,
        "fx",
    );
    assert_missing_scale(&a, "total", "rate");
}

// Uses-qualified dynamic scales must already be in static Show.data (not only after
// a unit is chosen). Bound `with` scales must not be re-prompted.
#[test]
fn show_lists_unbound_uses_qualified_fx_scales_statically() {
    let engine = document::load_ok(
        r#"
repo r

spec fx
uses lemma std
data usd_rate: number
  -> minimum 0
data gbp_rate: number
  -> minimum 0
data money: measure
  -> unit eur: 1.00
  -> unit usd: usd_rate
  -> unit gbp: gbp_factor
  -> minimum 0 eur
data price_per_mass: measure
  -> unit eur_per_kg: eur/kilogram
  -> unit usd_per_kg: usd/kilogram
  -> unit gbp_per_kg: gbp/kilogram
  -> minimum 0 eur_per_kg
rule gbp_factor: 1 / gbp_rate

spec priced
uses fx
  -> with usd_rate: usd_rate
data usd_rate: number
  -> minimum 0
data price: fx.price_per_mass
rule total: price
"#,
    );
    let plan = engine.plan(("r", "priced")).unwrap();
    let lemma_engine::parsing::DataValue::Import { bindings, .. } =
        &plan.show("2026").unwrap().declaration.data[0].value
    else {
        panic!("expected import")
    };
    assert_eq!(bindings.len(), 1);
    assert_eq!(bindings[0].path.name, "usd_rate");
    let missing = plan
        .evaluate("2026", "2026", data! {"price":"2 gbp_per_kg"})
        .unwrap();
    assert_missing_scale(&missing, "total", "fx.gbp_rate");
    let ok=plan.evaluate("2026", "2026", data!{"price":"2 gbp_per_kg","fx.gbp_rate":Decimal::new(86,2),"usd_rate":Decimal::new(92,2)}).unwrap();
    document::assert_amount(&ok["total"], "gbp_per_kg", 2, 1);
}

#[test]
fn show_omits_with_bound_gbp_fx_but_still_settles() {
    let engine = document::load_ok(
        r#"
repo r

spec fx
uses lemma std
data gbp_rate: number
  -> minimum 0
data money: measure
  -> unit eur: 1.00
  -> unit gbp: gbp_factor
  -> minimum 0 eur
rule gbp_factor: 1 / gbp_rate

spec quote
uses fx
  -> with gbp_rate: 0.86
data fee: fx.money
rule total: fee
"#,
    );
    let plan = engine.plan(("r", "quote")).unwrap();
    let lemma_engine::parsing::DataValue::Import { bindings, .. } =
        &plan.show("2026").unwrap().declaration.data[0].value
    else {
        panic!("expected import")
    };
    assert_eq!(bindings.len(), 1);
    assert_eq!(bindings[0].path.name, "gbp_rate");
    let a = plan
        .evaluate("2026", "2026", data! {"fee":"10 eur"})
        .unwrap();
    document::assert_amount(&a["total"], "eur", 10, 1);
}

#[test]
fn show_includes_uses_qualified_data_scale_of_imported_amount() {
    let engine = document::load_ok(
        r#"
spec priced
uses lemma std
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data amount: money

spec consumer
uses p: priced
rule out: p.amount
"#,
    );
    let plan = engine.plan("consumer").unwrap();
    let lemma_engine::parsing::DataValue::Import { bindings, .. } =
        &plan.show("2026").unwrap().declaration.data[0].value
    else {
        panic!("expected import")
    };
    assert!(bindings.is_empty());
    let a = plan
        .evaluate("2026", "2026", data! {"p.amount":"1 gbp"})
        .unwrap();
    assert_missing_scale(&a, "out", "p.rate");
}

#[test]
fn show_prefill_of_unscaled_spec_value_keeps_written_magnitude() {
    let plan = document::load_ok(
        r#"
spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data amount: 100 gbp
rule total: amount
"#,
    )
    .plan("fx")
    .unwrap();
    assert_eq!(
        lemma_engine::parsing::AsLemmaSource(&plan.show("2026").unwrap().declaration.data[2].value)
            .to_string(),
        "100 gbp"
    );
}
const RULE_SCALE_UNUSED: &str = r#"
spec fx
data blocked: boolean
data money: measure
    -> unit eur: 1
    -> unit gbp: gbp_rate
data amount: money
rule gbp_rate: 0.5 unless blocked then veto "no rate"
rule total: amount
"#;
#[test]
fn explain_unused_rule_scale_reads_settled_scale() {
    let mut engine = Engine::new();
    engine.load(RULE_SCALE_UNUSED).unwrap();
    let answer = engine
        .evaluate(
            "fx",
            "2026",
            "2026",
            data! {"blocked":false,"amount":Amount(10.into(),"eur".into())},
        )
        .unwrap();
    let total = &answer["total"];
    assert!(total.violations().is_empty());
    assert!(Value::Number(total.amount_in("eur").unwrap()) == Decimal::TEN);
    assert!(
        Value::Number(total.amount_in("gbp").expect("unused settled gbp scale"))
            == Decimal::from(20)
    );
    assert_eq!(total.explain().root().unwrap().format(), Some("10 eur"));
    assert_eq!(
        total.explain().to_string().lines().next(),
        Some("total: 10 eur")
    );
}

#[test]
fn explain_vetoed_unused_rule_scale_omits_its_column() {
    let mut engine = Engine::new();
    engine.load(RULE_SCALE_UNUSED).unwrap();
    let answer = engine
        .evaluate(
            "fx",
            "2026",
            "2026",
            data! {"blocked":true,"amount":Amount(10.into(),"eur".into())},
        )
        .unwrap();
    let total = &answer["total"];
    assert!(total.violations().is_empty());
    assert!(Value::Number(total.amount_in("eur").unwrap()) == Decimal::TEN);
    assert!(total.amount_in("gbp").is_none());
    assert_eq!(total.explain().root().unwrap().format(), Some("10 eur"));
    assert_eq!(
        total.explain().to_string().lines().next(),
        Some("total: 10 eur")
    );
}

#[test]
fn explain_import_binding_in_dynamic_unit() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo fx_repo

spec config
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data price: money
rule price_eur: price

spec fx
uses c: config
    -> with price: 5 gbp, rate: 0.86
rule total: c.price
rule converted: c.price_eur
"#,
        )
        .unwrap();
    let answer = engine
        .evaluate(("fx_repo", "fx"), "2026", "2026", data! {})
        .unwrap();
    for name in ["total", "converted"] {
        let result = &answer[name];
        assert!(Value::Number(result.amount_in("eur").unwrap()) == Decimal::new(43, 1));
        assert!(Value::Number(result.amount_in("gbp").unwrap()) == Decimal::from(5));
        document::assert_amount(result, "gbp", 5, 1);
        assert_eq!(result.format(), Some("5 gbp"));
        assert_eq!(result.explain().root().unwrap().format(), Some("5 gbp"));
    }
    assert_eq!(
        answer["total"].explain().to_string().lines().next(),
        Some("total: 5 gbp")
    );
}

// Shared FX import: money with a dynamic data scale and a dynamic rule scale.
// A consumer that holds `fx.money` slots must plan without panic.
#[test]
fn uses_fx_money_with_data_and_rule_scales_loads() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo r

spec fx
uses lemma std
data usd_rate: number
  -> minimum 0
data gbp_rate: number
  -> minimum 0
data money: measure
  -> unit eur: 1.00
  -> unit usd: usd_rate
  -> unit gbp: gbp_factor
  -> minimum 0 eur
data price_per_mass: measure
  -> unit eur_per_kg: eur/kilogram
  -> unit usd_per_kg: usd/kilogram
  -> unit gbp_per_kg: gbp/kilogram
  -> minimum 0 eur_per_kg
rule gbp_factor: 1 / gbp_rate

spec quote
uses fx
  -> with gbp_rate: 0.86
data fee: fx.money
rule total: fee
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            ("r", "quote"),
            "2026",
            "2026", data! {"fee":Amount(Decimal::new(10,0).into(),"eur".into()), "fx.usd_rate":Decimal::new(92,2)},
        )
        .unwrap();
    let m = &response["total"];
    assert!(Value::Number(m.amount_in("eur").expect("eur")) == Decimal::new(10, 0));
}

// Parent lists a child that `uses` dynamic FX; parent sums a child money rule.
// Parent must not force the child's import FX scale as a SpecMember of itself.
#[test]
fn parent_sum_of_child_list_that_uses_dynamic_fx_loads() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo r

spec fx
data usd_rate: number
  -> minimum 0
data money: measure
  -> unit eur: 1.00
  -> unit usd: usd_rate
  -> minimum 0 eur

spec line
uses fx
data amount: fx.money
rule line_total: amount

spec order
uses line
data lines: line list
  -> with amount: 10 eur
rule total: lines -> sum line_total
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            ("r", "order"),
            "2026",
            "2026",
            data! {"lines.1.fx.usd_rate":Decimal::new(5,1)},
        )
        .unwrap();
    let m = &response["total"];
    assert!(Value::Number(m.amount_in("eur").expect("eur")) == Decimal::new(10, 0));
    assert!(
        Value::Number(m.amount_in("usd").expect("usd")) == Decimal::new(20, 0),
        "row fx rate 0.5 converts 10 eur to 20 usd"
    );
}

// Consumer and a nested list element both `uses` the same dynamic-FX spec.
// List nesting must not register the element's import FX scale as a SpecMember
// on the list name.
#[test]
fn nested_list_and_consumer_both_use_same_dynamic_fx_spec() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo r

spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit usd: rate

spec piece
uses fx
    -> with rate: 0.5
data amount: fx.money

spec assembly
uses fx
    -> with rate: 0.92
uses piece
data items: piece list
    -> with amount: 10 eur
rule read: (items -> first).amount
rule local: 10 fx.usd
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(("r", "assembly"), "2026", "2026", data! {})
        .unwrap();
    let read = &response["read"];
    assert!(Value::Number(read.amount_in("eur").expect("eur")) == Decimal::new(10, 0));
    assert!(
        Value::Number(read.amount_in("usd").expect("usd")) == Decimal::new(20, 0),
        "row amount's usd column uses the nested piece's fx rate 0.5 (10 eur / 0.5)"
    );
    let local = &response["local"];
    assert!(
        Value::Number(local.amount_in("eur").expect("eur")) == Decimal::new(92, 1),
        "assembly's own usd uses assembly's fx rate 0.92"
    );
    assert!(Value::Number(local.amount_in("usd").expect("usd")) == Decimal::new(10, 0));
}

#[test]
fn explain_list_rows_with_per_row_scale() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo fx_repo

spec line
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data amount: money
rule in_eur: amount

spec order
uses line
data lines: line list
    -> with rate: 0.86, amount: 100 gbp
    -> with rate: 0.5, amount: 100 gbp
rule total: lines -> sum in_eur
rule first_line: (lines -> first).in_eur
rule first_amount: (lines -> first).amount
rule cheap: lines -> where(amount < 60 eur) -> count
rule cheap_by_rule: lines -> where(in_eur < 60 eur) -> count
rule above_ninety: lines -> where(amount > 90 gbp) -> count
"#,
        )
        .unwrap();
    let answer = engine
        .evaluate(("fx_repo", "order"), "2026", "2026", data! {})
        .unwrap();
    let total = &answer["total"];
    assert!(
        Value::Number(total.amount_in("eur").expect("sum in the common eur unit"))
            == Decimal::from(136)
    );
    assert!(total.amount_in("gbp").is_none());
    for name in ["first_line", "first_amount"] {
        let result = &answer[name];
        assert!(Value::Number(result.amount_in("eur").unwrap()) == Decimal::from(86));
        assert!(Value::Number(result.amount_in("gbp").unwrap()) == Decimal::from(100));
        document::assert_amount(result, "gbp", 100, 1);
        assert_eq!(result.format(), Some("100 gbp"));
    }
    for name in ["cheap", "cheap_by_rule"] {
        assert_eq!(answer[name], 1);
        let explanation = answer[name].explain().to_string();
        assert!(
            explanation
                .lines()
                .any(|line| line.ends_with("2. amount: 100 gbp")),
            "{explanation}"
        );
    }
    assert_eq!(answer["above_ninety"], 2);
}

#[test]
fn scale_rule_reading_its_own_family_with_no_cycle() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec t
data money: measure
    -> unit eur: 1
    -> unit gbp: gbp_rate
data eur_quote: money
rule gbp_rate: eur_quote / 1 eur
rule total: 100 gbp
"#;
    engine.load(code).unwrap();
    let a = engine
        .evaluate("t", "2026", "2026", data! {"eur_quote":"2 eur"})
        .unwrap();
    assert!(Value::Number(a["total"].amount_in("eur").unwrap()) == Decimal::from(200));
}

#[test]
fn dynamic_unit_literal_settles_with_uses_scale() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo r

spec priced
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate

spec fx
uses p: priced
    -> with rate: 0.86
rule total: 10 gbp
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(("r", "fx"), "2026", "2026", data! {})
        .unwrap();
    let m = &response["total"];
    assert!(
        Value::Number(m.amount_in("eur").expect("eur")) == Decimal::new(86, 1),
        "10 gbp settles with p.rate"
    );
    assert!(Value::Number(m.amount_in("gbp").expect("gbp")) == Decimal::new(10, 0));
    let value = &response["total"];
    assert_eq!(value.format(), Some("10 gbp"));
}

#[test]
fn dynamic_unit_conversion_settles_with_uses_scale() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo r

spec priced
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data amount: money

spec fx
uses p: priced
    -> with amount: 10 eur, rate: 0.86
rule total: p.amount as gbp
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(("r", "fx"), "2026", "2026", data! {})
        .unwrap();
    let m = &response["total"];
    assert!(Value::Number(m.amount_in("eur").expect("eur")) == Decimal::new(10, 0));
    document::assert_amount(m, "gbp", 500, 43);
    let value = &response["total"];
    assert_eq!(value.amount().map(|(unit, _)| unit), Some("gbp"));
    assert_eq!(
        value.format(),
        Some("11.627906976744186046511627907 gbp"),
        "the conversion target displays in gbp with the instance's factor"
    );
}

#[test]
fn configured_row_cannot_resupply_a_sealed_rate() {
    let code = r#"
repo r

spec priced
data rate: number
data money: measure
    -> unit gbp: rate
    -> unit usd: rate
data amount: money
rule doubled: amount * 2

spec fx
uses p: priced
    -> with amount: 5 gbp, rate: 0.86
data lines: p list
    -> with amount: 5 gbp, rate: 0.86
rule total: p.amount
rule twice: p.doubled
rule big: p.amount > p.doubled
rule first_amount: (lines -> first).amount
rule line_count: lines -> count
"#;
    let mut engine = Engine::new();
    engine.load(code).unwrap();
    let error = engine
        .plan(("r", "fx"))
        .map(drop)
        .expect_err("both fields are already bound");
    let lemma_engine::Error::Multiple(errors) = error else {
        panic!("expected both row assignments to be rejected: {error:?}")
    };
    assert_eq!(errors.len(), 2);
    for (error, field) in errors.iter().zip(["amount", "rate"]) {
        let lemma_engine::Error::Source { at, message } = error else {
            panic!("expected a row assignment diagnostic: {error:?}")
        };
        assert!(code[at.start..at.end].contains(field), "{at:?}");
        assert_eq!(message, &format!("expected an open row field {field}"));
    }
}

#[test]
fn all_dynamic_value_settles_with_uses_scale() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo r

spec priced
data rate: number
data money: measure
    -> unit gbp: rate
    -> unit usd: rate
data amount: money
rule doubled: amount * 2

spec fx
uses p: priced
    -> with amount: 5 gbp, rate: 0.86
rule total: p.amount
rule twice: p.doubled
rule big: p.amount > p.doubled
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(("r", "fx"), "2026", "2026", data! {})
        .unwrap();
    document::assert_amount(&response["total"], "gbp", 5, 1);
    assert!(Value::Number(response["total"].amount_in("usd").unwrap()) == Decimal::from(5));
    assert_eq!(response["total"].format(), Some("5 gbp"));
    let m = &response["twice"];
    assert!(Value::Number(m.amount_in("gbp").expect("gbp")) == Decimal::new(10, 0));
    assert!(Value::Number(m.amount_in("usd").expect("usd")) == Decimal::new(10, 0));
    assert_eq!(response["twice"].format(), Some("10 gbp"));
    assert!(matches!(
        response["big"].value(),
        Some(Value::Boolean(false))
    ));
}

#[test]
fn all_dynamic_row_uses_its_own_rate() {
    let code = r#"
repo r

spec priced
data rate: number
data money: measure
    -> unit gbp: rate
    -> unit usd: rate
data amount: money
rule doubled: amount * 2

spec fx
data lines: priced list
    -> with amount: 5 gbp, rate: 0.86
rule first_amount: (lines -> first).amount
rule line_count: lines -> count
"#;
    let response = document::load_ok(code)
        .evaluate(("r", "fx"), "2026", "2026", data! {})
        .unwrap();
    let m = &response["first_amount"];
    document::assert_amount(m, "gbp", 5, 1);
    assert!(Value::Number(m.amount_in("usd").unwrap()) == Decimal::from(5));
    assert_eq!(m.format(), Some("5 gbp"));
    assert_eq!(response["line_count"], 1);
}

#[test]
fn two_uses_qualified_dynamic_units_use_each_instance_scale() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo r

spec priced
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate

spec fx
uses a: priced
    -> with rate: 0.80
uses b: priced
    -> with rate: 0.90
rule left: 10 a.money.gbp
rule right: 10 b.money.gbp
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(("r", "fx"), "2026", "2026", data! {})
        .unwrap();
    let left = &response["left"];
    assert!(
        Value::Number(left.amount_in("eur").expect("eur")) == Decimal::new(8, 0),
        "left settles with a.rate"
    );
    assert!(Value::Number(left.amount_in("gbp").expect("gbp")) == Decimal::new(10, 0));
    let right = &response["right"];
    assert!(
        Value::Number(right.amount_in("eur").expect("eur")) == Decimal::new(9, 0),
        "right settles with b.rate"
    );
    assert!(Value::Number(right.amount_in("gbp").expect("gbp")) == Decimal::new(10, 0));
}

#[test]
fn two_uses_bare_dynamic_unit_stays_qualify_error() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
repo r

spec priced
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate

spec fx
uses a: priced
    -> with rate: 0.80
uses b: priced
    -> with rate: 0.90
rule total: 10 gbp
"#;
    let msg = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert_eq!(
        msg,
        "source-1.lemma:197..203: ambiguous unit gbp, use a.money.gbp or b.money.gbp"
    );
}

#[test]
fn nested_uses_compound_dynamic_unit_settles_through_alias() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo r

spec amounts
uses lemma std
data gbp_rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: gbp_rate
data price_per_mass: measure
    -> unit eur_per_kg: eur/kilogram
    -> unit gbp_per_kg: gbp/kilogram

spec offer
uses amounts
    -> with gbp_rate: gbp_rate
data gbp_rate: number
data price: amounts.price_per_mass

spec quote
uses off_1: offer
    -> with gbp_rate: 0.86, price: 6.28488 eur_per_kg
rule matches: off_1.price is 7.308 off_1.amounts.gbp_per_kg
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(("r", "quote"), "2026", "2026", data! {})
        .unwrap();
    assert!(matches!(
        response["matches"].value(),
        Some(Value::Boolean(true))
    ));
}
const ALL_DYNAMIC_EMPTY_SUM: &str = r#"
spec fx
data rate: number
data money: measure
    -> unit gbp: rate
    -> unit usd: rate
data items: money list
rule total: items -> sum
"#;

#[test]
fn all_dynamic_empty_sum_with_scale() {
    let mut engine = Engine::new();
    engine.load(ALL_DYNAMIC_EMPTY_SUM).unwrap();
    let answer = engine
        .evaluate(
            "fx",
            "2026",
            "2026",
            data! {"rate":Decimal::new(86,2),"items":List(Vec::new())},
        )
        .unwrap();
    let total = &answer["total"];
    for name in ["gbp", "usd"] {
        assert!(Value::Number(total.amount_in(name).unwrap()) == Decimal::ZERO);
    }
    assert_eq!(total.explain().root().unwrap().format(), Some("0 gbp"));
    assert_eq!(
        total.explain().to_string().lines().next(),
        Some("total: 0 gbp")
    );
}

#[test]
fn all_dynamic_empty_sum_without_scale_is_zero() {
    let mut engine = Engine::new();
    engine.load(ALL_DYNAMIC_EMPTY_SUM).unwrap();
    let response = engine
        .evaluate("fx", "2026", "2026", data! {"items":List(vec![])})
        .unwrap();
    let Some(Value::Amount(n, _)) = response["total"].value() else {
        panic!("expected empty sum")
    };
    assert!(Value::Number(n) == Decimal::ZERO);
    assert!(response["total"].needed().is_empty());
}

// =============================================================================
// Unbound dynamic scale: every consumer path → missing data (named key, no value)
// =============================================================================

#[test]
fn unbound_scale_on_uses_imported_money_must_not_add_as_eur() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec amounts
uses lemma std
data gbp_rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: gbp_rate

spec left_side
uses amounts
data amount: amounts.money
rule out: amount

spec right_side
uses amounts
data amount: amounts.money
rule out: amount

spec bundle
uses l: left_side
uses r: right_side
rule total: l.out + r.out
"#,
        )
        .unwrap();
    let response = engine.evaluate("bundle","2026","2026", data! {"l.amount":Amount(Decimal::new(1,0).into(),"gbp".into()), "r.amount":Amount(Decimal::new(2,0).into(),"gbp".into())}).unwrap();
    assert_missing_scale(&response, "total", "l.amounts.gbp_rate");
}

#[test]
fn unbound_scale_cast_as_literal_unit_must_be_missing_data_not_panic() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec amounts
uses lemma std
data gbp_rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: gbp_rate
data amount: money
rule in_eur: amount as eur
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            "amounts",
            "2026",
            "2026",
            data! {"amount":Amount(Decimal::new(12,1).into(),"gbp".into())},
        )
        .unwrap();
    assert_missing_scale(&response, "in_eur", "gbp_rate");
}

#[test]
fn unbound_scale_same_spec_arithmetic_is_missing_data() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
uses lemma std
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data a: money
data b: money
rule added: a + b
rule diff: a - b
rule twice: a * 2
rule half: a / 2
"#,
        )
        .unwrap();
    let response = engine.evaluate("fx","2026","2026", data! {"a":Amount(Decimal::new(1,0).into(),"gbp".into()), "b":Amount(Decimal::new(2,0).into(),"gbp".into())}).unwrap();
    for name in ["added", "diff", "twice", "half"] {
        assert_missing_scale(&response, name, "rate");
    }
}

#[test]
fn unbound_scale_cast_family_is_missing_data() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
uses lemma std
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data amount: money
rule as_eur: amount as eur
rule as_gbp: amount as gbp
rule as_num: amount as gbp as number
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            "fx",
            "2026",
            "2026",
            data! {"amount":Amount(Decimal::new(12,1).into(),"gbp".into())},
        )
        .unwrap();
    for name in ["as_eur", "as_gbp", "as_num"] {
        assert_missing_scale(&response, name, "rate");
    }
}

#[test]
fn unbound_scale_compound_cast_as_literal_unit_is_missing_data() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec amounts
uses lemma std
data gbp_rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: gbp_rate
data price_per_mass: measure
  -> unit eur_per_kg: eur/kilogram
  -> unit gbp_per_kg: gbp/kilogram
data price: price_per_mass
rule in_eur: price as eur_per_kg
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            "amounts",
            "2026",
            "2026",
            data! {"price":Amount(Decimal::new(1,0).into(),"gbp_per_kg".into())},
        )
        .unwrap();
    assert_missing_scale(&response, "in_eur", "gbp_rate");
}

#[test]
fn unbound_scale_uses_read_without_arithmetic_is_missing_data() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec priced
uses lemma std
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data amount: money

spec consumer
uses p: priced
rule out: p.amount
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            "consumer",
            "2026",
            "2026",
            data! {"p.amount":Amount(Decimal::new(1,0).into(),"gbp".into())},
        )
        .unwrap();
    assert_missing_scale(&response, "out", "p.rate");
}

#[test]
fn unbound_scale_data_reference_chain_is_missing_data() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo r

spec src
uses lemma std
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data amount: 100 gbp

spec fx
uses s: src
rule total: s.amount
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(("r", "fx"), "2026", "2026", data! {})
        .unwrap();
    assert_missing_scale(&response, "total", "s.rate");
}

#[test]
fn unbound_scale_comparison_is_missing_data() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
uses lemma std
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data amount: money
rule cmp: amount > 1 eur
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            "fx",
            "2026",
            "2026",
            data! {"amount":Amount(Decimal::new(1,0).into(),"gbp".into())},
        )
        .unwrap();
    assert_missing_scale(&response, "cmp", "rate");
}

#[test]
fn maximum_in_dynamic_unit_enforces_once_rate_settled() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
uses lemma std
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
  -> maximum 100 gbp
data amount: money
rule out: amount
"#,
        )
        .unwrap();
    let over = engine
        .evaluate(
            "fx",
            "2026",
            "2026", data! {"rate":Decimal::new(86,2), "amount":Amount(Decimal::new(200,0).into(),"gbp".into())},
        )
        .unwrap();
    let r = &over["out"];
    assert!(
        !r.violations().is_empty(),
        "amount above maximum 100 gbp must veto"
    );
    assert!(
        r.violations()
            .iter()
            .all(|v| v.requirement != Requirement::Present),
        "maximum breach is not missing data"
    );

    let ok = engine
        .evaluate(
            "fx",
            "2026",
            "2026", data! {"rate":Decimal::new(86,2), "amount":Amount(Decimal::new(50,0).into(),"gbp".into())},
        )
        .unwrap();
    let eur = ok["out"].amount_in("eur").expect("eur");
    assert!(Value::Number(eur) == Decimal::new(43, 0));
}

#[test]
fn unbound_scale_with_maximum_in_dynamic_unit_is_missing_data() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
uses lemma std
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
  -> maximum 100 gbp
data amount: money
rule out: amount
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            "fx",
            "2026",
            "2026",
            data! {"amount":Amount(Decimal::new(50,0).into(),"gbp".into())},
        )
        .unwrap();
    assert_missing_scale(&response, "out", "rate");
}

#[test]
fn unbound_scale_with_minimum_in_dynamic_unit_is_missing_data() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
uses lemma std
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
  -> minimum 10 gbp
data amount: money
rule out: amount
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            "fx",
            "2026",
            "2026",
            data! {"amount":Amount(Decimal::new(50,0).into(),"gbp".into())},
        )
        .unwrap();
    assert_missing_scale(&response, "out", "rate");
}

#[test]
fn unbound_scale_abs_is_missing_data() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
uses lemma std
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
rule total: abs(-50 gbp)
"#,
        )
        .unwrap();
    let response = engine.evaluate("fx", "2026", "2026", data! {}).unwrap();
    assert_missing_scale(&response, "total", "rate");
}

#[test]
fn unbound_scale_step_rounding_is_missing_data() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
uses lemma std
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
rule total: 100 eur -> round 1 gbp
"#,
        )
        .unwrap();
    let response = engine.evaluate("fx", "2026", "2026", data! {}).unwrap();
    assert_missing_scale(&response, "total", "rate");
}

#[test]
fn unbound_scale_nonempty_list_sum_is_missing_data() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec fx
uses lemma std
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data items: money list
rule total: items -> sum
"#,
        )
        .unwrap();
    let mut request = data! {};
    request.insert(
        "items",
        List(vec![
            Amount(Decimal::new(50, 0).into(), "gbp".into()),
            Amount(Decimal::new(50, 0).into(), "gbp".into()),
        ]),
    );
    let response = engine.evaluate("fx", "2026", "2026", request).unwrap();
    assert_missing_scale(&response, "total", "rate");
}

#[test]
fn unbound_scale_on_one_list_row_is_missing_data() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo fx_repo

spec line
uses lemma std
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data amount: money
rule in_eur: amount

spec order
uses line
data lines: line list
  -> with rate: 0.86, amount: 100 gbp
  -> with amount: 100 gbp
rule total: lines -> sum in_eur
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(("fx_repo", "order"), "2026", "2026", data! {})
        .unwrap();
    assert_missing_scale(&response, "total", "lines.2.rate");
}

#[test]
fn unbound_scale_milliscale_compound_is_missing_data() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec amounts
uses lemma std
data gbp_rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: gbp_rate
data price_per_mass: measure
  -> unit eur_per_kg: eur/kilogram
  -> unit gbp_per_kg: gbp/kilogram
  -> unit milli_gbp_per_kg: 0.001 gbp/kilogram
rule tiny: 1000 milli_gbp_per_kg
"#,
        )
        .unwrap();
    let response = engine
        .evaluate("amounts", "2026", "2026", data! {})
        .unwrap();
    assert_missing_scale(&response, "tiny", "gbp_rate");
}

#[test]
fn vetoed_scale_on_cast_propagates_veto() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec amounts
uses lemma std
data money: measure
  -> unit eur: 1
  -> unit gbp: gbp_rate
data blocked: true
rule gbp_rate: 0.86 unless blocked then veto "rate unavailable"
data amount: money
rule in_eur: amount as eur
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(
            "amounts",
            "2026",
            "2026",
            data! {"amount":Amount(Decimal::new(12,1).into(),"gbp".into())},
        )
        .unwrap();
    let r = &response["in_eur"];
    assert!(!r.violations().is_empty(), "vetoed scale must veto cast");
    assert!(
        r.violations()
            .iter()
            .all(|v| v.requirement != Requirement::Present),
        "vetoed scale is not missing data"
    );
    assert_eq!(
        r.violations()[0].message.as_deref(),
        Some("rate unavailable"),
        "veto reason from the scale rule must surface"
    );
    assert!(r.value().is_none(), "vetoed cast must not yield a value");
}

#[test]
fn vetoed_scale_on_uses_imported_add_propagates_veto() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec amounts
uses lemma std
data blocked: true
rule gbp_rate: 0.86 unless blocked then veto "rate unavailable"
data money: measure
  -> unit eur: 1
  -> unit gbp: gbp_rate

spec left_side
uses amounts
data amount: amounts.money
rule out: amount

spec right_side
uses amounts
data amount: amounts.money
rule out: amount

spec bundle
uses l: left_side
uses r: right_side
rule total: l.out + r.out
"#,
        )
        .unwrap();
    let response = engine.evaluate("bundle","2026","2026", data! {"l.amount":Amount(Decimal::new(1,0).into(),"gbp".into()), "r.amount":Amount(Decimal::new(2,0).into(),"gbp".into())}).unwrap();
    let r = &response["total"];
    assert!(
        !r.violations().is_empty(),
        "vetoed scale must veto uses-add"
    );
    assert!(
        r.violations()
            .iter()
            .all(|v| v.requirement != Requirement::Present),
        "vetoed scale is not missing data"
    );
    assert_eq!(
        r.violations()[0].message.as_deref(),
        Some("rate unavailable"),
        "veto reason from the scale rule must surface"
    );
    assert!(r.value().is_none(), "vetoed add must not yield a value");
}

#[test]
fn qualified_parent_on_instance_list_alias_inherits_measure_type() {
    let engine = document::load_ok(
        r#"
repo r

spec line
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate

spec order
uses line
data lines: line list
    -> with rate: 0.5, money: 10 eur
data y: lines.money
"#,
    );
    let plan = engine.plan(("r", "order")).unwrap();
    assert_eq!(
        plan.primitive("2026", "y"),
        Some(lemma_engine::parsing::PrimitiveKind::Measure)
    );
}

// Parent converts a row field to a dynamic unit owned by a nested `uses`
// (`lines.fx.usd`). The scale is not forcible on the parent plan; the factor
// must come from the row-carried instance factors (20 usd at rate 0.5).
#[test]
fn parent_converts_row_field_to_nested_uses_dynamic_unit() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo r

spec fx
data rate: number
data money: measure
    -> unit eur: 1
    -> unit usd: rate

spec line
uses fx
    -> with rate: 0.5
data amount: fx.money

spec order
uses line
data lines: line list
    -> with amount: 10 eur
rule in_usd: (lines -> first).amount as lines.fx.usd
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(("r", "order"), "2026", "2026", data! {})
        .unwrap();
    let r = &response["in_usd"];
    assert!(
        r.violations().is_empty(),
        "parent conversion through the row's nested fx must settle, veto={:?} reason={:?}",
        !r.violations().is_empty(),
        r.violations()
    );
    let m = &response["in_usd"];
    assert!(Value::Number(m.amount_in("eur").expect("eur")) == Decimal::new(10, 0));
    assert!(
        Value::Number(m.amount_in("usd").expect("usd")) == Decimal::new(20, 0),
        "10 eur at row fx rate 0.5 is 20 usd"
    );
    assert_eq!(
        response["in_usd"].amount().map(|(unit, _)| unit),
        Some("usd")
    );
}

// Two row reads with different rates drop `gbp` from instance factors. Wire
// `unit` must match the unit used in the result string (not a stale `gbp` binding).
#[test]
fn cross_row_add_wire_unit_matches_display_when_gbp_factor_dropped() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo r

spec line
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data amount: money

spec order
uses line
data lines: line list
    -> with rate: 0.86, amount: 100 gbp
    -> with rate: 0.5, amount: 100 gbp
rule combined: (lines -> first).amount + (lines -> last).amount
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(("r", "order"), "2026", "2026", data! {})
        .unwrap();
    let value = &response["combined"];
    let m = &response["combined"];
    assert!(Value::Number(m.amount_in("eur").expect("eur")) == Decimal::new(136, 0));
    assert!(
        m.amount_in("gbp").is_none(),
        "disagreed row rates must drop gbp from the measure map: {m:?}"
    );
    let result = value.format().expect("result string");
    assert!(
        result.ends_with(" eur"),
        "display must fall back to a factor-known unit, got {result}"
    );
    assert_ne!(
        value.amount().map(|(unit, _)| unit),
        Some("gbp"),
        "wire unit must not stay gbp when gbp has no factor; result={result} unit={:?}",
        value.amount().map(|(unit, _)| unit)
    );
    if let Some(unit) = value.amount().map(|(unit, _)| unit) {
        assert!(
            result.ends_with(&format!(" {unit}")),
            "wire unit {unit} must match the unit in result {result}"
        );
    }
}

// Row-carried factors + local literal (`instance_factors: None`) must not keep
// the row's dynamic unit as if the local side agreed.
#[test]
fn row_plus_local_literal_does_not_inherit_row_gbp_factor() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
repo r

spec line
data rate: number
data money: measure
    -> unit eur: 1
    -> unit gbp: rate
data amount: money

spec order
uses line
data lines: line list
    -> with rate: 0.86, amount: 100 gbp
rule mixed: (lines -> first).amount + 10 eur
"#,
        )
        .unwrap();
    let response = engine
        .evaluate(("r", "order"), "2026", "2026", data! {})
        .unwrap();
    let m = &response["mixed"];
    assert!(Value::Number(m.amount_in("eur").expect("eur")) == Decimal::new(96, 0));
    assert!(
        m.amount_in("gbp").is_none(),
        "a local literal has no gbp factor; mixed must not inherit the row's gbp: {m:?}"
    );
}

// A row context first entered for one dynamic scale (`usd`) still resolves the wired
// input of another scale of the same template (`piece`) before that scale settles.
#[test]
fn wired_scale_input_resolves_when_row_context_opens_for_another_scale() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec units_of_trade

uses lemma std

data usd_per_eur: number

data piece_weight: std.mass

data money: measure
    -> unit eur: 1
    -> unit usd: eur_per_usd

data mass: std.mass
    -> unit piece: piece_in_kilogram

data unit_price: measure
    -> unit eur_per_kg: eur/kilogram
    -> unit usd_per_kg: usd/kilogram
    -> unit eur_per_piece: eur/piece

rule eur_per_usd:
    1 / usd_per_eur

rule piece_in_kilogram:
    piece_weight as kilogram as number


spec component

uses units_of_trade

data price: units_of_trade.unit_price

rule price_per_piece:
    price as eur_per_piece


spec assembly

uses trade: units_of_trade
    -> with piece_weight: 250 gram
    -> with usd_per_eur: 1.25

uses component
    -> with units_of_trade.piece_weight: trade.piece_weight
    -> with units_of_trade.usd_per_eur: 1.25
    -> with price: 8 eur_per_kg

rule component_price_per_piece:
    component.price_per_piece
"#,
        )
        .unwrap();
    let response = engine
        .evaluate("assembly", "2026", "2026", data! {})
        .unwrap();
    let result = &response["component_price_per_piece"];
    assert!(
        result.violations().is_empty(),
        "the wired piece weight must reach the piece scale, got {:?}",
        result.violations()
    );
    assert!(
        Value::Number(
            response["component_price_per_piece"]
                .amount_in("eur_per_piece")
                .expect("eur_per_piece")
        ) == Decimal::new(2, 0)
    );
}
