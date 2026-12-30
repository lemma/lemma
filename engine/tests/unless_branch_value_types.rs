#![cfg(feature = "compiler")]

//! Unless arms must share value type (measure dims), not only base kind.

use lemma_engine::{Engine, Error};

fn plan(spec: &str, code: &str) -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(("unless_dims.lemma", code))?;
    engine.plan(spec)?;
    Ok(())
}

fn load_ok(spec: &str, code: &str) {
    plan(spec, code).expect("must plan");
}

fn load_err(spec: &str, code: &str) -> String {
    plan(spec, code)
        .expect_err("expected branch value-type error")
        .to_string()
}

#[test]
fn unless_both_money_arms_plans() {
    load_ok(
        "cost_price",
        r#"
spec cost_price
uses lemma units

data amount: units.mass
data money: measure
  -> unit eur: 1.00
data labor_cost: measure
  -> unit eur_per_hour: eur/hour
  -> suggest 25 eur_per_hour
data product_cost: measure
  -> unit eur_per_kg: eur/kilogram
  -> suggest 4 eur_per_kg
data throughput: measure
  -> unit kg_per_hour: kilogram/hour
  -> suggest 12 kg_per_hour
data flag: boolean

rule cost_price: product_cost + labor_cost / throughput
rule cost_price_per_quantity: cost_price * amount
  unless flag then 4 eur
"#,
    );
}

#[test]
fn unless_money_vs_eur_per_kg_is_rejected() {
    let msg = load_err(
        "cost_price",
        r#"
spec cost_price
uses lemma units

data amount: units.mass
data money: measure
  -> unit eur: 1.00
  -> unit inr: 0.0092
data labor_cost: measure
  -> unit eur_per_hour: eur/hour
  -> suggest 25 eur_per_hour
data product_cost: measure
  -> unit eur_per_kg: eur/kilogram
  -> suggest 4 eur_per_kg
data throughput: measure
  -> unit kg_per_hour: kilogram/hour
  -> suggest 12 kg_per_hour

rule cost_price: product_cost + labor_cost / throughput
rule dep: 5 / 2
rule cost_price_per_quantity: cost_price * amount
  unless dep < 4 then 4 eur_per_kg
"#,
    );
    assert_eq!(
        msg,
        "unless_dims.lemma:531..543: The branch returns a different data type from the rule."
    );
}

#[test]
fn unless_number_after_usd_measure_is_rejected_at_planning() {
    let msg = load_err(
        "s",
        r#"
spec s
data money: measure
  -> unit usd: 1
  -> unit eur: 1.1
data a: boolean
data b: boolean
rule rate: 10 usd
  unless a then 3 usd as eur
  unless b then 2
"#,
    );
    assert_eq!(
        msg,
        "unless_dims.lemma:159..160: The branch returns a different data type from the rule."
    );
}

#[test]
fn unless_measure_range_dim_mismatch_is_rejected() {
    let msg = load_err(
        "s",
        r#"
spec s
data money: measure
  -> unit eur: 1
data mass: measure
  -> unit kilogram: 1
data money_band: money range
data mass_band: mass range
data flag: boolean
rule r: money_band
  unless flag then mass_band
"#,
    );
    assert_eq!(
        msg,
        "unless_dims.lemma:199..208: The branch returns a different data type from the rule."
    );
}

#[test]
fn unless_matching_measure_range_arms_plan() {
    load_ok(
        "s",
        r#"
spec s
data money: measure
  -> unit eur: 1
data band_a: money range
data band_b: money range
data flag: boolean
rule r: band_a
  unless flag then band_b
"#,
    );
}

#[test]
fn measure_range_reference_family_mismatch_is_rejected() {
    let msg = load_err(
        "sink",
        r#"
spec lib
data money: measure
  -> unit eur: 1
data temperature: measure
  -> unit celsius: 1
data money_band: money range
data temp_band: temperature range

spec sink
uses lib: lib
  -> with money_band: lib.temp_band
"#,
    );
    assert_eq!(
        msg,
        "unless_dims.lemma:187..217: Invalid binding because a measure range requires compatible units on both endpoints."
    );
}
