#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::parsing::TypeConstraintCommand as Command;
const COMPOUND_COST_PER_UNIT_SPEC: &str = r#"
spec s
data money: measure -> unit eur: 1 -> unit usd: 0.91
data mass: measure -> unit kilogram: 1 -> unit tonne: 1000
data cost_per_unit: measure
  -> unit eur_per_kilo: eur/kilogram
  -> unit usd_per_tonne: usd/tonne
  -> maximum 2.00 eur_per_kilo
rule out: cost_per_unit
"#;
const TRI_COMPOUND_COST_SPEC: &str = r#"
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
#[test]
fn measure_minimum_syncs_canonical_and_per_unit_magnitudes() {
    let plan = document::load_ok(
        r#"
spec s
data money: measure -> unit eur: 1 -> unit usd: 0.91
data mass: measure -> unit kilogram: 1
data cost_per_unit: measure
  -> unit eur_per_kilo: eur/kilogram
  -> minimum 1.20 eur_per_kilo
  -> maximum 2.00 eur_per_kilo
rule out: cost_per_unit
"#,
    )
    .plan("s")
    .unwrap();
    let bound = &plan.bounds("2026", "cost_per_unit").unwrap()[0];
    assert_eq!(bound.command, Command::Minimum);
    let value = &bound.value;
    assert_eq!(
        plan.constraint_magnitude("2026", "cost_per_unit", value, Some("eur_per_kilo"))
            .as_deref(),
        Some("1.2")
    );
    assert_eq!(
        plan.constraint_magnitude("2026", "cost_per_unit", value, None)
            .as_deref(),
        Some("1.2")
    );
    assert_eq!(value.to_string(), "1.2 eur_per_kilo");
    let bound = &plan.bounds("2026", "cost_per_unit").unwrap()[1];
    assert_eq!(bound.command, Command::Maximum);
    let value = &bound.value;
    assert_eq!(
        plan.constraint_magnitude("2026", "cost_per_unit", value, Some("eur_per_kilo"))
            .as_deref(),
        Some("2")
    );
    assert_eq!(
        plan.constraint_magnitude("2026", "cost_per_unit", value, None)
            .as_deref(),
        Some("2")
    );
    assert_eq!(value.to_string(), "2 eur_per_kilo");
}

#[test]
fn measure_second_unit_minimum_converted_from_canonical() {
    let plan = document::load_ok(
        r#"
spec s
data mass: measure
  -> unit kilogram: 1
  -> unit gram: 0.001
  -> minimum 1 kilogram
rule out: mass
"#,
    )
    .plan("s")
    .unwrap();
    let bound = &plan.bounds("2026", "mass").unwrap()[0];
    assert_eq!(bound.command, Command::Minimum);
    let value = &bound.value;
    assert_eq!(
        plan.constraint_magnitude("2026", "mass", value, Some("gram"))
            .as_deref(),
        Some("1000")
    );
    assert_eq!(
        plan.constraint_magnitude("2026", "mass", value, Some("kilogram"))
            .as_deref(),
        Some("1")
    );
}

#[test]
fn measure_literal_resolves_unit_index_type_with_synced_minimum() {
    let a = document::load_ok(
        r#"
spec s
data money: measure -> unit eur: 1
data budget: money -> minimum 0 eur
data price: 10 eur
rule out: price
"#,
    )
    .evaluate("s", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(a["out"].format(), Some("10 eur"));
}

#[test]
fn ratio_show_json_exposes_per_unit_minimum_string() {
    let plan = document::load_ok(
        r#"
spec s
data r: ratio
  -> unit basis_points: 10000
  -> minimum 500 basis_points
rule out: r
"#,
    )
    .plan("s")
    .unwrap();
    let bound = &plan.bounds("2026", "r").unwrap()[0];
    assert_eq!(bound.command, Command::Minimum);
    let value = &bound.value;
    assert_eq!(
        plan.constraint_magnitude("2026", "r", value, Some("basis_points"))
            .as_deref(),
        Some("500")
    );
    assert_eq!(
        plan.constraint_magnitude("2026", "r", value, None)
            .as_deref(),
        Some("0.05")
    );
    assert_eq!(
        serde_json::to_value(plan.constraint_magnitude("2026", "r", value, Some("basis_points")))
            .unwrap(),
        "500"
    );
}

#[test]
fn measure_default_populates_each_unit_magnitude() {
    let plan = document::load_ok(
        r#"
spec s
data money: measure
  -> unit eur: 1
  -> unit usd: 2
  -> suggest 4 eur
rule out: money
"#,
    )
    .plan("s")
    .unwrap();
    let value = plan.suggestion("2026", "money").unwrap();
    assert_eq!(
        plan.constraint_magnitude("2026", "money", value, Some("eur"))
            .as_deref(),
        Some("4")
    );
    assert_eq!(
        plan.constraint_magnitude("2026", "money", value, Some("usd"))
            .as_deref(),
        Some("2")
    );
}

#[test]
fn reference_local_suggestion_populates_per_unit_magnitudes() {
    let plan = document::load_ok(
        r#"
spec inner
data base: measure
  -> unit eur: 1
  -> unit usd: 2

spec outer
uses i: inner
data here: i.base -> suggest 10 usd
rule r: here
"#,
    )
    .plan("outer")
    .unwrap();
    let value = plan.suggestion("2026", "here").unwrap();
    assert_eq!(
        plan.constraint_magnitude("2026", "here", value, Some("eur"))
            .as_deref(),
        Some("20")
    );
    assert_eq!(
        plan.constraint_magnitude("2026", "here", value, Some("usd"))
            .as_deref(),
        Some("10")
    );
}

#[test]
fn decimals_constraint_rejected_on_measure_and_number() {
    for (snippet, label) in [
        (
            r#"
spec s
data x: measure -> decimals 1
rule r: x
"#,
            "measure",
        ),
        (
            r#"
spec s
data x: number -> decimals 1
rule r: x
"#,
            "number",
        ),
    ] {
        let msg = document::load_parse_err(snippet);
        let column = 13 + label.len();
        assert_eq!(msg,format!("source-1.lemma:3:{column}: Unknown constraint command 'decimals'. Valid commands: help, suggest, default, add, unit, trait, minimum, maximum, above, below, lower, upper, precision, option, options, length"));
    }
}

#[test]
fn show_json_round_trip_preserves_measure_unit_bounds() {
    let plan = document::load_ok(
        r#"
spec s
data mass: measure
  -> unit kilogram: 1
  -> unit gram: 0.001
  -> minimum 1 kilogram
rule r: mass
"#,
    )
    .plan("s")
    .unwrap();
    let bound = &plan.bounds("2026", "mass").unwrap()[0];
    assert_eq!(bound.command, Command::Minimum);
    let value = &bound.value;
    assert_eq!(
        plan.constraint_magnitude("2026", "mass", value, Some("gram"))
            .as_deref(),
        Some("1000")
    );
    assert_eq!(
        plan.constraint_magnitude("2026", "mass", value, Some("kilogram"))
            .as_deref(),
        Some("1")
    );
    let json =
        serde_json::to_string(&plan.constraint_magnitude("2026", "mass", value, Some("gram")))
            .unwrap();
    assert_eq!(serde_json::from_str::<String>(&json).unwrap(), "1000");
}

#[test]
fn same_type_alias_units_with_same_factor_must_plan() {
    let code = r#"
spec s
data money: measure
  -> unit eur: 1
  -> unit euro: 1
rule r: 1 eur
"#;
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(&mut engine, ("quantity_alias.lemma", code)).expect("plan");
}

#[test]
fn compound_measure_maximum_converts_per_unit_across_units() {
    let plan = document::load_ok(COMPOUND_COST_PER_UNIT_SPEC)
        .plan("s")
        .unwrap();
    let bound = &plan.bounds("2026", "cost_per_unit").unwrap()[0];
    assert_eq!(bound.command, Command::Maximum);
    let value = &bound.value;
    assert_eq!(
        plan.constraint_magnitude("2026", "cost_per_unit", value, Some("eur_per_kilo"))
            .as_deref(),
        Some("2")
    );
    assert_eq!(
        plan.constraint_magnitude("2026", "cost_per_unit", value, Some("usd_per_tonne"))
            .as_deref(),
        Some("2197.8021978021978021978021978022")
    );
    assert_eq!(
        plan.constraint_magnitude("2026", "cost_per_unit", value, None)
            .as_deref(),
        Some("2")
    );
}

#[test]
fn compound_measure_maximum_in_bound_unit_stays_literal() {
    let plan = document::load_ok(
        r#"
spec s
data money: measure -> unit eur: 1 -> unit usd: 0.91
data mass: measure -> unit kilogram: 1 -> unit tonne: 1000
data cost_per_unit: measure
  -> unit eur_per_kilo: eur/kilogram
  -> unit usd_per_tonne: usd/tonne
  -> maximum 2.00 usd_per_tonne
rule out: cost_per_unit
"#,
    )
    .plan("s")
    .unwrap();
    let bound = &plan.bounds("2026", "cost_per_unit").unwrap()[0];
    assert_eq!(bound.command, Command::Maximum);
    let value = &bound.value;
    assert_eq!(
        plan.constraint_magnitude("2026", "cost_per_unit", value, Some("usd_per_tonne"))
            .as_deref(),
        Some("2")
    );
    assert_eq!(
        plan.constraint_magnitude("2026", "cost_per_unit", value, None)
            .as_deref(),
        Some("0.00182")
    );
}

#[test]
fn tri_compound_measure_maximum_converts_per_unit_across_units() {
    let plan = document::load_ok(TRI_COMPOUND_COST_SPEC).plan("s").unwrap();
    let bound = &plan.bounds("2026", "storage_cost").unwrap()[0];
    assert_eq!(bound.command, Command::Maximum);
    let value = &bound.value;
    assert_eq!(
        plan.constraint_magnitude("2026", "storage_cost", value, Some("eur_per_kilo_hour"))
            .as_deref(),
        Some("2")
    );
    assert_eq!(
        plan.constraint_magnitude("2026", "storage_cost", value, Some("usd_per_ton_hour"))
            .as_deref(),
        Some("2197.8021978021978021978021978022")
    );
    assert_eq!(
        plan.constraint_magnitude("2026", "storage_cost", value, None)
            .as_deref(),
        Some("0.0005555555555555555555555556")
    );
}
