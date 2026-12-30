#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn uses_lemma_compound_wage_rate_units_plan_without_unknown_unit_error() {
    let code = r#"spec contractor
uses lemma units

data money: measure
  -> unit eur: 1.00

data wage_rate: measure
  -> unit eur_per_second: eur/second
  -> unit eur_per_hour: eur/hour

rule smoke: true
"#;
    document::plan_file(
        code,
        "contractor.lemma",
        "planning must accept eur/second and eur/hour when uses lemma units brings duration units",
    );
}

#[test]
fn uses_lemma_insurance_premium_per_vehicle_compound_plans() {
    let code = r#"spec fleet_motor_quote
uses lemma units

data money: measure
  -> unit eur: 1.00

data fleet_unit: measure
  -> unit vehicle: 1.00

data premium_rate: measure
  -> unit eur_per_second: eur/second
  -> unit eur_per_hour: eur/hour

data premium_per_vehicle: measure
  -> unit eur_hour_per_vehicle: eur_per_hour/vehicle

rule smoke: true
"#;
    document::plan_file(
        code,
        "fleet_motor_quote.lemma",
        "compound unit may name derived units from an earlier derived measure (eur_per_hour/vehicle)",
    );
}

#[test]
fn compound_newton_force_unit_plans() {
    let code = r#"spec mechanics
uses lemma units

data mass: units.mass
  -> unit kg: 1

data length: units.length
  -> unit km: 1000

data acceleration: measure
  -> unit mps2: meter/second^2

data force: measure
  -> unit local_newton: kg * mps2

rule smoke: true
"#;
    document::plan_file(
        code,
        "mechanics_newton.lemma",
        "local_newton = kg * mps2 must plan with compound-of-compound normalization",
    );
}

#[test]
fn compound_pascal_pressure_unit_plans() {
    let code = r#"spec mechanics_pressure
uses lemma units

data mass: units.mass
  -> unit kg: 1

data acceleration: measure
  -> unit mps2: meter/second^2

data force: measure
  -> unit local_newton: kg * mps2

data area: measure
  -> unit sqm: meter^2

data pressure: measure
  -> unit local_pascal: local_newton/sqm

rule smoke: true
"#;
    document::plan_file(
        code,
        "mechanics_pascal.lemma",
        "local_pascal = local_newton/sqm must plan across three derived measure layers",
    );
}

#[test]
fn compound_population_density_multi_unit_plans() {
    let code = r#"spec demography
uses lemma units

data population: measure
  -> unit person: 1

data length: units.length
  -> unit km: 1000

data area: measure
  -> unit sqm: meter^2
  -> unit sqkm: km^2

data density: measure
  -> unit per_sqm: person/sqm
  -> unit per_sqkm: person/sqkm

rule smoke: true
"#;
    document::plan_file(
        code,
        "demography_density.lemma",
        "person/sqm and person/sqkm must plan with distinct conversion factors",
    );
}

#[test]
fn compound_annual_growth_rate_multi_unit_plans() {
    let code = r#"spec growth
uses lemma units

data money: measure
  -> unit eur: 1

data rate: measure
  -> unit eur_per_second: eur/second
  -> unit eur_per_hour: eur/hour

data annual_growth: measure
  -> unit growth_per_hour: eur_per_hour/eur
  -> unit growth_per_second: eur_per_second/eur

rule smoke: true
"#;
    document::plan_file(
        code,
        "growth_cagr.lemma",
        "eur_per_hour/eur and eur_per_second/eur must plan without spurious normalization",
    );
}

#[test]
fn compound_three_level_chain_plans() {
    let code = r#"spec chain
uses lemma units

data a: measure
  -> unit au: 1

data b: measure
  -> unit bu: au/second

data c: measure
  -> unit cu: bu/au

data d: measure
  -> unit du: cu/au

rule smoke: true
"#;
    document::plan_file(
        code,
        "compound_chain.lemma",
        "four-level compound chain must plan with successive normalization",
    );
}

#[test]
fn compound_cycle_between_measure_types_rejected() {
    let code = r#"spec cycle
uses lemma units

data x: measure
  -> unit xu: yu/second

data y: measure
  -> unit yu: xu/second

rule smoke: true
"#;
    document::file_error_contains(
        code,
        "compound_cycle.lemma",
        "circular dependency between compound measures",
    );
}

#[test]
fn compound_kilonewton_with_prefix_plans() {
    let code = r#"spec force_prefix
uses lemma units

data mass: units.mass
  -> unit kg: 1

data length: units.length
  -> unit km: 1000

data acceleration: measure
  -> unit mps2: meter/second^2
  -> unit kmh2: km/hour^2

data force: measure
  -> unit local_newton: kg * mps2
  -> unit local_kilonewton: 1000 kg * meter/second^2

rule smoke: true
"#;
    document::plan_file(
        code,
        "force_prefix.lemma",
        "local_newton and local_kilonewton compound units must plan with normalization",
    );
}

#[test]
fn compound_kilonewton_to_gram_kmh2_conversion() {
    let a = document::load_ok(
        r#"spec force_conv
uses lemma units

data mass: units.mass
  -> unit kg: 1

data length: units.length
  -> unit km: 1000

data acceleration: measure
  -> unit mps2: meter/second^2
  -> unit kmh2: km/hour^2

data force: measure
  -> unit local_newton: kg * mps2
  -> unit local_kilonewton: 1000 kg * meter/second^2
  -> unit gram_kmh2: gram * kmh2

data f: 1 local_kilonewton
rule converted: f as gram_kmh2
"#,
    )
    .evaluate("force_conv", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(a["converted"].format(), Some("12960000000 gram_kmh2"));
}

#[test]
fn compound_volume_liter_and_cubic_meter_plans() {
    let code = r#"spec volume
uses lemma units

data length: units.length
  -> unit km: 1000

data volume: measure
  -> unit local_cubic_meter: meter^3
  -> unit local_liter: 0.001 meter^3

rule smoke: true
"#;
    document::plan_file(
        code,
        "volume.lemma",
        "local_liter and local_cubic_meter must coexist with local_cubic_meter as natural canonical",
    );
}

#[test]
fn imported_compound_wage_rate_times_local_hours_preserves_magnitude() {
    let a = document::load_ok(
        r#"spec dimensions

uses lemma units

data money: measure
  -> unit eur: 1.00
data wage_rate: measure
  -> unit eur_per_hour: eur/hour

spec remuneration

uses lemma units
uses dimensions

data rate: dimensions.wage_rate
data hours_worked: 8 hour

rule shift_pay:
  rate * hours_worked
"#,
    )
    .evaluate(
        "remuneration",
        "2026",
        "2026",
        lemma_engine::data! {"rate":"14.80 eur_per_hour"},
    )
    .unwrap();
    document::assert_amount(&a["shift_pay"], "eur", 592, 5);
}

#[test]
fn imported_dimensionless_compound_alias_preserves_scale() {
    let source = r#"spec dimensions

uses lemma units

data mass_ratio: measure
  -> unit kilogram_per_kilogram: kilogram/kilogram
  -> unit gram_per_kilogram: gram/kilogram

spec consumer

uses lemma units
uses dimensions

data mass_fraction: dimensions.mass_ratio

rule in_grams:
  mass_fraction as gram_per_kilogram
rule converted: 2 kilogram_per_kilogram as gram_per_kilogram
"#;
    assert_eq!(
        document::formatted(source, "consumer", "converted"),
        "2000 gram_per_kilogram"
    );
    let answer = document::load_ok(source)
        .evaluate(
            "consumer",
            "2026",
            "2026",
            lemma_engine::data! {"mass_fraction":"0.5 kilogram_per_kilogram"},
        )
        .unwrap();
    assert_eq!(answer["in_grams"].format(), Some("500 gram_per_kilogram"));
}

#[test]
fn imported_wage_rate_additive_eur_per_minute_resolves_once() {
    let a = document::load_ok(
        r#"spec dimensions

uses lemma units

data money: measure
  -> unit eur: 1.00
data wage_rate: measure
  -> unit eur_per_hour: eur/hour

spec remuneration

uses lemma units
uses dimensions

data rate: dimensions.wage_rate
  -> unit eur_per_minute: eur/minute

data minutes_worked: 120 minute

rule shift_pay:
  rate * minutes_worked
"#,
    )
    .evaluate(
        "remuneration",
        "2026",
        "2026",
        lemma_engine::data! {"rate":"0.25 eur_per_minute"},
    )
    .unwrap();
    document::assert_amount(&a["shift_pay"], "eur", 30, 1);
}

#[test]
fn imported_wage_rate_alias_does_not_poison_later_local_compound() {
    let a = document::load_ok(
        r#"spec dimensions

uses lemma units

data money: measure
  -> unit eur: 1.00
data wage_rate: measure
  -> unit eur_per_hour: eur/hour

spec travel

uses lemma units
uses dimensions

data imported_rate: dimensions.wage_rate

data length: units.length
  -> unit km: 1000

data velocity: measure
  -> unit km_per_hour: km/hour

data speed: 100 km_per_hour
data hours_worked: 2 hour

rule distance:
  speed * hours_worked
"#,
    )
    .evaluate("travel", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_amount(&a["distance"], "km", 200, 1);
}

#[test]
fn same_spec_compound_wage_rate_times_hours_preserves_magnitude() {
    let a = document::load_ok(
        r#"spec remuneration

uses lemma units

data money: measure
  -> unit eur: 1.00
data wage_rate: measure
  -> unit eur_per_hour: eur/hour

data rate: 14.80 eur_per_hour
data hours_worked: 8 hour

rule shift_pay:
  rate * hours_worked
"#,
    )
    .evaluate("remuneration", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_amount(&a["shift_pay"], "eur", 592, 5);
}

#[test]
fn duration_extension_unit_as_multiple_of_inherited_unit_plans() {
    let code = r#"spec shift
uses lemma units

data worked: units.duration
  -> unit workday: 8 hour

rule smoke: true
"#;
    document::plan_file(
        code,
        "shift.lemma",
        "extending units.duration with -> unit workday: 8 hour must plan",
    );
}

#[test]
fn fresh_measure_scaled_qualified_hour_is_not_a_derivation() {
    let message = document::file_error(
        r#"spec deel_spec
uses lemma units

data deel: measure
  -> unit hundredth_hour: 0.01 units.duration.hour

rule smoke: true
"#,
        "deel_qualified.lemma",
    );
    assert!(
        message.contains("cannot use a single unit from another measure"),
        "{message}"
    );
    assert!(message.contains("hour"), "{message}");
    assert!(message.contains("duration"), "{message}");
}

#[test]
fn fresh_measure_scaled_bare_hour_is_not_a_derivation() {
    let message = document::file_error(
        r#"spec deel_spec
uses lemma units

data deel: measure
  -> unit hundredth_hour: 0.01 hour

rule smoke: true
"#,
        "deel_bare_scale.lemma",
    );
    assert!(
        message.contains("cannot use a single unit from another measure"),
        "{message}"
    );
    assert!(message.contains("hour"), "{message}");
    assert!(message.contains("duration"), "{message}");
}

#[test]
fn fresh_measure_alias_of_hour_or_second_is_not_a_derivation() {
    let hour_message = document::file_error(
        r#"spec deel_spec
uses lemma units

data deel: measure
  -> unit my_hour: hour

rule smoke: true
"#,
        "deel_hour_alias.lemma",
    );
    assert!(
        hour_message.contains("cannot use a single unit from another measure"),
        "{hour_message}"
    );
    assert!(hour_message.contains("hour"), "{hour_message}");
    assert!(hour_message.contains("duration"), "{hour_message}");

    let second_message = document::file_error(
        r#"spec deel_spec
uses lemma units

data deel: measure
  -> unit my_second: 1 second

rule smoke: true
"#,
        "deel_second_alias.lemma",
    );
    assert!(
        second_message.contains("cannot use a single unit from another measure"),
        "{second_message}"
    );
    assert!(second_message.contains("second"), "{second_message}");
    assert!(second_message.contains("duration"), "{second_message}");
}

#[test]
fn duration_extension_hundredth_hour_converts_to_hour() {
    let a = document::load_ok(
        r#"spec deel_spec
uses lemma units

data deel: units.duration
  -> unit hundredth_hour: 0.01 hour

data one: 1 hundredth_hour

rule as_hour:
  one as hour
"#,
    )
    .evaluate("deel_spec", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_amount(&a["as_hour"], "hour", 1, 100);
}

#[test]
fn duration_extension_workday_times_wage_rate_is_money() {
    let a = document::load_ok(
        r#"spec pay

uses lemma units

data money: measure
  -> unit eur: 1.00
data wage_rate: measure
  -> unit eur_per_hour: eur/hour

data worked: units.duration
  -> unit workday: 8 hour

data rate: 50 eur_per_hour
data days: 1 workday

rule shift_pay:
  rate * days
"#,
    )
    .evaluate("pay", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_amount(&a["shift_pay"], "eur", 400, 1);
}

#[test]
fn money_times_hours_at_rule_boundary_is_anonymous_intermediate() {
    document::file_error_contains(
        r#"spec pay

uses lemma units

data money: measure
  -> unit eur: 1.00
data hourly: 14.80 eur
data hours_worked: 8 hour

rule shift_pay:
  hourly * hours_worked
"#,
        "money_times_hours.lemma",
        "anonymous intermediate",
    );
}

#[test]
fn duration_extension_workday_family_casts() {
    let plan = document::load_ok(
        r#"spec shift_conv
uses lemma units

data worktime: units.duration
  -> unit workday: 8 hour

data shift: 1 workday
data eight_hours: 8 hour
rule hours: shift as hour
rule days: eight_hours as workday
rule bare_hour: 5 hour
"#,
    )
    .plan("shift_conv")
    .unwrap();
    assert_eq!(plan.measure_name("2026", "bare_hour"), Some("duration"));
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    document::assert_amount(&a["hours"], "hour", 8, 1);
    document::assert_amount(&a["days"], "workday", 1, 1);
    document::assert_amount(&a["bare_hour"], "hour", 5, 1);
}

#[test]
fn duplicate_compound_signature_across_types_still_errors() {
    document::file_error_contains(
        r#"spec rates
uses lemma units

data money: measure
  -> unit eur: 1

data wage_a: measure
  -> unit eur_per_hour: eur/hour

data wage_b: measure
  -> unit pay_rate: eur/hour

rule smoke: true
"#,
        "rates.lemma",
        "ambiguous unit signature",
    );
}

#[test]
fn duration_extension_workday_beside_dimensional_compound() {
    let a = document::load_ok(
        r#"spec mixed

uses lemma units

data worktime: units.duration
  -> unit workday: 8 hour

data length: units.length
  -> unit km: 1000

data velocity: measure
  -> unit km_per_hour: km/hour

data days: 1 workday
data speed: 100 km_per_hour
data elapsed: 2 hour

rule hours_from_day:
  days as hour

rule distance:
  speed * elapsed
"#,
    )
    .evaluate("mixed", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_amount(&a["hours_from_day"], "hour", 8, 1);
    document::assert_amount(&a["distance"], "km", 200, 1);
}
