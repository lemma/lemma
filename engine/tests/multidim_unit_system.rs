#![cfg(feature = "compiler")]

//! Multidimensional unit arithmetic and planning diagnostics.

#[path = "support/document.rs"]
pub mod document;

#[test]
fn d1_base_measure_decomposition_self_cancels() {
    // Same-family Measure / Measure cancels to dimensionless Number.
    let code = r#"spec d1
data money: measure -> unit eur: 1.00 -> unit cent: 0.01
data price1: 10 eur
data price2: 5 eur
rule price_ratio: price1 / price2"#;
    let val = document::formatted(code, "d1", "price_ratio");
    assert_eq!(val, "2");
}

#[test]
fn d1_cross_unit_same_family_cancels() {
    // 100 cent / 1 eur — cross-unit within the same family, should still cancel to Number.
    let code = r#"spec d1b
data money: measure -> unit eur: 1.00 -> unit cent: 0.01
data price_cents: 100 cent
data price_eur: 1 eur
rule price_ratio: price_cents / price_eur"#;
    let val = document::formatted(code, "d1b", "price_ratio");
    assert_eq!(val, "1");
}

// =============================================================================
// D2: Velocity decomposition from compound unit expression
// =============================================================================

#[test]
fn d2_velocity_compound_unit_decomposition() {
    // `mps` has decomposition {length:1, duration:-1}.
    // 100 meter / 20 second → anonymous {length:1, duration:-1} → `as mps` → 5 mps.
    let code = r#"spec d2
uses lemma units
data velocity: measure -> unit mps: meter/second -> unit kmh: kilometer/hour
data dist: 100 meter
data secs: 20 second
rule speed: (dist / secs) as mps"#;
    let val = document::formatted(code, "d2", "speed");
    assert_eq!(val, "5 mps");
}

#[test]
fn d2_velocity_in_kmh_conversion() {
    // 100 meter / 20 second → 5 mps; cast to kmh.
    // 5 m/s × (3600 s/h ÷ 1000 m/km) = 18 km/h exactly.
    let code = r#"spec d2b
uses lemma units
data velocity: measure -> unit mps: meter/second -> unit kmh: kilometer/hour
data dist: 100 meter
data secs: 20 second
rule speed_kmh: (dist / secs) as kmh"#;
    let answer = document::evaluate(code, "d2b");
    document::assert_amount(&answer["speed_kmh"], "kmh", 18, 1);
}

// =============================================================================
// D3: Inconsistent unit decompositions within a measure type are rejected
// =============================================================================

#[test]
fn d3_inconsistent_unit_decompositions_rejected() {
    // One unit is `meter/second` (velocity), another is `meter` (length) — inconsistent.
    let code = r#"spec d3
uses lemma units
data velocity: measure -> unit mps: meter/second -> unit just_meters: meter"#;
    assert_eq!(
        document::load_err(code),
        "source-1.lemma:74..100: inconsistent unit dimensions with the row at source-1.lemma:48..73"
    );
}

// =============================================================================
// D4: Same-measure unit reference is rejected
// =============================================================================

#[test]
fn d4_same_measure_self_reference_rejected() {
    // A measure type cannot use its own units in a compound expression.
    // When the reference is to the type name rather than a unit name, the error is
    // "not a known unit" (the type name is not registered as a unit).
    // When the reference is to a unit of the same type, it's "same measure type".
    // Both cases are rejected at plan time.
    let code = r#"spec d4
uses lemma units
data velocity: measure -> unit mps: velocity/second"#;
    let mut engine = lemma_engine::Engine::new();
    let result = document::plan_all(&mut engine, code);
    let errors = result.expect_err("self-referential compound unit must fail planning");
    assert_eq!(
        errors.to_string(),
        "source-1.lemma:48..76: Unknown unit 'velocity' in the definition of 'mps'"
    );
}

// =============================================================================
// D5: `uses` puts used-spec units in scope; compound still needs every factor
// =============================================================================

#[test]
fn d5_uses_does_not_import_measure_types_for_compound_units() {
    // `uses lb: spec_b` brings `meter` from `spec_b` into scope for compounds.
    // `second` is not defined on either user spec, so planning fails on `second`
    // (not on `meter`). Contrast d6, which adds `uses lemma units` + typed import.
    let code = r#"spec spec_b
data length: measure -> unit meter: 1

spec spec_a
uses lb: spec_b
data velocity: measure -> unit mps: meter/second"#;
    assert_eq!(
        document::load_err(code),
        "source-1.lemma:102..127: Unknown unit 'second' in the definition of 'mps'"
    );
}

// =============================================================================
// D6: `data x: spec_b.TypeName` after `uses` makes the base type available for compound declarations
// =============================================================================

#[test]
fn d6_uses_and_qualified_parent_makes_type_available_for_compound_units() {
    // `uses spec_b` plus `data length: spec_b.length` imports the `length` type (including its `metre` unit)
    // and makes `metre` available for compound unit expressions in `spec_a`.
    let code = r#"spec spec_b
data length: measure -> unit metre: 1

spec spec_a
uses lemma units
uses spec_b
data length: spec_b.length
data velocity: measure -> unit mps: metre/second
data dist: 100 metre
data secs: 20 second
rule speed: (dist / secs) as mps"#;
    let val = document::formatted(code, "spec_a", "speed");
    assert_eq!(val, "5 mps");
}

// =============================================================================
// D7: Cross-library same-named `length` still resolves compound cast when velocity is imported
// =============================================================================

#[test]
fn d7_cross_library_same_named_measure_resolves_speed_literal() {
    // Two `length` types from different specs, both extending `units.length`: `spec_a`
    // defines its own `length` and imports `velocity` from `spec_b`. Anonymous `dist / secs` must still cast to
    // the imported `mps` unit; planning and evaluation complete without error.
    let code = r#"spec spec_b
uses lemma units
data length: units.length
data velocity: measure -> unit mps: meter/second

spec spec_a
uses lemma units
data length: units.length
uses spec_b_ref: spec_b
data velocity: spec_b_ref.velocity
data dist: 100 meter
data secs: 20 second
rule speed: (dist / secs) as mps"#;
    let val = document::formatted(code, "spec_a", "speed");
    assert_eq!(val, "5 mps");
}

// =============================================================================
// D8: Constant-as-named-unit resolves (wage standard = 28.50 eur/hour)
// =============================================================================

#[test]
fn d8_compound_unit_with_numeric_prefix() {
    // `unit standard 28.50 eur/second` means 1 standard = 28.50 canonical (eur/second).
    // Wait — the correct modelling is: 1 standard represents 28.50 eur/hour, so canonical
    // factor = 28.50 * (1/3600) = 28.50/3600 eur/second.
    // We define: unit eur_per_second eur/second (canonical, factor=1)
    //            unit standard 28.50 eur/hour   (factor = 28.50/3600)
    // 40 hour * standard rate = 40 * 3600 s * (28.50/3600 eur/s) = 40 * 28.50 = 1140 eur.
    let code = r#"spec d8
uses lemma units
data money: measure -> unit eur: 1.00
data wage_rate: measure
  -> unit eur_per_second: eur/second
  -> unit standard: 28.50 eur/hour
data hours_worked: 40 hour
data rate: 1 standard
rule total: (rate * hours_worked)"#;
    let val = document::formatted(code, "d8", "total");
    assert_eq!(val, "1140 eur");
}

// =============================================================================
// D9: Measure with no factor-1 unit is rejected
// =============================================================================

#[test]
fn d9_measure_without_factor_one_unit_accepted() {
    let code = r#"spec d9
data length: measure -> unit kilometer: 1000 -> unit mile: 1609
data dist: 5 kilometer
rule miles: dist as mile"#;
    let answer = document::evaluate(code, "d9");
    document::assert_amount(&answer["miles"], "mile", 5000, 1609);
}

// =============================================================================
// D10: Calendar unit keeps its own axis in multidimensional arithmetic
// =============================================================================

#[test]
fn d10_calendar_unit_cross_axis_arithmetic_at_rule_boundary() {
    // `sales / month` where `sales` is a money measure produces an anonymous intermediate
    // {money:1, calendar:-1}. At the rule boundary this is rejected as anonymous.
    let code = r#"spec d10
uses lemma units
data money: measure -> unit eur: 1.00
data sales: 1200 eur
rule rate: sales / 1 month"#;
    assert_eq!(document::load_err(code), "source-1.lemma:96..111: anonymous intermediate at rule boundary: declare a measure with matching units");
}

#[test]
fn d10_calendar_unit_in_derived_measure_definition_allowed() {
    let code = r#"spec d10b
uses lemma units
data money: measure -> unit eur: 1.00
data monthly_rate: measure
  -> unit eur_per_month: eur/month
data sales: 1200 eur
data month: 1 month
rule rate: (sales / month)"#;
    let val = document::formatted(code, "d10b", "rate");
    assert_eq!(val, "1200 eur_per_month");
}

// Inline calendar literal `1 month` with a declared rate type must promote like d10b.
#[test]
fn d10_calendar_literal_inline_with_rate_type_promotes() {
    let code = r#"spec d10_inline
uses lemma units
data money: measure -> unit eur: 1.00
data monthly_rate: measure
  -> unit eur_per_month: eur/month
data sales: 1200 eur
rule rate: sales / 1 month"#;
    let val = document::formatted(code, "d10_inline", "rate");
    assert_eq!(val, "1200 eur_per_month");
}

#[test]
fn d10_exact_duration_compound_cast_allowed() {
    let code = r#"spec d10c
uses lemma units
data money: measure -> unit eur: 1.00
data per_second_rate: measure
  -> unit eur_per_second: eur/second
data sales: 1200 eur
data second: 1 second
rule rate: (sales / second)"#;
    let val = document::formatted(code, "d10c", "rate");
    assert_eq!(val, "1200 eur_per_second");
}

// Inverse of `d10_calendar_unit_in_derived_measure_definition_allowed`:
// balance / monthly burn rate → month of runway (not eur/month).
// Fails until calendar measure trait + `uses lemma units` exist.
#[test]
fn d10_runway_balance_over_monthly_rate_as_month() {
    let code = r#"spec d10_runway
uses lemma units
data money: measure -> unit eur: 1.00
data money_flow: measure
  -> unit eur_month: eur/month
data balance: 120000 eur
data burn_rate: 8000 eur_month
rule runway_months: (balance / burn_rate) as month"#;
    assert_eq!(
        document::formatted(code, "d10_runway", "runway_months"),
        "15 month"
    );
}

// =============================================================================
// D11: Calendar + Calendar stays on the calendar axis
// =============================================================================

#[test]
fn d11_calendar_duration_in_date_arithmetic() {
    let code = r#"spec d11
uses lemma units
data d1: 3 month
data d2: 9 month
rule total: d1 + d2"#;
    let answer = document::evaluate(code, "d11");
    document::assert_amount(&answer["total"], "month", 12, 1);
}

// =============================================================================
// D12: `duration` keyword resolves to built-in measure (stretch goal)
// =============================================================================

#[test]
fn d12_duration_keyword_in_compound_unit() {
    // `hour` in a compound unit expression resolves to the built-in Duration dimension.
    // This is the basic mechanism that makes velocity `meter/second` work.
    let code = r#"spec d12
uses lemma units
data velocity: measure -> unit mps: meter/second
data dist: 200 meter
data secs: 40 second
rule speed: (dist / secs) as mps"#;
    let val = document::formatted(code, "d12", "speed");
    assert_eq!(val, "5 mps");
}

// =============================================================================
// Integration: velocity
// =============================================================================

#[test]
fn integration_velocity_basic() {
    let code = r#"spec phys
uses lemma units
data velocity: measure -> unit mps: meter/second -> unit kmh: kilometer/hour
data dist: 1000 meter
data elapsed: 200 second
rule speed_mps: (dist / elapsed) as mps
rule speed_kmh: (dist / elapsed) as kmh"#;
    let answer = document::evaluate(code, "phys");
    document::assert_amount(&answer["speed_kmh"], "kmh", 18, 1);
    assert_eq!(answer["speed_mps"].format(), Some("5 mps"));
}

// =============================================================================
// Integration: wage-rate (eur/hour × hour = eur)
// =============================================================================

#[test]
fn integration_wage_rate() {
    let code = r#"spec wage
uses lemma units
data money: measure -> unit eur: 1.00 -> unit cent: 0.01
data wage_rate: measure
  -> unit eur_per_second: eur/second
  -> unit eur_per_hour: eur/hour
data hour: 8 hour
data rate: 85 eur_per_hour
rule total: (rate * hour)"#;
    let val = document::formatted(code, "wage", "total");
    // 85 eur/hour × 8 hour = 680 eur
    assert_eq!(val, "680 eur");
}

// =============================================================================
// Integration: anonymous intermediate prohibited at rule boundary
// =============================================================================

#[test]
fn integration_velocity_compound_at_rule_boundary_promotes_to_stdlib() {
    // `dist / time` matches units.velocity (meter/second).
    let code = r#"spec phys
uses lemma units
data dist: 100 meter
data elapsed: 20 second
rule speed: dist / elapsed"#;
    let val = document::formatted(code, "phys", "speed");
    assert_eq!(val, "5 meter_per_second");
}

#[test]
fn integration_as_number_on_velocity_compound() {
    // Named velocity strips via unit then number.
    let code = r#"spec phys
uses lemma units
data dist: 100 meter
data elapsed: 20 second
rule speed: (dist / elapsed) as meter_per_second as number"#;
    let val = document::formatted(code, "phys", "speed");
    assert_eq!(val, "5");
}

#[test]
fn integration_anonymous_acceleration_at_rule_boundary_rejected() {
    // meter/second^2 has no stdlib type — still anonymous at the rule boundary.
    let code = r#"spec phys
uses lemma units
data dist: 100 meter
data elapsed: 20 second
rule accel: dist / elapsed / elapsed"#;
    assert_eq!(document::load_err(code), "source-1.lemma:84..108: anonymous intermediate at rule boundary: declare a measure with matching units");
}

// =============================================================================
// Integration: same-family measure * measure rejected (anonymous at rule boundary)
// =============================================================================

#[test]
fn integration_same_family_measure_multiply_rejected() {
    // money * money produces {money:2} which is anonymous at rule boundary.
    let code = r#"spec t
data money: measure -> unit eur: 1.00
data a: 10 eur
data b: 5 eur
rule multiplied: a * b"#;
    assert_eq!(document::load_err(code), "source-1.lemma:91..96: anonymous intermediate at rule boundary: declare a measure with matching units");
}

#[test]
fn integration_same_family_measure_multiply_via_as_number() {
    // (a as number) * (b as number) strips the measure first — valid.
    let code = r#"spec t
data money: measure -> unit eur: 1.00
data a: 10 eur
data b: 5 eur
rule multiplied: (a as eur as number) * (b as eur as number)"#;
    let val = document::formatted(code, "t", "multiplied");
    assert_eq!(val, "50");
}

// =============================================================================
// Integration: Measure / Measure (same family) → Number (dimensionless)
// =============================================================================

#[test]
fn integration_measure_divide_measure_same_family() {
    let code = r#"spec t
data money: measure -> unit eur: 1.00 -> unit cent: 0.01
data a: 100 eur
data b: 25 eur
rule price_ratio: a / b"#;
    let val = document::formatted(code, "t", "price_ratio");
    assert_eq!(val, "4");
}

// =============================================================================
// Integration: TypedefCast — anonymous intermediate cast to named measure unit
// =============================================================================

#[test]
fn integration_typedef_cast_dimension_mismatch_rejected() {
    // Cross-dimension cast is rejected: velocity cannot be cast to `money`.
    let code = r#"spec phys
uses lemma units
data money: measure -> unit eur: 1.00
data dist: 100 meter
data elapsed: 20 second
rule speed_as_eur: (dist / elapsed) as eur"#;
    assert_eq!(document::load_err(code), "source-1.lemma:129..152: Cannot convert '(dist / elapsed) as eur': units belong to different measure families with incompatible unit dimensions");
}

// =============================================================================
// Integration: Measure ^ Number / Measure mod Number rejected at planning
// =============================================================================

#[test]
fn integration_eur_cubed_without_declared_unit_is_rejected() {
    let code = r#"spec t
data money: measure -> unit eur: 1.00
data a: 3 eur
rule cube: a ^ 3"#;
    assert_eq!(document::load_err(code), "source-1.lemma:70..75: anonymous intermediate at rule boundary: declare a measure with matching units");
}

#[test]
fn integration_measure_power_fractional_rejected() {
    let code = r#"spec t
data money: measure -> unit eur: 1.00
data a: 4 eur
rule frac_pow: a ^ 0.5"#;
    assert_eq!(document::load_err(code), "source-1.lemma:74..81: Cannot apply '^' to a and number. A measure requires an integer literal exponent.");
}

#[test]
fn integration_measure_power_variable_rejected() {
    let code = r#"spec t
data money: measure -> unit eur: 1.00
data a: 4 eur
data exponent: 2
rule powered: a ^ exponent"#;
    assert_eq!(document::load_err(code), "source-1.lemma:90..102: Cannot apply '^' to a and number. A measure requires an integer literal exponent.");
}

#[test]
fn power_of_area_over_volume_is_length() {
    let code = r#"spec tile

uses lemma units

data width: 3 meter
data depth: 3 meter
data thickness: 1 meter

rule edge:
  ((width * depth) ^ 2) / (thickness * thickness * thickness)"#;
    assert_eq!(document::formatted(code, "tile", "edge"), "81 meter");
}

#[test]
fn compound_intermediate_in_modulo_rejected_at_planning() {
    let code = r#"spec t
uses lemma units
data a: 3 meter
data b: 3 meter
data c: 1 meter
rule bad: ((a * b) mod 2) / c"#;
    assert_eq!(document::load_err(code), "source-1.lemma:83..96: Cannot apply 'mod' to measure and number. Both modulo operands must be numbers.");
}

// =============================================================================
// Dimensionless derived measures referenced in compound types
// =============================================================================

#[test]
fn dimensionless_derived_measure_scales_a_compound_unit() {
    let code = r#"spec units
data mass_type: measure
  -> unit kg: 1
  -> unit gram: 0.001
data ratio_type: measure
  -> unit mass_ratio: kg/kg
data scaled_mass_type: measure
  -> unit scaled_kg: mass_ratio*kg
data base_mass: 10 kg
data scale: 2 mass_ratio
rule result: (base_mass * scale) as scaled_kg"#;
    assert_eq!(document::formatted(code, "units", "result"), "20 scaled_kg");
    let with_number = code
        .replace(
            "data ratio_type: measure\n  -> unit mass_ratio: kg/kg\n",
            "",
        )
        .replace("scaled_mass_type: measure", "scaled_mass_type: mass_type")
        .replace("mass_ratio*kg", "kg")
        .replace("2 mass_ratio", "2");
    assert_eq!(
        document::formatted(&with_number, "units", "result"),
        "20 scaled_kg"
    );
}

#[test]
fn dimensionless_ratios_scale_mass_without_a_derived_measure() {
    let code = r#"spec units
data mass_type: measure
  -> unit kg: 1
data ratio_type: measure
  -> unit mass_ratio: kg/kg
data m: 5 kg
data r: 3 mass_ratio
rule scaled: (m * r) as kg"#;
    assert_eq!(document::formatted(code, "units", "scaled"), "15 kg");
    let with_ratio = code
        .replace(
            "data ratio_type: measure\n  -> unit mass_ratio: kg/kg\n",
            "",
        )
        .replace("3 mass_ratio", "300%");
    let result = document::formatted(&with_ratio, "units", "scaled");
    assert_eq!(result, "15 kg");
}

#[test]
fn compound_unit_with_an_unknown_factor_on_an_imported_measure_is_a_planning_error() {
    document::expect_plan_error(
        r#"
spec packaging
uses lemma units
data pack_mass: units.mass
  -> unit kilogram_per_crate: kilogram/crate
"#,
        "Unknown unit 'crate' in the definition of 'kilogram_per_crate'",
    );
}
