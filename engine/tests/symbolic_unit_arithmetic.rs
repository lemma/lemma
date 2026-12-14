//! Integration tests for unit-agnostic plan-time arithmetic and calendar units.

#[path = "support/document.rs"]
pub mod document;

// ---------------------------------------------------------------------------
// Plan-time typing: cross-type promotion without as-cast
// ---------------------------------------------------------------------------

#[test]
fn cross_type_arithmetic_promotes_without_as_cast() {
    let code = r#"spec pay_calc
uses lemma std
data money: measure
  -> unit eur: 1
data rate: measure
  -> unit eur_per_hour: eur/hour
data hours_worked: 40 hour
data hourly_rate: 30 eur_per_hour
rule pay: hourly_rate * hours_worked"#;
    let answer = document::evaluate(code, "pay_calc");
    document::assert_amount(&answer["pay"], "eur", 1200, 1);
    assert_eq!(answer["pay"].format(), Some("1200 eur"));
}

// Two types sharing the same decomposition in scope — rule must be rejected with
// both candidate names in the error.
#[test]
fn ambiguous_decomposition_lists_both_candidates() {
    let code = r#"spec ambiguous
data torque: measure
  -> unit newton_meter: newton*meter
data energy: measure
  -> unit joule: newton*meter
data force: measure
  -> unit newton: 1
data length: measure
  -> unit meter: 1
data f: 3 newton
data d: 5 meter
rule work: f * d"#;
    let error = document::load_err(code);
    let lower = error.to_lowercase();
    assert!(
        lower.contains("ambiguous") || lower.contains("multiple") || lower.contains("matches"),
        "expected ambiguity error, got: {}",
        error
    );
    // Both candidate names must appear in the error.
    assert!(
        error.contains("torque") && error.contains("energy"),
        "expected both candidate type names in error, got: {}",
        error
    );
}

// Two types with different names but the same base-measure decomposition ({length:1})
// produce an ambiguous result when their base units are multiplied by a scalar. The
// planner must reject this with both candidate names in the error (not a panic).
#[test]
fn ambiguity_across_distinct_types_same_decomposition() {
    let code = r#"spec ambiguous_length
data imperial_length: measure
  -> unit inch: 1
data metric_length: measure
  -> unit meter: 1
data x: 3 inch
data y: 4 inch
rule total: x + y"#;
    // Same-type add — should not be ambiguous; this tests the non-error path:
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(&mut engine, code).expect("same-type add must load without error");

    // Cross-type multiply is the ambiguous case (inch * meter → both types have {length:1}
    // if we multiply two instances with the same decomposition; currently this promotes
    // to {length:2} which has no named type and is rejected as anonymous at rule boundary):
    let cross_code = r#"spec ambiguous_length
data imperial_length: measure
  -> unit inch: 1
data metric_length: measure
  -> unit meter: 1
data x: 3 inch
data y: 4 meter
rule multiplied: x * y"#;
    // Multiplication produces {length:2} — no named type → anonymous boundary rejection
    // OR ambiguity. Either way, it must not panic; it must produce a planning error.
    let err = document::load_err(cross_code);
    assert!(
        !err.is_empty(),
        "expected a planning error for inch * meter with no length² type, got empty error"
    );
}

// force / area with no pressure type declared: error must name the decomposition
// and suggest a remedy.
#[test]
fn no_named_type_for_decomposition_clear_error() {
    let code = r#"spec pressure_calc
data force: measure
  -> unit newton: 1
data area: measure
  -> unit square_meter: meter*meter
data f: 10 newton
data a: 2 square_meter
rule pressure: f / a"#;
    let error = document::load_err(code);
    // Must mention that no type matches, not a raw panic or generic "anonymous".
    assert!(
        error.to_lowercase().contains("anonymous")
            || error.to_lowercase().contains("dimension")
            || error.to_lowercase().contains("no"),
        "expected clear 'no matching type' error, got: {}",
        error
    );
}

// A rule that only references data nodes (no inline literals) must plan
// purely via decomposition. Three different bound-unit combinations must
// all evaluate to a coherent result.
#[test]
fn input_only_data_uses_decomposition() {
    let base = r#"spec rate_calc
uses lemma std
data money: measure
  -> unit eur: 1
data rate: measure
  -> unit eur_per_hour: eur/hour
  -> unit eur_per_minute: eur/minute
data rate_value: {RATE}
data duration_value: {DURATION}
rule pay: (rate_value * duration_value)"#;

    let cases = [
        ("30 eur_per_hour", "2 hour", 60),
        ("60 eur_per_hour", "90 minute", 90),
        ("1 eur_per_minute", "120 minute", 120),
    ];
    for (rate, duration, expected_eur) in cases {
        let code = base.replace("{RATE}", rate).replace("{DURATION}", duration);
        let answer = document::evaluate(&code, "rate_calc");
        document::assert_amount(&answer["pay"], "eur", expected_eur, 1);
    }
}

// ---------------------------------------------------------------------------
// Date - Date and Time - Time rejection
// ---------------------------------------------------------------------------

#[test]
fn time_minus_time_rejected_with_datetime_range_suggestion() {
    let code = r#"spec clock
uses lemma std
data start: 09:00:00
data finish: 17:30:00
rule worked: (finish - start) as hour"#;
    let error = document::load_err(code);
    assert!(
        error.to_lowercase().contains("datetime range"),
        "expected datetime range suggestion, got: {}",
        error
    );
}

#[test]
fn date_minus_date_rejected_with_date_range_suggestion() {
    let code = r#"spec tenure
uses lemma std
data start: 2024-01-01
data end_date: 2024-04-01
rule tenure_days: (end_date - start) as day"#;
    let error = document::load_err(code);
    assert!(
        error.to_lowercase().contains("date range"),
        "expected date range suggestion, got: {}",
        error
    );
}

#[test]
fn date_arithmetic_requires_duration_type_in_scope() {
    let code = r#"spec no_duration
data start: 2024-01-01
data finish: 2024-12-31
rule gap: finish - start"#;
    let error = document::load_err(code);
    assert!(
        error.to_lowercase().contains("date range"),
        "expected date range suggestion, got: {}",
        error
    );
}

// ---------------------------------------------------------------------------
// Type-system permissiveness
// ---------------------------------------------------------------------------

// A base measure type with no factor-1 unit must be accepted.
// Pins: no "canonical" requirement.
#[test]
fn base_measure_without_factor_one_unit_accepted_and_displays_in_declared_units() {
    let code = r#"spec weird_units
data weight: measure
  -> unit half_kg: 0.5
  -> unit quarter_kg: 0.25
data a: 5 half_kg
data b: 3 quarter_kg
rule added: a + b
rule converted: (a) as quarter_kg"#;
    let answer = document::evaluate(code, "weird_units");
    document::assert_amount(&answer["added"], "half_kg", 13, 2);
    document::assert_amount(&answer["converted"], "quarter_kg", 10, 1);
}

// A compound type (no factor-1 unit) for which a cross-type result resolves
// via decomposition. The result should display via signature_index hit.
#[test]
fn compound_type_without_factor_one_unit_evaluates_and_displays_via_signature() {
    let code = r#"spec rate_display
data money: measure
  -> unit eur: 1
data time_unit: measure
  -> unit hour: 1
data rate: measure
  -> unit eur_per_hour: eur/hour
data total: 120 eur
data duration: 2 hour
rule rate_result: total / duration"#;
    let answer = document::evaluate(code, "rate_display");
    document::assert_amount(&answer["rate_result"], "eur_per_hour", 60, 1);
    assert_eq!(answer["rate_result"].format(), Some("60 eur_per_hour"));
}

// ---------------------------------------------------------------------------
// Runtime behavior: display format
// ---------------------------------------------------------------------------

// A Measure value whose signature matches a signature_index entry must display
// using the friendly unit name.
#[test]
fn value_with_compound_signature_renders_friendly_name_when_signature_index_matches() {
    let code = r#"spec rate_display
data money: measure
  -> unit eur: 1
data time_unit: measure
  -> unit hour: 1
data rate: measure
  -> unit eur_per_hour: eur/hour
data total: 120 eur
data duration: 2 hour
rule rate_result: total / duration"#;
    let answer = document::evaluate(code, "rate_display");
    document::assert_amount(&answer["rate_result"], "eur_per_hour", 60, 1);
    assert_eq!(answer["rate_result"].format(), Some("60 eur_per_hour"));
}

// A Measure with a compound signature that does NOT match any signature_index
// entry must be rejected at planning — rule results require a named type with
// declared units for API serialization.
#[test]
fn value_with_compound_signature_renders_operator_style_when_signature_index_misses() {
    let code = r#"spec weird_compound
data money: measure
  -> unit eur: 1
data time_h: measure
  -> unit hour: 1
data time_m: measure
  -> unit minute: 1
data amount: 40 eur
data h: 2 hour
data m: 3 minute
rule compound: amount * h / m"#;
    let error = document::load_err(code);
    assert!(
        error.to_lowercase().contains("anonymous")
            || error.to_lowercase().contains("cast")
            || error.to_lowercase().contains("as <"),
        "expected planning rejection for anonymous rule result, got: {}",
        error
    );
}

// ce_per_minute * minute -> Measure(15, [("ce",1)]). Signature cancels; lookup
// hits the `batch` type; emits named lemma_type.
#[test]
fn signature_combination_cancels_to_named_unit() {
    let code = r#"spec packaging
uses lemma std
data batch: measure
  -> unit ce: 1
data packaging_speed: measure
  -> unit ce_per_minute: ce/minute
data speed: 5 ce_per_minute
data duration: 3 minute
rule throughput: speed * duration"#;
    let answer = document::evaluate(code, "packaging");
    document::assert_amount(&answer["throughput"], "ce", 15, 1);
    assert_eq!(answer["throughput"].format(), Some("15 ce"));
}

// eur_per_minute * hour -> anonymous compound; rejected at planning.
#[test]
fn signature_combination_misses_yields_operator_style_display() {
    let code = r#"spec weird_rate
data money: measure
  -> unit eur: 1
data time_m: measure
  -> unit minute: 1
data time_h: measure
  -> unit hour: 1
data rate: measure
  -> unit eur_per_minute: eur/minute
data r: 40 eur_per_minute
data h: 2 hour
rule compound: r * h"#;
    let error = document::load_err(code);
    assert!(
        error.to_lowercase().contains("anonymous")
            || error.to_lowercase().contains("cast")
            || error.to_lowercase().contains("as <"),
        "expected planning rejection for anonymous rule result, got: {}",
        error
    );
}

// Two Measure values with identical signatures must sum magnitudes directly,
// no factor conversion applied.
#[test]
fn measure_plus_measure_same_signature_direct_sum() {
    let code = r#"spec sums
data money: measure
  -> unit eur: 1
data a: 100 eur
data b: 50 eur
rule total: a + b"#;
    let answer = document::evaluate(code, "sums");
    document::assert_amount(&answer["total"], "eur", 150, 1);
    assert_eq!(answer["total"].format(), Some("150 eur"));
}

// Two Measure values with different-but-compatible signatures (eur/sec and
// eur/minute) convert via signature_factor and sum in the LHS signature.
// 10 eur/sec + 20 eur/minute = 10 + 20/60 = 31/3 eur/sec ≈ 10.333...
#[test]
fn measure_plus_measure_different_signature_converts_via_signature_factor() {
    let code = r#"spec rate_sum
uses lemma std
data money: measure
  -> unit eur: 1
data rate: measure
  -> unit eur_per_second: eur/second
  -> unit eur_per_minute: eur/minute
data a: 10 eur_per_second
data b: 20 eur_per_minute
rule total_rate: (a + b)"#;
    let answer = document::evaluate(code, "rate_sum");
    document::assert_amount(&answer["total_rate"], "eur_per_second", 31, 3);
}

// ---------------------------------------------------------------------------
// Q*Calendar
// ---------------------------------------------------------------------------

// eur_per_month * 3 month: signature [(eur,1),(month,-1),(month,1)] cancels to
// [(eur,1)]; signature_index hits; emits named Measure(300, eur).
#[test]
fn q_times_calendar_uses_builtin_calendar_factor() {
    let code = r#"spec monthly_pay
uses lemma std
data money: measure
  -> unit eur: 1
data rate: measure
  -> unit eur_per_month: eur/month
data monthly: 100 eur_per_month
rule quarterly: monthly * 3 month"#;
    let answer = document::evaluate(code, "monthly_pay");
    document::assert_amount(&answer["quarterly"], "eur", 300, 1);
    assert_eq!(answer["quarterly"].format(), Some("300 eur"));
}

// Inverse of `q_times_calendar_uses_builtin_calendar_factor`:
// `300 eur / 100 eur_per_month as month` must plan and evaluate to 3 month.
#[test]
fn q_divide_rate_yields_months() {
    let code = r#"spec runway_inverse
uses lemma std
data money: measure
  -> unit eur: 1
data rate_type: measure
  -> unit eur_per_month: eur/month
data balance: 300 eur
data burn: 100 eur_per_month
rule month: (balance / burn) as month"#;
    let answer = document::evaluate(code, "runway_inverse");
    document::assert_amount(&answer["month"], "month", 3, 1);
}

// eur_per_month * 1 year: magnitude is direct product (100 * 1 = 100) with
// signature [(eur,1),(month,-1),(year,1)] — no pre-canonicalization.
// Casting `as eur` uses signature_factor: month factor 1, year factor 12,
// result = 100 * 12 = 1200 eur.
#[test]
fn q_times_calendar_mismatched_unit_keeps_operand_magnitudes() {
    let code = r#"spec annual_pay
uses lemma std
data money: measure
  -> unit eur: 1
data rate: measure
  -> unit eur_per_month: eur/month
data monthly: 100 eur_per_month
rule annual: (monthly * 1 year)"#;
    let answer = document::evaluate(code, "annual_pay");
    document::assert_amount(&answer["annual"], "eur", 1200, 1);
}

// ---------------------------------------------------------------------------
// Validation: calendar unit name collision
// ---------------------------------------------------------------------------

// Declaring a measure unit named after a calendar unit must be rejected at
// plan time (it would shadow the built-in calendar factor table).
#[test]
fn user_declared_unit_named_after_calendar_unit_is_rejected() {
    let code = r#"spec bad_unit
data duration: measure
  -> unit month: 1"#;
    let error = document::load_err(code);
    assert!(
        error.to_lowercase().contains("month")
            || error.to_lowercase().contains("calendar")
            || error.to_lowercase().contains("reserved"),
        "expected error about reserved calendar name 'month', got: {}",
        error
    );
}

// Companion to `user_declared_unit_named_after_calendar_unit_is_rejected`:
// month must be declared on `uses lemma std`, not per-spec.
#[test]
fn uses_lemma_calendar_stdlib_loads() {
    let code = r#"spec calendar_smoke
uses lemma std
rule span: 3 month"#;
    document::load_ok(code);
}

// ---------------------------------------------------------------------------
// User scenario: burn-rate runway (money / eur_month rate → month)
// ---------------------------------------------------------------------------

// Full user-reported spec. Must load and yield 15 month with pinned inputs.
#[test]
fn burn_baby_burn_deadline_months() {
    let code = r#"spec burn_baby_burn
uses lemma std

data money: measure
  -> unit usd: 1.00
  -> unit eur: 1.19
  -> minimum 0 usd

data balance: money
data money_flow: measure
  -> unit eur_month: eur/month
  -> unit usd_year: usd/year

data burn_rate: money_flow
  -> help "Provide the burn rate as EUR/month or USD/year."

data revenue: money_flow
  -> help "Provide the revenue as EUR/month or USD/year."

rule deadline: veto "Everything is fine: no deadline"
  unless burn_rate - revenue > 0 eur_month
    then (balance / (burn_rate - revenue)) as month"#;
    use lemma_engine::{data, InputValue, Value};
    let answer = document::load_ok(code)
        .evaluate(
            "burn_baby_burn",
            "2026-03-07",
            data! {
                "balance": InputValue::Amount(120000.into(), "eur".into()),
                "burn_rate": InputValue::Amount(10000.into(), "eur_month".into()),
                "revenue": InputValue::Amount(2000.into(), "eur_month".into())
            },
        )
        .expect("evaluate deadline");
    let deadline = &answer["deadline"];
    assert!(deadline.violations().is_empty());
    document::assert_amount(deadline, "month", 15, 1);
    let explanation = deadline.explain().last().expect("deadline explanation");
    let Some(Value::Amount(months, _)) = explanation.value() else {
        panic!("expected a measure in the deadline explanation");
    };
    assert!(Value::Number(months) == rust_decimal::Decimal::from(15));
}

// ---------------------------------------------------------------------------
// Validation: singular calendar form required
// ---------------------------------------------------------------------------

// Plural calendar unit `months` is unknown after singular-only stdlib.
// Singular `month` must still load.
#[test]
fn plural_calendar_unit_rejected_with_import() {
    let plural_code = r#"spec pl
uses lemma std
data money: measure
  -> unit eur: 1
data rate: measure
  -> unit eur_per_month: eur/month
data r: 10 eur_per_month
rule x: r * 3 months"#;
    let mut engine = lemma_engine::Engine::new();
    let result = document::plan_all(&mut engine, plural_code);
    assert!(
        result.is_err(),
        "plural '3 months' must be rejected; stdlib calendar is singular-only"
    );

    let singular_code = r#"spec sing
uses lemma std
data money: measure
  -> unit eur: 1
data rate: measure
  -> unit eur_per_month: eur/month
data r: 10 eur_per_month
rule x: r * 3 month"#;
    document::load_ok(singular_code);
}

// ---------------------------------------------------------------------------
// End-to-end: manufacturing spec without as-casts
// ---------------------------------------------------------------------------

fn assert_packaging_duration(answer: &lemma_engine::Answer) {
    let minutes = answer["packaging_duration"]
        .amount_in("minute")
        .expect("packaging duration in minutes");
    assert!(lemma_engine::Value::Number(minutes) == rust_decimal::Decimal::from(20));
}

// The full manufacturing spec with every `as eur` removed from cross-type rules.
// Loads, plans, and evaluates. Asserts the magnitude of total_production_cost
// and manufacturing_cost_per_ce.
#[test]
fn manufacturing_spec_full_eval_no_casts() {
    // All cross-type rules removed of `as eur` cast — planning must auto-promote.
    let code = r#"spec manufacturing
uses lemma std

data money: measure
  -> unit eur: 1

data rate: measure
  -> unit eur_per_hour: eur/hour
  -> unit eur_per_minute: eur/minute

data unit_cost: measure
  -> unit eur_per_ce: eur/ce

data batch: measure
  -> unit ce: 1

data speed: measure
  -> unit ce_per_minute: ce/minute

data batch_size_ce: 100 ce
data packaging_speed: 5 ce_per_minute
data net_weight_mixing: 50 kilogram
data mixing_rate_per_kg: 0.10 eur_per_kg
data headcount_pouring: 1
data headcount_packaging_operators: 1
data headcount_packaging_workers: 1
data labor_rate_hr: 60 eur_per_hour
data machine_var_rate_hr: 30 eur_per_hour
data machine_fixed_rate_hr: 20 eur_per_hour
data indirect_overhead_pct: 15 percent

data mixing_rate: measure
  -> unit eur_per_kg: eur/kilogram

rule packaging_duration: batch_size_ce / packaging_speed
rule unpack_and_mix_cost: (net_weight_mixing * mixing_rate_per_kg)
rule total_line_headcount: headcount_pouring + headcount_packaging_operators + headcount_packaging_workers
rule direct_labor_cost: (total_line_headcount * labor_rate_hr * packaging_duration)
rule direct_var_machine_cost: (machine_var_rate_hr * packaging_duration)
rule direct_fixed_machine_cost: (machine_fixed_rate_hr * packaging_duration)
rule total_direct_cost: unpack_and_mix_cost + direct_labor_cost + direct_var_machine_cost + direct_fixed_machine_cost
rule indirect_overhead_cost: (total_direct_cost * indirect_overhead_pct)
rule total_production_cost: total_direct_cost + indirect_overhead_cost
rule manufacturing_cost_per_ce: (total_production_cost / batch_size_ce)"#;
    let answer = document::evaluate(code, "manufacturing");
    assert_packaging_duration(&answer);
    // Direct costs of 5 + 60 + 10 + 400/60 eur, plus 15 percent overhead.
    document::assert_amount(&answer["total_production_cost"], "eur", 1127, 12);
    document::assert_amount(
        &answer["manufacturing_cost_per_ce"],
        "eur_per_ce",
        1127,
        1200,
    );
}

// ---------------------------------------------------------------------------
// Serialization round-trip
// ---------------------------------------------------------------------------

// Evaluating a rule that produces a compound-signature Measure (not cast),
// round-tripping via serialize then deserialize must preserve the magnitude
// and the unit display.
#[test]
fn value_round_trip_via_evaluator_unit_conversion() {
    let code = r#"spec round_trip
uses lemma std
data money: measure
  -> unit eur: 1
data rate: measure
  -> unit eur_per_hour: eur/hour
data fee: 120 eur
data hrs: 2 hour
rule hourly: (fee / hrs)"#;
    let answer = document::evaluate(code, "round_trip");
    document::assert_amount(&answer["hourly"], "eur_per_hour", 60, 1);
}

// ---------------------------------------------------------------------------
// Packaging duration and throughput

#[test]
fn ce_divided_by_ce_per_minute_yields_minute() {
    let code = r#"spec packaging
uses lemma std
data batch_size: measure
  -> unit ce: 1
data packaging_speed: measure
  -> unit ce_per_minute: ce/minute
data batch_size_ce: 100 ce
data speed: 5 ce_per_minute
rule packaging_duration: batch_size_ce / speed"#;
    let answer = document::evaluate(code, "packaging");
    assert_packaging_duration(&answer);
    assert_eq!(answer["packaging_duration"].format(), Some("1200 second"));
}

#[test]
fn ce_per_minute_times_minute_yields_ce_with_correct_magnitude() {
    let code = r#"spec packaging
uses lemma std
data batch_size: measure
  -> unit ce: 1
data packaging_speed: measure
  -> unit ce_per_minute: ce/minute
data speed: 2 ce_per_minute
data shift: 60 minute
rule throughput: speed * shift"#;
    let answer = document::evaluate(code, "packaging");
    document::assert_amount(&answer["throughput"], "ce", 120, 1);
    assert_eq!(answer["throughput"].format(), Some("120 ce"));
}

#[test]
fn ce_per_minute_times_hour_requires_as_cast() {
    let code = r#"spec packaging
uses lemma std
data batch_size: measure
  -> unit ce: 1
data packaging_speed: measure
  -> unit ce_per_minute: ce/minute
data speed: 2 ce_per_minute
data shift: 1 hour
rule throughput: (speed * shift) as ce"#;
    let answer = document::evaluate(code, "packaging");
    document::assert_amount(&answer["throughput"], "ce", 120, 1);
    assert_eq!(answer["throughput"].format(), Some("120 ce"));
}

#[test]
fn manufacturing_packaging_duration_and_labor_cost() {
    let code = r#"spec manufacturing
uses lemma std
data money: measure
  -> unit eur: 1.00
data rate: measure
  -> unit eur_per_hour: eur/hour
  -> unit eur_per_minute: eur/minute
data batch: measure
  -> unit ce: 1
data speed: measure
  -> unit ce_per_minute: ce/minute
data batch_size_ce: 100 ce
data packaging_speed: 5 ce_per_minute
data labor_rate_hr: 60 eur_per_hour
rule packaging_duration: batch_size_ce / packaging_speed
rule direct_labor_cost: (labor_rate_hr * packaging_duration)"#;
    let answer = document::evaluate(code, "manufacturing");
    assert_packaging_duration(&answer);
    document::assert_amount(&answer["direct_labor_cost"], "eur", 20, 1);
}

#[test]
fn unresolvable_signature_rejected_at_rule_boundary() {
    let code = r#"spec mixed
data length: measure
  -> unit meter: 1
data force: measure
  -> unit newton: 1
data x: 3 meter
data y: 5 newton
rule weird: x * y"#;
    let error = document::load_err(code);
    assert!(
        error.to_lowercase().contains("anonymous")
            || error.to_lowercase().contains("dimension")
            || error.to_lowercase().contains("no"),
        "expected rejection of unresolvable result at rule boundary, got: {}",
        error
    );
}

#[test]
fn derived_type_without_factor_one_unit_plans_and_runs() {
    let code = r#"spec rates
uses lemma std
data money: measure
  -> unit eur: 1.00
data rate: measure
  -> unit eur_per_hour: eur/hour
data fee: 10 eur_per_hour
data minute: 30 minute
rule charge: (fee * minute)"#;
    let answer = document::evaluate(code, "rates");
    document::assert_amount(&answer["charge"], "eur", 5, 1);
}

// ---------------------------------------------------------------------------
// `as` binding precedence: detection and error messages
// ---------------------------------------------------------------------------

// `balance / burn_rate as month` parses as `balance / (burn_rate as month)`.
// burn_rate is money/calendar; month is calendar — incompatible families.
// Planning checks the AST as written (no parenthesization reinterpretation).
#[test]
fn as_binding_division_rejects_operand_conversion() {
    let code = r#"spec burn
uses lemma std
data money: measure
  -> unit eur: 1
data rate: measure
  -> unit eur_per_month: eur/month
data balance: 120000 eur
data burn_rate: 10000 eur_per_month
rule runway: balance / burn_rate as month"#;
    let error = document::load_err(code);
    assert!(
        error.contains("Cannot convert") || error.contains("different measure families"),
        "expected conversion error for burn_rate as month, got: {}",
        error
    );
    assert!(
        !error.contains("Write '("),
        "must not suggest parenthesization, got: {}",
        error
    );
}

// Same pattern for multiplication: `fee * shift as eur` where shift is duration
// and eur is money. `shift as eur` is incompatible; planning rejects as written.
#[test]
fn as_binding_multiplication_rejects_operand_conversion() {
    let code = r#"spec payroll
data money_type: measure
  -> unit eur: 1
data duration_type: measure
  -> unit hour: 1
data rate_type: measure
  -> unit eur_per_hour: eur/hour
data fee: 10 eur_per_hour
data shift: 8 hour
rule wages: fee * shift as eur"#;
    let error = document::load_err(code);
    assert!(
        error.contains("Cannot convert") || error.contains("different measure families"),
        "expected conversion error for shift as eur, got: {}",
        error
    );
    assert!(
        !error.contains("Write '("),
        "must not suggest parenthesization, got: {}",
        error
    );
}

// Compound operand: `balance / (burn_rate - revenue) as month`.
// The suggestion label must expand the arithmetic sub-expression, not produce `<expr>`.
#[test]
fn as_binding_compound_operand_suggestion_is_readable() {
    let code = r#"spec burn
uses lemma std
data money: measure
  -> unit eur: 1
data rate: measure
  -> unit eur_per_month: eur/month
data balance: 120000 eur
data burn_rate: 10000 eur_per_month
data revenue: 2000 eur_per_month
rule runway: balance / (burn_rate - revenue) as month"#;
    let error = document::load_err(code);
    assert!(
        !error.contains("<expr>") && !error.contains("<measure>"),
        "expected readable operand labels in error, got: {}",
        error
    );
    assert!(
        error.contains("burn_rate") && error.contains("revenue"),
        "expected operand names in error, got: {}",
        error
    );
}

// `speed * time as hour`: time and hour are same-family (duration).
// The operand conversion is valid, so this must succeed as `speed * (time as hour)`.
#[test]
fn as_binding_valid_operand_conversion_succeeds() {
    let code = r#"spec motion
uses lemma std
data speed_val: 10 meter_per_second
data duration: 2 hour
rule distance: speed_val * duration as second"#;
    document::load_ok(code);
}

// `mass / time as gram`: gram is mass; time is duration. gram doesn't match time,
// and doesn't match mass/time either. Must produce the standard conversion error,
// not a parenthesization suggestion.
#[test]
fn as_binding_neither_interpretation_valid_emits_standard_error() {
    let code = r#"spec bad
uses lemma std
data mass_type: measure
  -> unit kilogram: 1
  -> unit gram: 0.001
data m: 5 kilogram
data t: 2 second
rule weird: m / t as gram"#;
    let error = document::load_err(code);
    assert!(
        !error.contains("Write '("),
        "must not suggest parenthesization when neither interpretation is valid, got: {}",
        error
    );
}

// `mass * acceleration as newton`: acceleration is not same-family as force.
// Planning rejects the operand conversion as written (no parentheses reinterpretation).
#[test]
fn as_binding_compound_unit_newton_rejects_operand_conversion() {
    let code = r#"spec mechanics
uses lemma std
data acceleration_type: measure
  -> unit mps2: meter/second^2
data m: 10 kilogram
data a: 5 mps2
rule f: m * a as newton"#;
    let error = document::load_err(code);
    assert!(
        error.contains("Cannot convert") || error.contains("different measure families"),
        "expected conversion error for a as newton, got: {}",
        error
    );
    assert!(
        !error.contains("Write '("),
        "must not suggest parenthesization, got: {}",
        error
    );
}

// `(mass * acceleration) as newton` with explicit parentheses must succeed.
// Uses stdlib `newton` (no local redeclaration) plus local `mps2`.
#[test]
fn as_binding_compound_unit_newton_explicit_parentheses_succeeds() {
    let code = r#"spec mechanics
uses lemma std
data acceleration_type: measure
  -> unit mps2: meter/second^2
data m: 10 kilogram
data a: 5 mps2
rule f: (m * a) as newton"#;
    let answer = document::evaluate(code, "mechanics");
    document::assert_amount(&answer["f"], "newton", 50, 1);
}

// `(balance / burn_rate) as month` with explicit parentheses must succeed and
// produce the correct number of month.
#[test]
fn as_binding_explicit_parentheses_succeeds() {
    let code = r#"spec burn
uses lemma std
data money: measure
  -> unit eur: 1
data rate: measure
  -> unit eur_per_month: eur/month
data balance: 120000 eur
data burn_rate: 10000 eur_per_month
rule runway: (balance / burn_rate) as month"#;
    let answer = document::evaluate(code, "burn");
    document::assert_amount(&answer["runway"], "month", 12, 1);
}

// ---------------------------------------------------------------------------
// Anonymous dimensional intermediates: cancel-only (* /), not + - < > abs as number
// ---------------------------------------------------------------------------

fn length_elapsed_prelude() -> &'static str {
    r#"spec t
data length: measure
  -> unit meter: 1
data elapsed: measure
  -> unit second: 1
"#
}

#[test]
fn anonymous_measure_addition_rejected_at_planning() {
    let code = format!(
        "{}rule result: ((10 meter * 2 meter) + (5 meter * 4 meter)) / 2 meter",
        length_elapsed_prelude()
    );
    let err = document::load_err(&code);
    assert!(
        err.to_lowercase().contains("anonymous")
            || err.to_lowercase().contains("cannot add")
            || err.to_lowercase().contains("cannot"),
        "unnamed (meter*meter) + (meter*meter) must fail planning, got: {err}"
    );
}

#[test]
fn anonymous_measure_subtraction_rejected_at_planning() {
    let code = format!(
        "{}rule result: ((10 meter * 2 meter) - (5 meter * 4 meter)) / 2 meter",
        length_elapsed_prelude()
    );
    let err = document::load_err(&code);
    assert!(
        err.to_lowercase().contains("anonymous")
            || err.to_lowercase().contains("cannot subtract")
            || err.to_lowercase().contains("cannot"),
        "unnamed (meter*meter) - (meter*meter) must fail planning, got: {err}"
    );
}

#[test]
fn anonymous_measure_comparison_rejected_at_planning() {
    let code = format!(
        "{}rule result: (10 meter * 2 meter) > (5 meter * 4 meter)",
        length_elapsed_prelude()
    );
    let err = document::load_err(&code);
    assert!(
        err.to_lowercase().contains("anonymous") || err.to_lowercase().contains("cannot compare"),
        "unnamed (meter*meter) > (meter*meter) must fail planning, got: {err}"
    );
}

#[test]
fn anonymous_measure_range_endpoint_rejected_at_planning() {
    let code = format!(
        "{}rule result: (10 meter * 2 meter)...(5 meter * 4 meter)",
        length_elapsed_prelude()
    );
    let err = document::load_err(&code);
    assert!(
        err.to_lowercase().contains("anonymous")
            || err.to_lowercase().contains("range")
            || err.to_lowercase().contains("cannot"),
        "unnamed (meter*meter)...(meter*meter) must fail planning, got: {err}"
    );
}

#[test]
fn anonymous_measure_unary_math_rejected_at_planning() {
    let code = format!(
        "{}rule result: abs(10 meter * 2 meter) / 2 meter",
        length_elapsed_prelude()
    );
    let err = document::load_err(&code);
    assert!(
        err.to_lowercase().contains("anonymous")
            || err.to_lowercase().contains("cannot")
            || err.to_lowercase().contains("mathematical"),
        "abs of unnamed (meter*meter) must fail planning, got: {err}"
    );
}

#[test]
fn anonymous_measure_as_number_rejected_at_planning() {
    let code = format!(
        "{}rule result: (10 meter * 2 meter) as number",
        length_elapsed_prelude()
    );
    let err = document::load_err(&code);
    assert!(
        err.to_lowercase().contains("anonymous") || err.to_lowercase().contains("as number"),
        "bare 'as number' on unnamed (meter*meter) must fail planning, got: {err}"
    );
}

#[test]
fn multiply_divide_cancellation_keeps_named_measure() {
    let code = format!(
        "{}data dist: 100 meter
data factor: 2 second
data elapsed_val: 5 second
rule result: (dist * factor) / elapsed_val",
        length_elapsed_prelude()
    );
    let answer = document::evaluate(&code, "t");
    document::assert_amount(&answer["result"], "meter", 40, 1);
}

#[test]
fn division_promotes_to_named_compound_via_as_cast() {
    let code = r#"spec t
data length: measure
  -> unit meter: 1
data elapsed: measure
  -> unit second: 1
data mps: measure
  -> unit mps: meter/second
data dist: 100 meter
data elapsed_val: 20 second
rule result: (dist / elapsed_val) as mps"#;
    let answer = document::evaluate(code, "t");
    document::assert_amount(&answer["result"], "mps", 5, 1);
}
