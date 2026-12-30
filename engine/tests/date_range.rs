#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::InputValue;

// =============================================================================
// A. Date range conversions via `...`
// =============================================================================
#[test]
fn a1_date_range_in_years() {
    let code = r#"spec test
uses lemma units
rule age: 1990-05-20...2024-06-15 as year as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["age"], 34);
}

#[test]
fn a2_date_range_in_months() {
    let code = r#"spec test
uses lemma units
rule month: 2024-01-15...2024-06-15 as month as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["month"], 5);
}

#[test]
fn a3_date_range_in_days() {
    let code = r#"spec test
uses lemma units
rule r: 2024-06-01...2024-06-15 as day as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["r"], 14);
}

#[test]
fn a4_date_range_in_hours() {
    let code = r#"spec test
uses lemma units
rule hour: 2024-01-01...2024-01-02 as hour as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["hour"], 24);
}

// =============================================================================
// B. Indirect rule references
// =============================================================================

#[test]
fn b1_indirect_in_years() {
    let code = r#"spec test
uses lemma units
data d1: 1990-05-20
data d2: 2024-06-15
rule span: d1...d2
rule age: span as year as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["age"], 34);
}

#[test]
fn b2_indirect_in_days() {
    let code = r#"spec test
uses lemma units
data d1: 2024-06-01
data d2: 2024-06-15
rule span: d1...d2
rule day: span as day as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["day"], 14);
}

#[test]
fn b3_chained_refs() {
    let code = r#"spec test
uses lemma units
data d1: 1990-05-20
data d2: 2024-06-15
rule span: d1...d2
rule mid: span
rule age: mid as year as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["age"], 34);
}

#[test]
fn b4_indirect_comparison() {
    let code = r#"spec test
uses lemma units
data d1: 2000-01-01
data d2: 2026-01-01
rule span: d1...d2
rule adult: span as year as number >= 18"#;
    assert!(document::eval_bool(code, "test", "adult"));
}

// =============================================================================
// C. DateRange +/- Duration -> Duration span
// =============================================================================

#[test]
fn c1_date_range_plus_duration_uses_span() {
    let code = r#"spec test
uses lemma units
rule value: ((2024-02-15...2024-03-15) + 1 day) as day as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["value"], 30);
}

#[test]
fn c2_duration_plus_number_rejected() {
    let code = r#"spec test
uses lemma units
rule value: 1 day + (2024-02-15...2024-03-15) as day as number"#;
    assert_eq!(
        document::load_planning_err(code),
        "source-1.lemma:39..89: Cannot apply '+' to measure and number."
    );
}

#[test]
fn c4_date_range_times_number() {
    let code = r#"spec test
uses lemma units
rule scaled: (((2024-02-28...2024-03-01 as day) * 3) as day) as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["scaled"], 6);
}

// =============================================================================
// D. DateRange +/- Calendar -> Duration span
// =============================================================================

#[test]
fn d1_plus_calendar_months_uses_span() {
    let code = r#"spec test
uses lemma units
rule value: ((2024-01-01...2024-06-15) + 1 month) as month as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["value"], 6);
}

#[test]
fn d2_plus_calendar_years_uses_span() {
    let code = r#"spec test
uses lemma units
rule value: ((2024-01-01...2024-06-15) + 1 year) as month as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["value"], 17);
}

#[test]
fn d3_plus_calendar_in_days_uses_span() {
    let code = r#"spec test
uses lemma units
rule value: ((2024-01-01...2024-06-15) + 1 month) as day as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["value"], 196);
}

#[test]
fn d4_minus_calendar_uses_span() {
    let code = r#"spec test
uses lemma units
rule value: ((2024-01-01...2024-06-15) - 2 month) as month as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["value"], 3);
}

// =============================================================================
// E. DateRange comparison
// =============================================================================

#[test]
fn e1_gte_duration() {
    let code = r#"spec test
uses lemma units
rule ok: (2024-06-01...2024-06-15) >= 7 day"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn e2_lt_duration() {
    let code = r#"spec test
uses lemma units
rule ok: (2024-06-01...2024-06-15) < 7 day"#;
    assert!(!document::eval_bool(code, "test", "ok"));
}

#[test]
fn e3_gte_calendar() {
    let code = r#"spec test
uses lemma units
rule ok: (2024-01-01...2024-06-15) >= 3 month"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn e4_gte_number_after_conversion() {
    let code = r#"spec test
uses lemma units
rule ok: (2024-06-01...2024-06-15) as day as number >= 7"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

// =============================================================================
// F. Measure * DateRange
// =============================================================================

#[test]
fn f1_hours() {
    let code = r#"spec test
uses lemma units
data money: measure -> unit eur: 1.00
data rate: measure
  -> unit eur_per_second: eur/second
  -> unit eur_per_hour: eur/hour
data hourly_rate: 50 eur_per_hour
rule cost: (hourly_rate * (2024-01-01...2024-01-02 as hour))"#;
    let val = document::formatted(code, "test", "cost");
    assert_eq!(val, "1200 eur");
}

#[test]
fn f2_months() {
    let code = r#"spec test
uses lemma units
data money: measure -> unit eur: 1.00
data monthly_rate: measure -> unit eur_per_month: eur/month
data rate: 50 eur_per_month
rule cost: (rate * (2024-01-01...2024-06-15 as month))"#;
    let val = document::formatted(code, "test", "cost");
    assert_eq!(val, "250 eur");
}

// =============================================================================
// G. Calendar edge cases
// =============================================================================

#[test]
fn g1_same_date_zero_years() {
    let code = r#"spec test
uses lemma units
rule span: 2024-06-15...2024-06-15 as year as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["span"], 0);
}

#[test]
fn g2_same_date_zero_months() {
    let code = r#"spec test
uses lemma units
rule span: 2024-06-15...2024-06-15 as month as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["span"], 0);
}

#[test]
fn g3_one_day_short_of_year() {
    let code = r#"spec test
uses lemma units
rule span: 2024-01-15...2025-01-14 as year as number"#;
    let answer = document::evaluate(code, "test");
    let Some(lemma_engine::Value::Number(years)) = answer["span"].value() else {
        panic!("expected a number, got {:?}", answer["span"]);
    };
    assert!(!years.is_negative());
    assert_eq!(years.numerator().limbs, [11]);
    assert_eq!(years.denominator().limbs, [12]);
    assert_eq!(
        answer["span"].format(),
        Some("0.9166666666666666666666666667")
    );
}

#[test]
fn g4_exactly_one_year() {
    let code = r#"spec test
uses lemma units
rule span: 2024-01-15...2025-01-15 as year as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["span"], 1);
}

#[test]
fn g5_leap_year_boundary() {
    let code = r#"spec test
uses lemma units
rule span: 2023-03-01...2024-02-29 as month as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["span"], 11);
}

#[test]
fn g6_reversed_range_span_is_absolute_months() {
    let code = r#"spec test
uses lemma units
rule span: 2024-06-01...2024-01-01 as month as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["span"], 5);
}

#[test]
fn g6b_reversed_date_range_span_as_days_matches_forward() {
    let code = r#"spec test
uses lemma units
rule forward: (2024-01-01...2024-01-03) as day as number
rule reversed: (2024-01-03...2024-01-01) as day as number"#;
    assert_eq!(
        document::formatted(code, "test", "forward"),
        document::formatted(code, "test", "reversed")
    );
}

#[test]
fn g7_reversed_range_span_is_absolute_years() {
    let code = r#"spec test
uses lemma units
rule span: 2024-01-01...2020-01-01 as year as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["span"], 4);
}

#[test]
fn g8_partial_month_floor() {
    let code = r#"spec test
uses lemma units
rule span: 2024-01-16...2024-02-15 as month as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["span"], 0);
}

#[test]
fn g9_exactly_one_month() {
    let code = r#"spec test
uses lemma units
rule span: 2024-01-16...2024-02-16 as month as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["span"], 1);
}

// =============================================================================
// H. Regression: date arithmetic remains readable
// =============================================================================

#[test]
fn h1_date_plus_months_plus_hours() {
    let code = r#"spec test
uses lemma units
rule end: 2024-01-15 + 2 month + 12 hour"#;
    let val = document::formatted(code, "test", "end");
    assert_eq!(val, "2024-03-15T12:00:00Z");
}

#[test]
fn h2_date_plus_years_plus_days() {
    let code = r#"spec test
uses lemma units
rule end: 2024-01-01 + 1 year + 30 day"#;
    let val = document::formatted(code, "test", "end");
    assert_eq!(val, "2025-01-31T00:00:00Z");
}

#[test]
fn h3_date_plus_months_minus_days() {
    let code = r#"spec test
uses lemma units
rule end: 2024-06-15 + 3 month - 10 day"#;
    let val = document::formatted(code, "test", "end");
    assert_eq!(val, "2024-09-05T00:00:00Z");
}

// =============================================================================
// I. Integration: 05_date_handling patterns rewritten with `...`
// =============================================================================

#[test]
fn i1_employee_age() {
    let code = r#"spec test
uses lemma units
data employee_birth_date: 1990-05-20
data current_date: 2024-06-15
rule employee_age: employee_birth_date...current_date as year as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["employee_age"], 34);
}

#[test]
fn i2_years_employed_indirect() {
    let code = r#"spec test
uses lemma units
data hire_date: 2024-03-01
data current_date: 2026-03-01
rule time_employed: hire_date...current_date
rule years_employed: time_employed as year as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["years_employed"], 2);
}

#[test]
fn i3_age_comparison() {
    let code = r#"spec test
uses lemma units
data d1: 2000-01-01
data d2: 2026-01-01
rule age: d1...d2 as year as number
rule adult: age >= 18"#;
    assert!(document::eval_bool(code, "test", "adult"));
}

#[test]
fn i4_candrive_pattern() {
    let code = r#"spec test
uses lemma units
data dob: 2000-01-01
rule candrive: dob...now >= 16 year"#;
    assert!(document::boolean_with_clock(
        &document::load_ok(code),
        "test",
        "candrive",
        &document::instant(2026, 1, 1, 0, 0, 0)
    ));
}

// =============================================================================
// J. Regression: duration/calendar split
// =============================================================================

#[test]
fn j1_time_plus_time() {
    let code = r#"spec test
uses lemma units
rule total: (1 day + 12 hour) as hour as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["total"], 36);
}

#[test]
fn j2_calendar_plus_calendar() {
    let code = r#"spec test
uses lemma units
rule total: (1 year + 6 month) as month"#;
    let answer = document::evaluate(code, "test");
    let Some(lemma_engine::Value::Amount(months, dimensions)) = answer["total"].value() else {
        panic!("expected a calendar amount, got {:?}", answer["total"]);
    };
    assert_eq!(dimensions.len(), 1);
    assert_eq!(dimensions[0].1, 1);
    assert!(!months.is_negative());
    assert_eq!(months.numerator().limbs, [18]);
    assert_eq!(months.denominator().limbs, [1]);
}

#[test]
fn j3_time_plus_calendar_rejected() {
    let code = r#"spec test
uses lemma units
rule total: 1 week + 1 month"#;
    assert_eq!(document::load_planning_err(code),"source-1.lemma:39..55: Cannot add unrelated measures: measure and measure. Combining duration and calendar amounts requires a reference date.");
}

#[test]
fn j4_duration_ref_as_number_rejected() {
    let code = r#"spec test
uses lemma units
data elapsed: units.duration
data d: elapsed -> suggest 90 day
rule total: d as number"#;
    assert_eq!(document::load_planning_err(code),"source-1.lemma:102..113: Cannot use 'as number' on a measure without a unit. Convert to a unit first, then use 'as number'.");
}

#[test]
fn j5_calendar_ref_as_days_rejected() {
    let code = r#"spec test
uses lemma units
data span: units.calendar -> suggest 6 month
rule total: span as day as number"#;
    assert_eq!(document::load_planning_err(code),"source-1.lemma:84..95: Cannot convert 'span as day': units belong to different measure families with incompatible unit dimensions");
}

#[test]
fn j6_duration_slot_rejects_calendar() {
    let code = r#"spec test
uses lemma units
data duration: units.duration
data x: duration -> suggest 1 month"#;
    assert_eq!(
        document::load_planning_err(code),
        "source-1.lemma:74..92: Unit 'month' is for calendar data. \
         This suggestion requires a compatible measure unit. \
         Valid 'duration' units are second, millisecond, microsecond, nanosecond, minute, hour, day, week."
    );
}

// =============================================================================
// K. DateRange vs duration slots (no implicit coercion)
// =============================================================================

#[test]
fn k1_duration_slot_rejects_date_range_default() {
    let code = r#"spec test
uses lemma units
data elapsed: duration -> suggest 2024-01-01...2024-01-02"#;
    assert_eq!(
        document::load_planning_err(code),
        "source-1.lemma:27..84: Unknown data type 'duration'."
    );
}

#[test]
fn k1_date_range_literal_span_as_days() {
    let code = r#"spec test
uses lemma units
rule span: 2024-01-01...2024-01-02 as day as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["span"], 1);
}

#[test]
fn k2_rejects_calendar_slot() {
    let code = r#"spec test
uses lemma units
data elapsed: units.calendar -> suggest 2024-01-01...2024-06-15"#;
    assert_eq!(
        document::load_planning_err(code),
        "source-1.lemma:56..90: a calendar amount cannot have a range suggestion"
    );
}

// =============================================================================
// L. Literal syntax and declared type
// =============================================================================

#[test]
fn l1_literal_basic() {
    let code = r#"spec test
uses lemma units
rule span: 2024-01-01...2024-06-15 as day as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["span"], 166);
}

#[test]
fn l2_literal_with_spaces() {
    let code = r#"spec test
uses lemma units
rule span: 2024-01-01 ... 2024-06-15 as month as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["span"], 5);
}

#[test]
fn l3_literal_in_years() {
    let code = r#"spec test
uses lemma units
rule span: 1990-05-20 ... 2024-06-15 as year as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["span"], 34);
}

#[test]
fn l4_literal_containment() {
    let code = r#"spec test
rule check: 2024-03-15 in 2024-01-01...2024-06-15"#;
    assert!(document::eval_bool(code, "test", "check"));
}

#[test]
fn l4b_reversed_date_range_containment() {
    let code = r#"spec test
rule check: 2028-06-15 in 2030-01-01...2024-01-01"#;
    assert!(document::eval_bool(code, "test", "check"));
}

#[test]
fn l4c_reversed_date_range_upper_endpoint_excluded() {
    let code = r#"spec test
rule check: 2028-01-01 in 2028-01-01...2024-01-01"#;
    assert!(!document::eval_bool(code, "test", "check"));
}

#[test]
fn l5_user_declared_type() {
    let code = r#"spec test
uses lemma units
data period: date range -> suggest 2024-01-01...2025-01-01
rule month: period as month as number"#;
    let data = lemma_engine::data! {"period":InputValue::Date("2024-01-01".into())..InputValue::Date("2025-01-01".into())};
    let answer = document::load_ok(code)
        .evaluate("test", "2026-03-07T12:00:00Z", "2026-03-07T12:00:00Z", data)
        .expect("evaluate");
    assert_eq!(answer["month"].format(), Some("12"));
}

#[test]
fn l6_user_declared_no_default() {
    let code = r#"spec test
data period: date range
data event: 2024-03-15
rule check: event in period"#;
    let data = lemma_engine::data! {"period":InputValue::Date("2024-01-01".into())..InputValue::Date("2024-12-31".into())};
    assert!(document::boolean_with_data(
        &document::load_ok(code),
        "test",
        "check",
        "2026-03-07T12:00:00Z",
        data
    ));
}

// =============================================================================
// M. Containment and past/future range
// =============================================================================

#[test]
fn m1_past_containment() {
    let code = r#"spec test
uses lemma units
data event: 2026-03-05
rule check: event in past 7 day"#;
    assert!(document::boolean_with_clock(
        &document::load_ok(code),
        "test",
        "check",
        "2026-03-07T12:00:00Z"
    ));
}

#[test]
fn m2_past_outside() {
    let code = r#"spec test
uses lemma units
data event: 2026-02-15
rule check: event in past 7 day"#;
    assert!(!document::boolean_with_clock(
        &document::load_ok(code),
        "test",
        "check",
        "2026-03-07T12:00:00Z"
    ));
}

#[test]
fn m3_future_containment() {
    let code = r#"spec test
uses lemma units
data event: 2026-03-20
rule check: event in future 30 day"#;
    assert!(document::boolean_with_clock(
        &document::load_ok(code),
        "test",
        "check",
        "2026-03-07T12:00:00Z"
    ));
}

#[test]
fn m4_past_as_standalone_rule() {
    let code = r#"spec test
uses lemma units
data event: 2026-03-05
rule window: past 7 day
rule check: event in window"#;
    assert!(document::boolean_with_clock(
        &document::load_ok(code),
        "test",
        "check",
        "2026-03-07T12:00:00Z"
    ));
}

#[test]
fn m5_containment_via_rule() {
    let code = r#"spec test
data start: 2024-01-01
data end_date: 2024-06-15
data event: 2024-03-15
rule window: start...end_date
rule check: event in window"#;
    assert!(document::eval_bool(code, "test", "check"));
}

#[test]
fn m6_past_calendar() {
    let code = r#"spec test
uses lemma units
data event: 2026-02-15
rule check: event in past 3 month"#;
    assert!(document::boolean_with_clock(
        &document::load_ok(code),
        "test",
        "check",
        "2026-03-07T12:00:00Z"
    ));
}

// =============================================================================
// N. Date - Date rejection
// =============================================================================

#[test]
fn n1_date_minus_date_rejected() {
    let code = r#"spec test
rule range: 2024-06-15 - 2024-01-01"#;
    assert_eq!(document::load_planning_err(code),"source-1.lemma:22..45: A duration result needs a named unit. Import 'uses lemma units' to display elapsed time, or use a date range to keep both dates.");
}

#[test]
fn n2_with_conversion_rejected() {
    let code = r#"spec test
uses lemma units
data dob: 2000-01-01
rule age: (now - dob) as number"#;
    assert_eq!(document::load_planning_err(code),"source-1.lemma:58..79: Cannot use 'as number' on measure values without an explicit unit. Use 'as day as number' for elapsed days or a date range for calendar periods.");
}

#[test]
fn n3_indirect_rejected() {
    let code = r#"spec test
data d1: date
data d2: date
rule range: d1 - d2"#;
    assert_eq!(document::load_planning_err(code),"source-1.lemma:50..57: A duration result needs a named unit. Import 'uses lemma units' to display elapsed time, or use a date range to keep both dates.");
}

// =============================================================================
// Additional challenging coverage around `now` and boundaries
// =============================================================================

#[test]
fn date_range_can_cross_march_first_boundary() {
    let code = r#"spec test
uses lemma units
rule span: 2024-02-28...2024-03-01 as day as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["span"], 2);
}

#[test]
fn date_range_upper_bound_is_excluded_at_march_first() {
    let code = r#"spec test
rule check: 2024-03-01 in 2024-02-28...2024-03-01"#;
    assert!(!document::eval_bool(code, "test", "check"));
}

#[test]
fn date_range_just_inside_right_boundary() {
    let code = r#"spec test
rule check: 2024-02-29 in 2024-02-28...2024-03-01"#;
    assert!(document::eval_bool(code, "test", "check"));
}

#[test]
fn past_range_is_window_relative_to_supplied_now() {
    let code = r#"spec test
uses lemma units
data event: 2026-02-28T12:00:00Z
rule check: event in past 7 day"#;
    let val = document::boolean_with_clock(
        &document::load_ok(code),
        "test",
        "check",
        &document::instant(2026, 3, 7, 12, 0, 0),
    );
    assert!(val);
}

#[test]
fn future_range_is_window_relative_to_supplied_now() {
    let code = r#"spec test
uses lemma units
data event: 2026-03-14T11:00:00Z
rule check: event in future 7 day"#;
    let val = document::boolean_with_clock(
        &document::load_ok(code),
        "test",
        "check",
        &document::instant(2026, 3, 7, 12, 0, 0),
    );
    assert!(val);
}

#[test]
fn candrive_pattern_reads_cleanly_with_now() {
    let code = r#"spec test
uses lemma units
data dob: 2012-03-07
rule candrive: dob...now >= 16 year"#;
    let val = document::boolean_with_clock(
        &document::load_ok(code),
        "test",
        "candrive",
        &document::instant(2026, 3, 7, 12, 0, 0),
    );
    assert!(!val);
}

#[test]
fn readable_shifted_range_expression() {
    let code = r#"spec test
uses lemma units
data dob: 2000-01-01
rule older: (dob + 12 year)...now as year as number"#;
    let answer = document::with_clock(code, "2026-01-01T00:00:00Z");
    assert_eq!(answer["older"].format(), Some("14"));
}
// =============================================================================
// N. premium_membership containment
// =============================================================================

const PREMIUM_MEMBERSHIP_SPEC: &str = r#"spec premium_membership
uses lemma units
data start: date
data length: units.duration
rule valid: now in start...start + length
"#;
#[test]
fn premium_membership_outside_period() {
    let instant = "2027-02-14T12:00:00Z";
    let val = document::boolean_with_data(
        &document::load_ok(PREMIUM_MEMBERSHIP_SPEC),
        "premium_membership",
        "valid",
        instant,
        lemma_engine::data! {
        "start": InputValue::Date("2026-07-01".into()),
        "length": InputValue::Amount(10.into(), "day".into())},
    );
    assert!(!val, "2027-02-14 is outside [2026-07-01, 2026-07-11)");
}

#[test]
fn premium_membership_inside_period() {
    let instant = "2026-07-05T12:00:00Z";
    let val = document::boolean_with_data(
        &document::load_ok(PREMIUM_MEMBERSHIP_SPEC),
        "premium_membership",
        "valid",
        instant,
        lemma_engine::data! {
        "start": InputValue::Date("2026-07-01".into()),
        "length": InputValue::Amount(10.into(), "day".into())},
    );
    assert!(val, "2026-07-05 is inside [2026-07-01, 2026-07-11)");
}

#[test]
fn premium_membership_rejects_parenthesized_span_add_with_in() {
    let code = r#"spec premium_membership_bad
uses lemma units
data start: date
data length: units.duration
rule bad: now in (start...start) + length
"#;
    assert_eq!(
        document::load_planning_err(code),
        "source-1.lemma:100..131: Right side of 'in' must be a range"
    );
}

#[test]
fn month_span_at_midnight_in_a_fixed_offset() {
    let code = r#"spec test
uses lemma units
data start: 2024-01-31T00:00:00+02:00
data end: 2024-02-29T00:00:00+02:00
rule months: start...end as month as number"#;
    let answer = document::evaluate(code, "test");
    assert_eq!(answer["months"], 1);
}

#[test]
fn calendar_span_keeps_each_endpoint_offset_independent() {
    let code = r#"spec subscription
uses lemma units
data start: 2024-01-31T00:00:00+02:00
data anniversary: 2024-02-28T22:00:00
data midnight: 2024-01-31T00:00:00
data early: 2024-02-29T00:00:00+02:00
rule exact: start...anniversary as month as number
rule reversed: anniversary...start as month as number
rule short: midnight...early as month as number
rule hours: midnight...early as hour as number
rule reached: start...anniversary >= 1 month
rule before: midnight...early < 1 month"#;
    let answer = document::evaluate(code, "subscription");
    assert_eq!(answer["exact"], 1);
    assert_eq!(answer["reversed"], 1);
    assert_eq!(answer["short"], 0);
    assert_eq!(answer["hours"], 694);
    assert_eq!(answer["reached"].format(), Some("true"));
    assert_eq!(answer["before"].format(), Some("true"));
}
