#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn now_in_past_is_always_false() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
rule check: std.now in past
    "#;
    document::plan_all(&mut engine, code).unwrap();
    assert!(!document::boolean_with_clock(
        &engine,
        "test",
        "check",
        &document::instant(2026, 3, 7, 12, 0, 0)
    ));
}

#[test]
fn now_in_future_is_always_false() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
rule check: std.now in future
    "#;
    document::plan_all(&mut engine, code).unwrap();
    assert!(!document::boolean_with_clock(
        &engine,
        "test",
        "check",
        &document::instant(2026, 3, 7, 12, 0, 0)
    ));
}

#[test]
fn now_in_past_0_days_includes_now() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
rule check: std.now in past 0 day
    "#;
    document::plan_all(&mut engine, code).unwrap();
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "check",
        &document::instant(2026, 3, 7, 12, 0, 0)
    ));
}

#[test]
fn now_in_future_0_days_includes_now() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
rule check: std.now in future 0 day
    "#;
    document::plan_all(&mut engine, code).unwrap();
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "check",
        &document::instant(2026, 3, 7, 12, 0, 0)
    ));
}

// =============================================================================
// ISO week boundary: year crossover
// =============================================================================

#[test]
fn calendar_week_iso_year_boundary_dec_31_2025() {
    // 2025-12-29 is Monday of ISO week 1 of 2026
    // So 2025-12-31 (Wednesday) is in ISO week 1 of 2026
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2025-12-31
rule check: event_date in calendar week
    "#;
    document::plan_all(&mut engine, code).unwrap();
    // effective on 2025-12-30 (Tuesday) is also ISO week 1 of 2026
    let eff = document::instant(2025, 12, 30, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

#[test]
fn calendar_week_iso_week_53() {
    // 2026-12-31 is Thursday. ISO week: let's verify
    // 2026-12-28 is Monday → ISO week 53 of 2026
    // 2027-01-03 is Sunday → still ISO week 53 of 2026
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2027-01-01
rule check: event_date in calendar week
    "#;
    document::plan_all(&mut engine, code).unwrap();
    // effective is 2026-12-31 (Thursday), ISO week 53 of 2026
    let eff = document::instant(2026, 12, 31, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

#[test]
fn past_calendar_week_from_week_2_wraps_to_week_1() {
    // now is 2026-01-05 (Monday), ISO week 2 of 2026
    // past week = ISO week 1 of 2026, which starts 2025-12-29
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2025-12-30
rule check: event_date in past calendar week
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 1, 5, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

#[test]
fn past_calendar_week_from_week_1_wraps_to_previous_year() {
    // now is 2025-12-31 (Wednesday), ISO week 1 of 2026
    // past week = ISO week 52 of 2025: Mon 2025-12-22 through Sun 2025-12-28
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2025-12-25
rule check: event_date in past calendar week
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2025, 12, 31, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

#[test]
fn future_calendar_week_from_week_52_wraps_to_next_year() {
    // now is 2025-12-24 (Wednesday), ISO week 52 of 2025
    // future week = ISO week 1 of 2026: Mon 2025-12-29 through Sun 2026-01-04
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2026-01-02
rule check: event_date in future calendar week
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2025, 12, 24, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

// =============================================================================
// date sugar with computed expressions
// =============================================================================

#[test]
fn in_past_with_date_arithmetic() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data start_date: 2026-02-01
rule check: (start_date + 30 day) in past
    "#;
    document::plan_all(&mut engine, code).unwrap();
    // start_date + 30 day = 2026-03-03, which is before 2026-03-07
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

#[test]
fn in_future_with_date_arithmetic() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data start_date: 2026-03-01
rule check: (start_date + 30 day) in future
    "#;
    document::plan_all(&mut engine, code).unwrap();
    // start_date + 30 day = 2026-03-31, which is after 2026-03-07
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

#[test]
fn now_plus_duration_produces_future_date() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
rule deadline: std.now + 30 day
rule is_future: deadline in future
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "is_future",
        &eff
    ));
}

#[test]
fn now_minus_duration_produces_past_date() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
rule past_point: std.now - 30 day
rule is_past: past_point in past
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine, "test", "is_past", &eff
    ));
}

// =============================================================================
// veto propagation through date sugar
// =============================================================================

fn assert_event_violation(code: &str, rules: &[&str]) {
    let engine = document::load_ok(code);
    let at = "2026-03-08T12:00:00Z";
    let plan = engine.plan("test", at).unwrap();
    assert_eq!(
        plan.primitive("event_date"),
        Some(lemma_engine::parsing::PrimitiveKind::Date)
    );
    let answer = plan
        .evaluate(lemma_engine::data! {"std.now":lemma_engine::InputValue::Date(at.into())})
        .unwrap();
    assert!(answer["event_date"].needed().is_empty());
    for &rule in rules {
        let sources = answer[rule].violations();
        assert_eq!(sources.len(), 1);
        assert_eq!(sources[0].path, "event_date");
        assert_eq!(sources[0].requirement, lemma_engine::Requirement::Stated);
        assert_eq!(sources[0].message.as_deref(), Some("no event"));
    }
}

#[test]
fn past_requires_a_date_and_propagates_its_violation() {
    let code = r#"
spec test
uses lemma std
rule now: std.now
rule event_date: veto "no event"
rule check: event_date in past
"#;
    assert_event_violation(code, &["event_date", "check"]);
}

#[test]
fn future_window_alone_requires_a_date() {
    let code = r#"spec test
uses lemma std
rule now: std.now
rule event_date: veto "no event"
rule check: event_date in future 1 day"#;
    assert_event_violation(code, &["event_date", "check"]);
}

#[test]
fn calendar_and_tolerance_require_a_date_and_propagate_its_violation() {
    let code = r#"
spec test
uses lemma std
rule now: std.now
rule event_date: veto "no event"
rule calendar_check: event_date in past calendar week
rule tolerance_check: event_date in past 1 day
"#;
    assert_event_violation(code, &["event_date", "calendar_check", "tolerance_check"]);
}

// =============================================================================
// tolerance unit varieties
// =============================================================================

#[test]
fn in_past_weeks_tolerance() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2026-03-01
rule check: event in past 2 week
    "#;
    document::plan_all(&mut engine, code).unwrap();
    // 2 week = 14 day, window starts 2026-02-21T12:00:00Z
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

#[test]
fn in_past_hours_tolerance() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2026-03-07T08:00:00Z
rule check: event in past 6 hour
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

#[test]
fn in_past_minutes_tolerance() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2026-03-07T11:30:00Z
rule check: event in past 45 minute
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

#[test]
fn in_future_weeks_tolerance() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2026-03-15
rule check: event in future 2 week
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

// =============================================================================
// date without time vs now with time
// =============================================================================

#[test]
fn date_only_compared_with_now_with_time() {
    // data is 2026-03-07 (no time = midnight), now is 2026-03-07T12:00
    // midnight < noon, so date is "in past"
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2026-03-07
rule check: event in past
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

#[test]
fn date_only_at_midnight_vs_now_at_midnight() {
    // Both are exactly midnight → date == now → "in past" is false (strict <)
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2026-03-07
rule check: event in past
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 7, 0, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine, "test", "check", &eff
    ));
}

// =============================================================================
// timezone cross-comparisons
// =============================================================================

#[test]
fn timezone_date_east_vs_utc_now() {
    // event at 2026-03-07T01:00:00+05:00 = 2026-03-06T20:00:00Z
    // now at 2026-03-06T21:00:00Z
    // event (UTC 20:00) < now (UTC 21:00) → in past
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2026-03-07T01:00:00+05:00
rule check: event in past
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 6, 21, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

#[test]
fn timezone_date_west_vs_utc_now() {
    // event at 2026-03-06T20:00:00-05:00 = 2026-03-07T01:00:00Z
    // now at 2026-03-07T00:00:00Z
    // event (UTC 01:00) > now (UTC 00:00) → in future
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2026-03-06T20:00:00-05:00
rule check: event in future
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 7, 0, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

#[test]
fn calendar_year_different_timezones_same_utc_instant() {
    // event at 2027-01-01T00:30:00+02:00 = 2026-12-31T22:30:00Z
    // now at 2026-06-15T12:00:00Z
    // Calendar year boundary for now (UTC) is 2026-01-01T00:00:00Z to 2026-12-31T23:59:59.999999Z
    // event in UTC is 2026-12-31T22:30:00Z which is inside
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2027-01-01T00:30:00+02:00
rule check: event in calendar year
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 6, 15, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

// =============================================================================
// fractional second round-trip
// =============================================================================

#[test]
fn fractional_seconds_in_datetime_literal() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
data event: 2026-03-07T12:00:00.500000Z
data event2: 2026-03-07T12:00:00.499999Z
rule check: event > event2
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_at(&engine, "test", "check", &eff));
}

#[test]
fn fractional_seconds_in_now_effective() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2026-03-07T12:00:00.000001Z
rule check: event in past
    "#;
    document::plan_all(&mut engine, code).unwrap();
    // now has microsecond 2 → event (us=1) < now (us=2) → in past
    let eff = "2026-03-07T12:00:00.000002Z".to_string();
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

#[test]
fn fractional_seconds_same_second_different_microsecond() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2026-03-07T12:00:00.000001Z
rule check: event in future
    "#;
    document::plan_all(&mut engine, code).unwrap();
    // now has microsecond 0, event has microsecond 1 → event > now → in future
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

// =============================================================================
// date sugar in complex rule chains
// =============================================================================

#[test]
fn date_sugar_result_used_in_unless() {
    let code = r#"
spec test
uses lemma std
rule now: std.now
data order_date: 2026-03-05
data amount: 100
rule discount: 0
  unless order_date in past 3 day then 10
  unless order_date in past 3 day and amount > 50 then 20
    "#;
    let answer = document::with_clock(code, "2026-03-07T12:00:00Z");
    assert_eq!(answer["discount"], 20);
}

#[test]
fn now_arithmetic_in_rule_chain() {
    let code = r#"
spec test
uses lemma std
rule thirty_days_ago: std.now - 30 day
rule sixty_days_ago: std.now - 60 day
rule window_size: sixty_days_ago...thirty_days_ago as second as number
    "#;
    let answer = document::with_clock(code, "2026-03-07T12:00:00Z");
    assert_eq!(answer["window_size"], 2_592_000);
}

// =============================================================================
// not operator combined with date sugar
// =============================================================================

#[test]
fn not_in_past_is_equivalent_to_not_past() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2026-04-01
rule check: not (event in past)
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

#[test]
fn not_in_future_on_past_date() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2026-01-01
rule check: not (event in future)
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

// =============================================================================
// formatting round-trip
// =============================================================================

#[test]
fn format_round_trip_now_keyword() {
    let input = "spec test
uses lemma std\n\nrule current: std.now\n";
    let formatted = lemma_engine::formatting::format_source(
        input,
        lemma_engine::parsing::source::SourceType::Volatile,
    )
    .unwrap();
    assert_eq!(
        formatted,
        "spec test\n\nuses lemma std\n\nrule current:\n  std.now\n"
    );
    let reparsed = lemma_engine::formatting::format_source(
        &formatted,
        lemma_engine::parsing::source::SourceType::Volatile,
    )
    .unwrap();
    assert_eq!(formatted, reparsed, "double format should be idempotent");
}

#[test]
fn bare_in_past_before_next_rule_parses() {
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: date
rule was_before_now: event_date in past
rule recent: event_date in past 7 day
"#;
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(&mut engine, code).expect("bare `in past` must end before the next rule");
}

#[test]
fn bare_in_future_before_next_rule_parses() {
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: date
rule upcoming: event_date in future
rule soon: event_date in future 7 day
"#;
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(&mut engine, code).expect("bare `in future` must end before the next rule");
}

#[test]
fn format_round_trip_parenthesized_in_past_before_next_rule() {
    let input = r#"
spec test
uses lemma std
rule now: std.now
data event_date: date
rule was_before_now: (event_date in past)
rule recent: event_date in past 7 day
"#;
    let formatted = lemma_engine::formatting::format_source(
        input,
        lemma_engine::parsing::source::SourceType::Volatile,
    )
    .expect("parenthesized `in past` must format");
    let again = lemma_engine::formatting::format_source(
        &formatted,
        lemma_engine::parsing::source::SourceType::Volatile,
    )
    .expect("formatted `in past` before next rule must re-parse");
    assert_eq!(formatted, again, "format must be idempotent");
}

// =============================================================================
// very old and very future dates
// =============================================================================

#[test]
fn very_old_date_in_past() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 1900-01-01
rule check: event in past
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

#[test]
fn very_old_date_not_in_calendar_year() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 1900-01-01
rule check: event not in calendar year
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

// =============================================================================
// leap year calendar month boundary
// =============================================================================

#[test]
fn calendar_month_feb_29_not_in_march() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2024-02-29
rule check: event in calendar month
    "#;
    document::plan_all(&mut engine, code).unwrap();
    // now is March 2024 → Feb 29 should NOT be in current calendar month
    let eff = document::instant(2024, 3, 7, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine, "test", "check", &eff
    ));
}

#[test]
fn past_calendar_month_feb_from_march_leap_year() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2024-02-29
rule check: event in past calendar month
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2024, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

// =============================================================================
// large tolerance values
// =============================================================================

#[test]
fn in_past_365_days_tolerance() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2025-06-15
rule check: event in past 365 day
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

#[test]
fn in_past_365_days_outside() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2024-01-01
rule check: event in past 365 day
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine, "test", "check", &eff
    ));
}

// =============================================================================
// multiple calendar checks on different dates
// =============================================================================

#[test]
fn two_dates_different_calendar_checks() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data start_date: 2026-03-05
data end_date: 2025-09-15
rule start_this_month: start_date in calendar month
rule end_last_year: end_date in past calendar year
rule both: start_this_month and end_last_year
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "both", &eff));
}

// =============================================================================
// edge: effective at exact year/month/week boundaries
// =============================================================================

#[test]
fn effective_at_jan_1_midnight_calendar_year_boundary() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2025-12-31T23:59:59Z
rule check: event in past calendar year
    "#;
    document::plan_all(&mut engine, code).unwrap();
    // now = 2026-01-01T00:00:00Z → past calendar year = 2025
    let eff = document::instant(2026, 1, 1, 0, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

#[test]
fn effective_at_month_1_midnight_calendar_month_boundary() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2026-02-28T23:59:59Z
rule check: event in past calendar month
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 1, 0, 0, 0);
    assert!(document::boolean_with_clock(&engine, "test", "check", &eff));
}

// =============================================================================
// ensuring `in past N day` with future date returns false
// =============================================================================

#[test]
fn in_past_tolerance_with_future_date() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2026-04-01
rule check: event in past 7 day
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine, "test", "check", &eff
    ));
}

#[test]
fn in_future_tolerance_with_past_date() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2026-01-01
rule check: event in future 7 day
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let eff = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine, "test", "check", &eff
    ));
}
