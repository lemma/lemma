include!("support/unavailable.rs");
#[path = "support/document.rs"]
pub mod document;

unavailable! { fixtures;
#[path = "support/effective.rs"]
mod effective;
#[path = "support/eval_rule_bool.rs"]
mod eval_rule_bool;

use effective::{make_effective, make_effective_tz};
use eval_rule_bool::eval_rule_bool;
use indexmap::IndexMap;
use lemma::DateTimeValue;
use lemma::{Engine, EvaluateDataValue, ValueKind};
use rust_decimal::Decimal;
use std::str::FromStr;

fn decimal_lit(s: &str) -> Decimal {
    Decimal::from_str(s).expect("BUG: test decimal literal must parse")
}

fn eval_rule_date(
    engine: &Engine,
    spec_name: &str,
    rule: &str,
    effective: &DateTimeValue,
    data: IndexMap<String, EvaluateDataValue>,
) -> lemma::LiteralValue {
    let response = engine
        .evaluate(None, spec_name, Some(effective), data, None, true)
        .unwrap();
    response
        .results
        .values()
        .find(|r| r.rule.name == rule)
        .unwrap_or_else(|| panic!("rule '{}' not found in response", rule))
        .explanation
        .as_ref()
        .expect("explanation")
        .result
        .literal_value()
        .unwrap()
        .clone()
}
}

#[test]
fn now_comes_from_supplied_data_independently_of_selection() {
    let engine = document::load_ok(
        r#"
spec test
uses lemma std
rule current: std.now
rule exact: current is 2026-03-07T14:30:00Z
"#,
    );
    let plan = engine.plan("test", "2024").unwrap();
    let missing = plan.evaluate(lemma_engine::data! {}).unwrap();
    assert!(missing["current"].needed().contains("std.now"));
    let supplied = plan
        .evaluate(lemma_engine::data! {
            "std.now": lemma_engine::InputValue::Date(document::instant(2026, 3, 7, 14, 30, 0))
        })
        .unwrap();
    assert!(matches!(
        supplied["exact"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

unavailable! { "Literal result fields and typed temporal inputs";
#[test]
fn now_in_arithmetic_subtraction() {
    let mut engine = Engine::new();
    let code = r#"
spec test
uses lemma std
data birth_date: 2000-01-01
rule age_duration: birth_date...std.now as second as number
    "#;
    engine
        .load([(lemma::SourceType::Volatile, code.to_string())])
        .unwrap();
    let effective = make_effective(2026, 1, 1, 0, 0, 0);
    let lit = eval_rule_date(&engine, "test", "age_duration", &effective, IndexMap::new());
    if let ValueKind::Number(second) = &lit.value {
        let day = lemma::ValueKind::Number(second.clone())
            .as_decimal_magnitude()
            .unwrap()
            / rust_decimal::Decimal::from(86_400);
        assert_eq!(day, rust_decimal::Decimal::from(9497));
    } else {
        panic!("expected Number, got {:?}", lit.value);
    }
}
}

#[test]
fn now_in_comparison() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
data deadline: 2026-04-01
rule is_before_deadline: std.now < deadline
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "is_before_deadline",
        &effective
    ));
}

#[test]
fn now_in_comparison_after_deadline() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
data deadline: 2026-04-01
rule is_before_deadline: std.now < deadline
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 5, 1, 0, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine,
        "test",
        "is_before_deadline",
        &effective
    ));
}

#[test]
fn different_supplied_dates_change_the_result_at_one_selection() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
data threshold: 2026-06-01
rule is_past_threshold: std.now > threshold
    "#;
    document::plan_all(&mut engine, code).unwrap();

    let before = document::instant(2026, 3, 1, 0, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine,
        "test",
        "is_past_threshold",
        &before
    ));

    let after = document::instant(2026, 7, 1, 0, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "is_past_threshold",
        &after
    ));
}

// =============================================================================
// in past / in future (no tolerance)
// =============================================================================

#[test]
fn in_past_with_literal_date() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2026-01-15
rule was_in_past: event_date in past
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "was_in_past",
        &effective
    ));
}

#[test]
fn in_past_future_date_is_false() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2026-12-25
rule was_in_past: event_date in past
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine,
        "test",
        "was_in_past",
        &effective
    ));
}

#[test]
fn in_future_with_literal_date() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data launch_date: 2026-12-01
rule is_upcoming: launch_date in future
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "is_upcoming",
        &effective
    ));
}

#[test]
fn in_future_past_date_is_false() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data launch_date: 2025-06-01
rule is_upcoming: launch_date in future
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine,
        "test",
        "is_upcoming",
        &effective
    ));
}

#[test]
fn in_past_date_equal_now_is_false() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2026-03-07T12:00:00Z
rule check: event_date in past
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine, "test", "check", &effective
    ));
}

#[test]
fn in_future_date_equal_now_is_false() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2026-03-07T12:00:00Z
rule check: event_date in future
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine, "test", "check", &effective
    ));
}

// =============================================================================
// in past / in future (with tolerance)
// =============================================================================

#[test]
fn in_past_7_days_inside_window() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data delivered: 2026-03-03
rule recent_delivery: delivered in past 7 day
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "recent_delivery",
        &effective
    ));
}

#[test]
fn in_past_7_days_outside_window() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data delivered: 2026-02-15
rule recent_delivery: delivered in past 7 day
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine,
        "test",
        "recent_delivery",
        &effective
    ));
}

#[test]
fn in_future_30_days_inside_window() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data renewal_date: 2026-03-20
rule upcoming_renewal: renewal_date in future 30 day
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "upcoming_renewal",
        &effective
    ));
}

#[test]
fn in_future_30_days_outside_window() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data renewal_date: 2026-06-15
rule upcoming_renewal: renewal_date in future 30 day
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine,
        "test",
        "upcoming_renewal",
        &effective
    ));
}

#[test]
fn in_past_tolerance_at_exact_boundary() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2026-02-28T12:00:00Z
rule check: event in past 7 day
    "#;
    document::plan_all(&mut engine, code).unwrap();
    // now - 7 day = 2026-02-28T12:00:00Z, event == window_start → inclusive
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine, "test", "check", &effective
    ));
}

#[test]
fn in_past_tolerance_with_hours() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2026-03-07T10:00:00Z
rule check: event in past 4 hour
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine, "test", "check", &effective
    ));
}

#[test]
fn in_past_tolerance_with_hours_outside() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event: 2026-03-07T06:00:00Z
rule check: event in past 4 hour
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine, "test", "check", &effective
    ));
}

// =============================================================================
// in calendar year/month/week
// =============================================================================

#[test]
fn in_calendar_year_same_year() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data invoice_date: 2026-06-15
rule current_year_invoice: invoice_date in calendar year
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "current_year_invoice",
        &effective
    ));
}

#[test]
fn in_calendar_year_different_year() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data invoice_date: 2025-06-15
rule current_year_invoice: invoice_date in calendar year
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine,
        "test",
        "current_year_invoice",
        &effective
    ));
}

#[test]
fn in_past_calendar_year() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data invoice_date: 2025-06-15
rule last_year_invoice: invoice_date in past calendar year
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "last_year_invoice",
        &effective
    ));
}

#[test]
fn in_past_calendar_year_two_years_ago_excluded() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data invoice_date: 2024-06-15
rule last_year_invoice: invoice_date in past calendar year
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine,
        "test",
        "last_year_invoice",
        &effective
    ));
}

#[test]
fn in_future_calendar_year() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data target_date: 2027-06-15
rule next_year: target_date in future calendar year
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "next_year",
        &effective
    ));
}

#[test]
fn not_in_calendar_year() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data old_date: 2024-01-01
rule is_not_this_year: old_date not in calendar year
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "is_not_this_year",
        &effective
    ));
}

#[test]
fn not_in_calendar_year_current_year_is_false() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data today_date: 2026-03-07
rule is_not_this_year: today_date not in calendar year
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine,
        "test",
        "is_not_this_year",
        &effective
    ));
}

#[test]
fn in_calendar_month_same_month() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data payment_date: 2026-03-15
rule this_month_payment: payment_date in calendar month
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "this_month_payment",
        &effective
    ));
}

#[test]
fn in_calendar_month_different_month() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data payment_date: 2026-04-01
rule this_month_payment: payment_date in calendar month
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine,
        "test",
        "this_month_payment",
        &effective
    ));
}

#[test]
fn in_past_calendar_month() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data payment_date: 2026-02-15
rule last_month_payment: payment_date in past calendar month
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "last_month_payment",
        &effective
    ));
}

#[test]
fn in_past_calendar_month_cross_year_boundary() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data payment_date: 2025-12-15
rule last_month_payment: payment_date in past calendar month
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 1, 15, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "last_month_payment",
        &effective
    ));
}

#[test]
fn in_future_calendar_month() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data due_date: 2026-04-15
rule next_month_due: due_date in future calendar month
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "next_month_due",
        &effective
    ));
}

#[test]
fn in_calendar_week_same_week() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data meeting_date: 2026-03-02
rule this_week_meeting: meeting_date in calendar week
    "#;
    document::plan_all(&mut engine, code).unwrap();
    // 2026-03-07 is Saturday, ISO week 10 (Mon Mar 2 - Sun Mar 8)
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "this_week_meeting",
        &effective
    ));
}

#[test]
fn in_calendar_week_different_week() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data meeting_date: 2026-03-15
rule this_week_meeting: meeting_date in calendar week
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine,
        "test",
        "this_week_meeting",
        &effective
    ));
}

// =============================================================================
// unless clauses with date sugar
// =============================================================================

unavailable! { "Literal result fields and typed temporal inputs";
#[test]
fn unless_with_in_past() {
    let mut engine = Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data order_date: 2026-03-05
rule shipping_fee: 15
  unless order_date in past 3 day then 0
    "#;
    engine
        .load([(lemma::SourceType::Volatile, code.to_string())])
        .unwrap();
    let effective = make_effective(2026, 3, 7, 12, 0, 0);
    let lit = eval_rule_date(&engine, "test", "shipping_fee", &effective, IndexMap::new());
    if let ValueKind::Number(n) = &lit.value {
        assert_eq!(
            lemma::ValueKind::Number(n.clone())
                .as_decimal_magnitude()
                .unwrap(),
            decimal_lit("0")
        );
    } else {
        panic!("expected Number, got {:?}", lit.value);
    }
}
}

unavailable! { "Literal result fields and typed temporal inputs";
#[test]
fn unless_with_in_past_not_matching() {
    let mut engine = Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data order_date: 2026-02-01
rule shipping_fee: 15
  unless order_date in past 3 day then 0
    "#;
    engine
        .load([(lemma::SourceType::Volatile, code.to_string())])
        .unwrap();
    let effective = make_effective(2026, 3, 7, 12, 0, 0);
    let lit = eval_rule_date(&engine, "test", "shipping_fee", &effective, IndexMap::new());
    if let ValueKind::Number(n) = &lit.value {
        assert_eq!(
            lemma::ValueKind::Number(n.clone())
                .as_decimal_magnitude()
                .unwrap(),
            rust_decimal::Decimal::from(15)
        );
    } else {
        panic!("expected Number, got {:?}", lit.value);
    }
}
}

#[test]
fn unless_with_in_calendar_year() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data hire_date: 2026-01-15
rule is_new_hire: false
  unless hire_date in calendar year then true
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "is_new_hire",
        &effective
    ));
}

#[test]
fn unless_with_not_in_calendar_year() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data hire_date: 2024-06-01
rule needs_recertification: false
  unless hire_date not in calendar year then true
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "needs_recertification",
        &effective
    ));
}

// =============================================================================
// combined conditions
// =============================================================================

#[test]
fn date_sugar_combined_with_and() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data order_date: 2026-03-05
data is_premium: true
rule qualifies: order_date in past 7 day and is_premium
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "qualifies",
        &effective
    ));
}

#[test]
fn date_sugar_combined_with_and_false() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data order_date: 2026-03-05
data is_premium: false
rule qualifies: order_date in past 7 day and is_premium
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine,
        "test",
        "qualifies",
        &effective
    ));
}

unavailable! { "Literal result fields and typed temporal inputs";
#[test]
fn multiple_date_sugar_in_unless_chain() {
    let mut engine = Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2026-03-05
rule status: "unknown"
  unless event_date in past then "completed"
  unless event_date in future then "upcoming"
  unless event_date in past 3 day then "recently_completed"
    "#;
    engine
        .load([(lemma::SourceType::Volatile, code.to_string())])
        .unwrap();
    let effective = make_effective(2026, 3, 7, 12, 0, 0);
    let lit = eval_rule_date(&engine, "test", "status", &effective, IndexMap::new());
    if let ValueKind::Text(s) = &lit.value {
        assert_eq!(s.as_ref(), "recently_completed");
    } else {
        panic!("expected Text, got {:?}", lit.value);
    }
}
}

// =============================================================================
// data binding with date sugar
// =============================================================================

#[test]
fn in_past_with_data_binding() {
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: date
rule was_recent: event_date in past 7 day
    "#;
    let engine = document::load_ok(code);
    let answer = engine
        .evaluate(
            "test",
            "2026",
            lemma_engine::data! {
                "std.now":lemma_engine::InputValue::Date("2026-03-07T12:00:00Z".into()),
                "event_date":lemma_engine::InputValue::Date("2026-03-05".into())
            },
        )
        .unwrap();
    assert!(matches!(
        answer["was_recent"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn in_past_with_data_binding_outside_window() {
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: date
rule was_recent: event_date in past 7 day
    "#;
    let engine = document::load_ok(code);
    let answer = engine
        .evaluate(
            "test",
            "2026",
            lemma_engine::data! {
                "std.now":lemma_engine::InputValue::Date("2026-03-07T12:00:00Z".into()),
                "event_date":lemma_engine::InputValue::Date("2026-01-01".into())
            },
        )
        .unwrap();
    assert!(matches!(
        answer["was_recent"].value(),
        Some(lemma_engine::Value::Boolean(false))
    ));
}

// =============================================================================
// timezone-aware evaluation
// =============================================================================

#[test]
fn in_past_timezone_aware() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2026-03-07T00:00:00Z
rule check: event_date in past
    "#;
    document::plan_all(&mut engine, code).unwrap();
    // effective is 2026-03-07T01:00:00+02:00 = 2026-03-06T23:00:00Z
    // event (UTC midnight Mar 7) is AFTER effective (UTC 23:00 Mar 6)
    let effective = "2026-03-07T01:00:00+02:00".to_string();
    assert!(!document::boolean_with_clock(
        &engine, "test", "check", &effective
    ));
}

#[test]
fn in_calendar_year_with_timezone_boundary() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2026-12-31T23:00:00Z
rule check: event_date in calendar year
    "#;
    document::plan_all(&mut engine, code).unwrap();
    // effective timezone is +05:00; year boundary ends at 2026-12-31T23:59:59.999999+05:00
    // = 2026-12-31T18:59:59.999999 UTC
    // event is 2026-12-31T23:00:00 UTC which is past the boundary
    let effective = "2026-06-15T12:00:00+05:00".to_string();
    assert!(!document::boolean_with_clock(
        &engine, "test", "check", &effective
    ));
}

// =============================================================================
// type checking errors
// =============================================================================

#[test]
fn number_in_past_is_planning_error() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
rule bad: 5 in past
"#;
    let err =
        document::plan_all(&mut engine, code).expect_err("number in past must be planning Error");
    let combined = err.to_string();
    assert!(
        combined.contains("requires a date expression"),
        "got: {combined}"
    );
}

#[test]
fn text_in_past_calendar_week_is_planning_error() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
rule bad: "x" in past calendar week
"#;
    let err = document::plan_all(&mut engine, code)
        .expect_err("text in calendar sugar must be planning Error");
    let combined = err.to_string();
    assert!(
        combined.contains("Calendar sugar requires a date expression"),
        "got: {combined}"
    );
}

// =============================================================================
// calendar month edge cases
// =============================================================================

#[test]
fn in_calendar_month_february_leap_year() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data payment_date: 2024-02-29
rule this_month: payment_date in calendar month
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2024, 2, 15, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine,
        "test",
        "this_month",
        &effective
    ));
}

#[test]
fn in_calendar_month_last_day_of_31_day_month() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2026-03-31T23:59:59Z
rule check: event_date in calendar month
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 1, 0, 0, 0);
    assert!(document::boolean_with_clock(
        &engine, "test", "check", &effective
    ));
}

#[test]
fn in_calendar_month_first_of_next_month_excluded() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2026-04-01T00:00:00Z
rule check: event_date in calendar month
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 15, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine, "test", "check", &effective
    ));
}

// =============================================================================
// calendar week edge cases
// =============================================================================

#[test]
fn in_calendar_week_monday_boundary() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2026-03-02T00:00:00Z
rule check: event_date in calendar week
    "#;
    document::plan_all(&mut engine, code).unwrap();
    // 2026-03-07 is Saturday, week Mon Mar 2 - Sun Mar 8
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine, "test", "check", &effective
    ));
}

#[test]
fn in_calendar_week_sunday_boundary() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2026-03-08T23:59:59Z
rule check: event_date in calendar week
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine, "test", "check", &effective
    ));
}

#[test]
fn in_calendar_week_next_monday_excluded() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2026-03-09T00:00:00Z
rule check: event_date in calendar week
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 3, 7, 12, 0, 0);
    assert!(!document::boolean_with_clock(
        &engine, "test", "check", &effective
    ));
}

// =============================================================================
// year boundary edge cases
// =============================================================================

#[test]
fn in_calendar_year_jan_1_boundary() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2026-01-01T00:00:00Z
rule check: event_date in calendar year
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 6, 15, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine, "test", "check", &effective
    ));
}

#[test]
fn in_past_calendar_year_boundary_last_day() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2025-12-31T23:59:59Z
rule check: event_date in past calendar year
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 1, 1, 0, 0, 0);
    assert!(document::boolean_with_clock(
        &engine, "test", "check", &effective
    ));
}

#[test]
fn in_past_calendar_year_boundary_first_day() {
    let mut engine = lemma_engine::Engine::new();
    let code = r#"
spec test
uses lemma std
rule now: std.now
data event_date: 2025-01-01T00:00:00Z
rule check: event_date in past calendar year
    "#;
    document::plan_all(&mut engine, code).unwrap();
    let effective = document::instant(2026, 6, 15, 12, 0, 0);
    assert!(document::boolean_with_clock(
        &engine, "test", "check", &effective
    ));
}
