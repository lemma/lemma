#![cfg(feature = "compiler")]

//! Effective dates are explicit and resolved without consulting the system clock.
use lemma_engine::{Engine, Error};
fn engine() -> Engine {
    let mut engine = Engine::new();
    engine.load("spec calendar\nrule leap_year: true").unwrap();
    engine
}
#[test]
fn invalid_effective_string_must_error_not_default_to_now() {
    assert!(matches!(
        engine().plan("calendar").unwrap().show("not-a-datetime"),
        Err(Error::Parse(_))
    ));
}
#[test]
fn empty_effective_is_rejected() {
    assert!(matches!(
        engine().plan("calendar").unwrap().show(""),
        Err(Error::Parse(_))
    ));
}
#[test]
fn whitespace_effective_is_rejected() {
    assert!(matches!(
        engine().plan("calendar").unwrap().show("   "),
        Err(Error::Parse(_))
    ));
}
#[test]
fn date_only_effective_is_utc_midnight_instant() {
    assert_boundary("2020-01-01", "2020-01-01T00:00:00Z");
}
#[test]
fn year_only_effective_is_jan_first_utc_midnight() {
    assert_boundary("2025", "2025-01-01T00:00:00Z");
}
#[test]
fn year_month_effective_is_first_of_month_utc_midnight() {
    assert_boundary("2025-03", "2025-03-01T00:00:00Z");
}
#[test]
fn datetime_effective_keeps_the_offset_adjusted_instant() {
    assert_boundary("2025-03-04T14:30:00+02:00", "2025-03-04T12:30:00Z");
}
#[test]
fn invalid_effective_is_parse_error() {
    assert!(matches!(
        engine().plan("calendar").unwrap().show("garbage"),
        Err(Error::Parse(_))
    ));
}

fn assert_boundary(literal: &str, utc: &str) {
    let next = utc.replace("Z", ".000001Z");
    let mut engine = Engine::new();
    engine.load(&format!("spec calendar\nrule period: 0\nspec calendar {utc}\nrule period: 1\nspec calendar {next}\nrule period: 2")).unwrap();
    let plan = engine.plan("calendar").unwrap();
    assert_eq!(
        plan.evaluate(literal, "2026", lemma_engine::data! {})
            .unwrap()["period"],
        1
    );
    assert_eq!(
        plan.evaluate(next.as_str(), "2026", lemma_engine::data! {})
            .unwrap()["period"],
        2
    );
}
