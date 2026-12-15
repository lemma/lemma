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
        engine().plan("calendar", "not-a-datetime"),
        Err(Error::Parse(_))
    ));
}
#[test]
fn empty_effective_is_rejected() {
    assert!(matches!(
        engine().plan("calendar", ""),
        Err(Error::Parse(_))
    ));
}
#[test]
fn whitespace_effective_is_rejected() {
    assert!(matches!(
        engine().plan("calendar", "   "),
        Err(Error::Parse(_))
    ));
}
#[test]
fn date_only_effective_is_utc_midnight_instant() {
    let plan = engine().plan("calendar", "2020-01-01").unwrap();
    assert_eq!(
        plan.effective()
            .to_rfc3339_opts(chrono::SecondsFormat::AutoSi, true),
        "2020-01-01T00:00:00Z"
    );
}
#[test]
fn year_only_effective_is_jan_first_utc_midnight() {
    let plan = engine().plan("calendar", "2025").unwrap();
    assert_eq!(
        plan.effective()
            .to_rfc3339_opts(chrono::SecondsFormat::AutoSi, true),
        "2025-01-01T00:00:00Z"
    );
}
#[test]
fn year_month_effective_is_first_of_month_utc_midnight() {
    let plan = engine().plan("calendar", "2025-03").unwrap();
    assert_eq!(
        plan.effective()
            .to_rfc3339_opts(chrono::SecondsFormat::AutoSi, true),
        "2025-03-01T00:00:00Z"
    );
}
#[test]
fn datetime_effective_keeps_the_offset_adjusted_instant() {
    let plan = engine()
        .plan("calendar", "2025-03-04T14:30:00+02:00")
        .unwrap();
    assert_eq!(
        plan.effective()
            .to_rfc3339_opts(chrono::SecondsFormat::AutoSi, true),
        "2025-03-04T12:30:00Z"
    );
}
#[test]
fn invalid_effective_is_parse_error() {
    assert!(matches!(
        engine().plan("calendar", "garbage"),
        Err(Error::Parse(_))
    ));
}
