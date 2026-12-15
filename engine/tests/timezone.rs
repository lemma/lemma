#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn test_timezone_comparison_same_instant() {
    let code = r#"
spec test
uses lemma std
data time_nyc: 2024-03-15T10:00:00-05:00
data time_london: 2024-03-15T15:00:00+00:00
rule are_equal: time_nyc is time_london
    "#;
    assert!(document::eval_bool(code, "test", "are_equal"));
}

#[test]
fn test_timezone_comparison_different_instants() {
    let code = r#"
spec test
uses lemma std
data time_nyc: 2024-03-15T10:00:00-05:00
data time_tokyo: 2024-03-15T10:00:00+09:00
rule nyc_is_later: time_nyc > time_tokyo
    "#;
    assert!(document::eval_bool(code, "test", "nyc_is_later"));
}

#[test]
fn test_timezone_arithmetic_preserved() {
    let code = r#"
spec test
uses lemma std
data start_time: 2024-03-15T10:00:00+01:00
rule later: start_time + 2 hour
    "#;
    assert_eq!(
        document::formatted(code, "test", "later"),
        "2024-03-15T12:00:00+01:00"
    );
}

// Note: Z notation parsing has issues in current grammar
// Using +00:00 is more reliable

#[test]
fn test_negative_timezone_offset() {
    let code = r#"
spec test
uses lemma std
data west_coast: 2024-03-15T09:00:00-08:00
rule later: west_coast + 3 hour
    "#;
    assert_eq!(
        document::formatted(code, "test", "later"),
        "2024-03-15T12:00:00-08:00"
    );
}

#[test]
fn test_timezone_crossing_midnight() {
    let code = r#"
spec test
uses lemma std
data evening: 2024-03-15T23:00:00+05:30
rule next_day: evening + 2 hour
    "#;
    assert_eq!(
        document::formatted(code, "test", "next_day"),
        "2024-03-16T01:00:00+05:30"
    );
}

#[test]
fn test_timezone_date_difference() {
    let code = r#"
spec test
uses lemma std
data time1: 2024-03-15T10:00:00-05:00
data time2: 2024-03-15T16:00:00+01:00
rule hours_diff: time1...time2 as hour as number
    "#;
    assert_eq!(document::evaluate(code, "test")["hours_diff"], 0);
}

#[test]
fn test_timezone_45_minute_offset() {
    let code = r#"
spec test
uses lemma std
data nepal_time: 2024-03-15T14:30:00+05:45
rule preserved: nepal_time
    "#;
    assert_eq!(
        document::formatted(code, "test", "preserved"),
        "2024-03-15T14:30:00+05:45"
    );
}

#[test]
fn test_negative_half_hour_offset_is_same_instant_as_utc() {
    let code = r#"
spec test
data st_johns: 2024-01-01T12:00:00-03:30
data utc: 2024-01-01T15:30:00+00:00
rule same_instant: st_johns is utc
    "#;
    assert!(document::eval_bool(code, "test", "same_instant"));
}

#[test]
fn test_negative_half_hour_offset_arithmetic_keeps_instant() {
    let code = r#"
spec test
uses lemma std
data marquesas: 2024-01-01T12:00:00-09:30
data utc: 2024-01-01T22:30:00+00:00
rule same_instant: marquesas + 1 hour is utc
    "#;
    assert!(document::eval_bool(code, "test", "same_instant"));
}

#[test]
fn test_negative_offset_below_one_hour_keeps_sign() {
    let code = r#"
spec test
data behind: 2024-01-01T12:00:00-00:30
data utc: 2024-01-01T12:30:00+00:00
rule same_instant: behind is utc
    "#;
    assert!(document::eval_bool(code, "test", "same_instant"));
}

#[test]
fn test_negative_offset_below_one_hour_displays_sign() {
    let code = r#"
spec test
data behind: 2024-01-01T12:00:00-00:30
rule kept: behind
    "#;
    assert_eq!(
        document::formatted(code, "test", "kept"),
        "2024-01-01T12:00:00-00:30"
    );
}

// Note: Time literals with timezones are not supported by chrono parser
// (time-only strings can't be parsed with timezone offsets)
// Use full datetime if timezone is needed

#[test]
fn test_extreme_western_timezone() {
    let code = r#"
spec test
uses lemma std
data hawaii: 2024-03-15T12:00:00-10:00
rule later: hawaii + 1 hour
    "#;
    assert_eq!(
        document::formatted(code, "test", "later"),
        "2024-03-15T13:00:00-10:00"
    );
}

#[test]
fn test_extreme_eastern_timezone() {
    let code = r#"
spec test
uses lemma std
data kiribati: 2024-03-15T12:00:00+14:00
rule earlier: kiribati - 1 hour
    "#;
    assert_eq!(
        document::formatted(code, "test", "earlier"),
        "2024-03-15T11:00:00+14:00"
    );
}
