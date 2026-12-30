#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn test_leap_year_feb_29_valid() {
    let code = r#"
spec test
uses lemma units
data leap_date: 2024-02-29
rule check: leap_date
    "#;
    let date: lemma_engine::parsing::DateTimeValue =
        document::formatted(code, "test", "check").parse().unwrap();
    assert_eq!(date.year, 2024);
    assert_eq!(date.month, 2);
    assert_eq!(date.day, 29);
}

#[test]
fn test_leap_year_century_2000() {
    let code = r#"
spec test
uses lemma units
data leap_date: 2000-02-29
rule check: leap_date
    "#;
    let date: lemma_engine::parsing::DateTimeValue =
        document::formatted(code, "test", "check").parse().unwrap();
    assert_eq!(date.year, 2000);
    assert_eq!(date.month, 2);
    assert_eq!(date.day, 29);
}

#[test]
fn test_non_leap_year_century_1900() {
    let code = r#"
spec test
uses lemma units
data start_date: 1900-02-28
rule next_day: start_date + 1 day
    "#;
    let date: lemma_engine::parsing::DateTimeValue = document::formatted(code, "test", "next_day")
        .parse()
        .unwrap();
    assert_eq!(date.year, 1900);
    assert_eq!(date.month, 3);
    assert_eq!(date.day, 1);
}

#[test]
fn test_leap_year_century_2100_not_leap() {
    let code = r#"
spec test
uses lemma units
data start_date: 2100-02-28
rule next_day: start_date + 1 day
    "#;
    let date: lemma_engine::parsing::DateTimeValue = document::formatted(code, "test", "next_day")
        .parse()
        .unwrap();
    assert_eq!(date.year, 2100);
    assert_eq!(date.month, 3);
    assert_eq!(date.day, 1);
}

#[test]
fn test_add_month_with_day_clamp_jan_31_to_feb() {
    let code = r#"
spec test
uses lemma units
data start_date: 2024-01-31
rule next_month: start_date + 1 month
    "#;
    let date: lemma_engine::parsing::DateTimeValue =
        document::formatted(code, "test", "next_month")
            .parse()
            .unwrap();
    assert_eq!(date.year, 2024);
    assert_eq!(date.month, 2);
    assert_eq!(date.day, 29);
}

#[test]
fn test_add_month_with_day_clamp_jan_31_to_feb_non_leap() {
    let code = r#"
spec test
uses lemma units
data start_date: 2023-01-31
rule next_month: start_date + 1 month
    "#;
    let date: lemma_engine::parsing::DateTimeValue =
        document::formatted(code, "test", "next_month")
            .parse()
            .unwrap();
    assert_eq!(date.year, 2023);
    assert_eq!(date.month, 2);
    assert_eq!(date.day, 28);
}

#[test]
fn test_add_year_to_feb_29_leap_to_non_leap() {
    let code = r#"
spec test
uses lemma units
data leap_date: 2024-02-29
rule next_year: leap_date + 1 year
    "#;
    let date: lemma_engine::parsing::DateTimeValue = document::formatted(code, "test", "next_year")
        .parse()
        .unwrap();
    assert_eq!(date.year, 2025);
    assert_eq!(date.month, 2);
    assert_eq!(date.day, 28);
}

#[test]
fn test_add_4_years_to_feb_29_leap_to_leap() {
    let code = r#"
spec test
uses lemma units
data leap_date: 2024-02-29
rule four_years_later: leap_date + 4 year
    "#;
    let date: lemma_engine::parsing::DateTimeValue =
        document::formatted(code, "test", "four_years_later")
            .parse()
            .unwrap();
    assert_eq!(date.year, 2028);
    assert_eq!(date.month, 2);
    assert_eq!(date.day, 29);
}

#[test]
fn test_subtract_months_cross_year_boundary() {
    let code = r#"
spec test
uses lemma units
data start_date: 2024-02-15
rule three_months_ago: start_date - 3 month
    "#;
    let date: lemma_engine::parsing::DateTimeValue =
        document::formatted(code, "test", "three_months_ago")
            .parse()
            .unwrap();
    assert_eq!(date.year, 2023);
    assert_eq!(date.month, 11);
    assert_eq!(date.day, 15);
}

#[test]
fn test_add_months_cross_multiple_years() {
    let code = r#"
spec test
uses lemma units
data start_date: 2023-01-15
rule twenty_months_later: start_date + 20 month
    "#;
    let date: lemma_engine::parsing::DateTimeValue =
        document::formatted(code, "test", "twenty_months_later")
            .parse()
            .unwrap();
    assert_eq!(date.year, 2024);
    assert_eq!(date.month, 9);
    assert_eq!(date.day, 15);
}

#[test]
fn test_subtract_year_from_year_boundary() {
    let code = r#"
spec test
uses lemma units
data start_date: 2024-01-01
rule last_year: start_date - 1 year
    "#;
    let date: lemma_engine::parsing::DateTimeValue = document::formatted(code, "test", "last_year")
        .parse()
        .unwrap();
    assert_eq!(date.year, 2023);
    assert_eq!(date.month, 1);
    assert_eq!(date.day, 1);
}

#[test]
fn test_date_difference_across_leap_year() {
    let code = r#"
spec test
uses lemma units
data start_date: 2024-01-01
data end_date: 2025-01-01
rule days_diff: start_date...end_date as second as number
    "#;
    assert_eq!(document::evaluate(code, "test")["days_diff"], 31_622_400);
}

#[test]
fn test_date_difference_non_leap_year() {
    let code = r#"
spec test
uses lemma units
data start_date: 2023-01-01
data end_date: 2024-01-01
rule days_diff: start_date...end_date as second as number
    "#;
    assert_eq!(document::evaluate(code, "test")["days_diff"], 31_536_000);
}

#[test]
fn test_add_hours_crossing_midnight() {
    let code = r#"
spec test
uses lemma units
data start_datetime: 2024-03-15T22:00:00
rule next_day: start_datetime + 5 hour
    "#;
    let date: lemma_engine::parsing::DateTimeValue = document::formatted(code, "test", "next_day")
        .parse()
        .unwrap();
    assert_eq!(date.year, 2024);
    assert_eq!(date.month, 3);
    assert_eq!(date.day, 16);
    assert_eq!(date.hour, 3);
    assert_eq!(date.minute, 0);
}

#[test]
fn test_subtract_hours_crossing_midnight_backward() {
    let code = r#"
spec test
uses lemma units
data start_datetime: 2024-03-16T02:00:00
rule prev_day: start_datetime - 5 hour
    "#;
    let date: lemma_engine::parsing::DateTimeValue = document::formatted(code, "test", "prev_day")
        .parse()
        .unwrap();
    assert_eq!(date.year, 2024);
    assert_eq!(date.month, 3);
    assert_eq!(date.day, 15);
    assert_eq!(date.hour, 21);
    assert_eq!(date.minute, 0);
}

#[test]
fn test_add_minutes_precise() {
    let code = r#"
spec test
uses lemma units
data start_time: 2024-03-15T10:30:45
rule later: start_time + 90 minute
    "#;
    let date: lemma_engine::parsing::DateTimeValue =
        document::formatted(code, "test", "later").parse().unwrap();
    assert_eq!(date.hour, 12);
    assert_eq!(date.minute, 0);
    assert_eq!(date.second, 45);
}

#[test]
fn test_add_seconds_carry_to_minutes() {
    let code = r#"
spec test
uses lemma units
data start_time: 2024-03-15T10:30:30
rule later: start_time + 90 second
    "#;
    let date: lemma_engine::parsing::DateTimeValue =
        document::formatted(code, "test", "later").parse().unwrap();
    assert_eq!(date.hour, 10);
    assert_eq!(date.minute, 32);
    assert_eq!(date.second, 0);
}

#[test]
fn test_time_arithmetic_crossing_midnight() {
    let code = r#"
spec test
uses lemma units
data evening_time: 23:30:00
rule after_midnight: evening_time + 90 minute
    "#;
    let time: lemma_engine::parsing::TimeValue =
        document::formatted(code, "test", "after_midnight")
            .parse()
            .unwrap();
    assert_eq!(time.hour, 1);
    assert_eq!(time.minute, 0);
    assert_eq!(time.second, 0);
}

#[test]
fn test_time_difference_in_seconds() {
    let code = r#"
spec test
uses lemma units
data start_time: 10:00:00
data end_time: 15:30:00
rule timespan: end_time - start_time
    "#;

    let answer = document::evaluate(code, "test");
    assert_eq!(answer["timespan"].format(), Some("19800 second"));
}

#[test]
fn test_negative_time_difference_in_seconds() {
    let code = r#"
spec test
uses lemma units
data start_time: 15:30:00
data end_time: 10:00:00
rule timespan: end_time - start_time
    "#;

    let answer = document::evaluate(code, "test");
    assert_eq!(answer["timespan"].format(), Some("-19800 second"));
}

#[test]
fn test_add_large_duration_days() {
    let code = r#"
spec test
uses lemma units
data start_date: 2024-01-01
rule later_date: start_date + 1000 day
    "#;
    let date: lemma_engine::parsing::DateTimeValue =
        document::formatted(code, "test", "later_date")
            .parse()
            .unwrap();
    assert_eq!(date.year, 2026);
    assert_eq!(date.month, 9);
    assert_eq!(date.day, 27);
}

#[test]
fn test_fractional_hours() {
    let code = r#"
spec test
uses lemma units
data start_time: 2024-03-15T10:00:00
rule later: start_time + 2.5 hour
    "#;
    let date: lemma_engine::parsing::DateTimeValue =
        document::formatted(code, "test", "later").parse().unwrap();
    assert_eq!(date.hour, 12);
    assert_eq!(date.minute, 30);
    assert_eq!(date.second, 0);
}

#[test]
fn test_datetime_comparison_across_years() {
    let code = r#"
spec test
uses lemma units
data date1: 2023-12-31T23:59:59
data date2: 2024-01-01T00:00:00
rule is_before: date1 < date2
    "#;
    assert!(document::eval_bool(code, "test", "is_before"));
}

#[test]
fn test_month_31_to_30_day_month() {
    let code = r#"
spec test
uses lemma units
data start_date: 2024-03-31
rule april: start_date + 1 month
    "#;
    let date: lemma_engine::parsing::DateTimeValue =
        document::formatted(code, "test", "april").parse().unwrap();
    assert_eq!(date.year, 2024);
    assert_eq!(date.month, 4);
    assert_eq!(date.day, 30);
}

#[test]
fn time_plus_extreme_duration_conversion_fails() {
    let code = r#"
spec test
uses lemma units
data t: 12:00:00+00:00
rule result: t + 9999999999999 second
    "#;
    let answer = document::evaluate(code, "test");
    let sources = answer["result"].violations();
    let [source] = sources.as_slice() else {
        panic!("expected one violation: {:?}", answer["result"]);
    };
    assert_eq!(source.requirement, lemma_engine::Requirement::Stated);
    assert_eq!(source.path, "result");
    assert!(source.message.is_none());
}

#[test]
fn time_minus_extreme_duration_conversion_fails() {
    let code = r#"
spec test
uses lemma units
data t: 12:00:00+00:00
rule result: t - 9999999999999 second
    "#;
    let answer = document::evaluate(code, "test");
    let sources = answer["result"].violations();
    let [source] = sources.as_slice() else {
        panic!("expected one violation: {:?}", answer["result"]);
    };
    assert_eq!(source.requirement, lemma_engine::Requirement::Stated);
    assert_eq!(source.path, "result");
    assert!(source.message.is_none());
}

#[test]
fn time_plus_convertible_duration_time_overflow() {
    // Converts to chrono Duration (fits i64 micros) but overflows Time epoch arithmetic.
    let code = r#"
spec test
uses lemma units
data t: 12:00:00+00:00
rule result: t + 9223372036854 second
    "#;
    let answer = document::evaluate(code, "test");
    let sources = answer["result"].violations();
    let [source] = sources.as_slice() else {
        panic!("expected one violation: {:?}", answer["result"]);
    };
    assert_eq!(source.requirement, lemma_engine::Requirement::Stated);
    assert_eq!(source.path, "result");
    assert!(source.message.is_none());
}

#[test]
fn time_minus_convertible_duration_time_overflow() {
    let code = r#"
spec test
uses lemma units
data t: 12:00:00+00:00
rule result: t - 9223372036854 second
    "#;
    let answer = document::evaluate(code, "test");
    let sources = answer["result"].violations();
    let [source] = sources.as_slice() else {
        panic!("expected one violation: {:?}", answer["result"]);
    };
    assert_eq!(source.requirement, lemma_engine::Requirement::Stated);
    assert_eq!(source.path, "result");
    assert!(source.message.is_none());
}

#[test]
fn date_plus_extreme_duration_conversion_fails() {
    let code = r#"
spec test
uses lemma units
data d: 2024-01-01
rule result: d + 9999999999999 second
    "#;
    let answer = document::evaluate(code, "test");
    let sources = answer["result"].violations();
    let [source] = sources.as_slice() else {
        panic!("expected one violation: {:?}", answer["result"]);
    };
    assert_eq!(source.requirement, lemma_engine::Requirement::Stated);
    assert_eq!(source.path, "result");
    assert!(source.message.is_none());
}

#[test]
fn date_minus_extreme_duration_conversion_fails() {
    let code = r#"
spec test
uses lemma units
data d: 2024-01-01
rule result: d - 9999999999999 second
    "#;
    let answer = document::evaluate(code, "test");
    let sources = answer["result"].violations();
    let [source] = sources.as_slice() else {
        panic!("expected one violation: {:?}", answer["result"]);
    };
    assert_eq!(source.requirement, lemma_engine::Requirement::Stated);
    assert_eq!(source.path, "result");
    assert!(source.message.is_none());
}

#[test]
fn date_plus_convertible_duration_date_overflow() {
    // Converts to chrono Duration (fits i64 micros) but overflows Date arithmetic.
    let code = r#"
spec test
uses lemma units
data d: 2024-01-01
rule result: d + 9223372036854 second
    "#;
    let answer = document::evaluate(code, "test");
    let sources = answer["result"].violations();
    let [source] = sources.as_slice() else {
        panic!("expected one violation: {:?}", answer["result"]);
    };
    assert_eq!(source.requirement, lemma_engine::Requirement::Stated);
    assert_eq!(source.path, "result");
    assert!(source.message.is_none());
}

#[test]
fn date_minus_convertible_duration_date_overflow() {
    let code = r#"
spec test
uses lemma units
data d: 2024-01-01
rule result: d - 9223372036854 second
    "#;
    let answer = document::evaluate(code, "test");
    let sources = answer["result"].violations();
    let [source] = sources.as_slice() else {
        panic!("expected one violation: {:?}", answer["result"]);
    };
    assert_eq!(source.requirement, lemma_engine::Requirement::Stated);
    assert_eq!(source.path, "result");
    assert!(source.message.is_none());
}

#[test]
fn date_plus_i32_max_months_calendar_offset_too_large() {
    // Fits i32 months, then year*12 + offset overflows i32 — must Veto, not panic.
    let code = r#"
spec test
uses lemma units
data d: 2024-01-01
rule result: d + 2147483647 month
    "#;
    let answer = document::evaluate(code, "test");
    let sources = answer["result"].violations();
    let [source] = sources.as_slice() else {
        panic!("expected one violation: {:?}", answer["result"]);
    };
    assert_eq!(source.requirement, lemma_engine::Requirement::Stated);
    assert_eq!(source.path, "result");
    assert!(source.message.is_none());
}

#[test]
fn date_minus_i32_min_months_calendar_offset_too_large() {
    // Negating i32::MIN overflows — must Veto, not panic.
    let code = r#"
spec test
uses lemma units
data d: 2024-01-01
rule result: d - 2147483648 month
    "#;
    let answer = document::evaluate(code, "test");
    let sources = answer["result"].violations();
    let [source] = sources.as_slice() else {
        panic!("expected one violation: {:?}", answer["result"]);
    };
    assert_eq!(source.requirement, lemma_engine::Requirement::Stated);
    assert_eq!(source.path, "result");
    assert!(source.message.is_none());
}

#[test]
fn date_plus_huge_years_calendar_offset_too_large() {
    let code = r#"
spec test
uses lemma units
data d: 2024-01-01
rule result: d + 999999999 year
    "#;
    let answer = document::evaluate(code, "test");
    let sources = answer["result"].violations();
    let [source] = sources.as_slice() else {
        panic!("expected one violation: {:?}", answer["result"]);
    };
    assert_eq!(source.requirement, lemma_engine::Requirement::Stated);
    assert_eq!(source.path, "result");
    assert!(source.message.is_none());
}

#[test]
fn test_dec_31_plus_1_month() {
    let code = r#"
spec test
uses lemma units
data start_date: 2023-12-31
rule january: start_date + 1 month
    "#;
    let date: lemma_engine::parsing::DateTimeValue = document::formatted(code, "test", "january")
        .parse()
        .unwrap();
    assert_eq!(date.year, 2024);
    assert_eq!(date.month, 1);
    assert_eq!(date.day, 31);
}

#[test]
fn propagated_calendar_violation_retains_the_imported_rule() {
    let code = r#"spec term
uses lemma units
data start: 9999-12-01
rule expires: start + 1 month

spec policy
uses term
rule renewal: term.expires"#;
    let answer = document::evaluate(code, "policy");
    let renewal = &answer["renewal"];
    let failures = renewal.violations();
    assert_eq!(failures.len(), 1);
    assert_eq!(failures[0].path, "term.expires");
    assert_eq!(failures[0].requirement, lemma_engine::Requirement::Stated);
    let steps = serde_json::to_value(renewal.explain()).unwrap();
    for step in steps["steps"].as_array().unwrap() {
        match step["spec"].as_str().unwrap() {
            "term" => assert_eq!(step["instance"], "term"),
            "policy" => assert_eq!(step["instance"], ""),
            "units" => assert_eq!(step["instance"], "term.units"),
            spec => panic!("unexpected source spec {spec}"),
        }
        for violation in step["violations"].as_array().unwrap() {
            assert_eq!(violation["path"], "term.expires");
        }
    }
}
