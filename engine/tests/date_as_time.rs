#![cfg(feature = "compiler")]

//! `date as time` and `date in time range` sugar.

#[path = "support/document.rs"]
pub mod document;

fn effective_at(hour: u32, minute: u32) -> String {
    document::instant(2026, 3, 7, hour, minute, 0)
}

fn eval_bool(code: &str, rule: &str, clock: &str) -> bool {
    let data = lemma_engine::data! {
    "std.now":lemma_engine::InputValue::Date(clock.into()),
    "shift":lemma_engine::InputValue::Range(Box::new((lemma_engine::InputValue::Time("09:00".into()),lemma_engine::InputValue::Time("17:00".into()))))
    };
    document::boolean_with_data(&document::load_ok(code), "test", rule, "2026-03-07", data)
}
#[test]
fn now_as_time_projects_clock() {
    let code = r#"spec test
uses lemma std
rule clock: std.now as time"#;
    let out = document::with_clock(code, &effective_at(14, 30))["clock"]
        .format()
        .unwrap()
        .to_owned();
    assert_eq!(out, "14:30:00Z");
}

#[test]
fn date_only_as_time_is_midnight() {
    let code = r#"spec test
rule clock: 2024-06-01 as time"#;
    let out = document::formatted_at(code, "test", "clock", &effective_at(12, 0));
    assert_eq!(out, "00:00:00Z");
}

#[test]
fn datetime_literal_as_time_preserves_the_local_clock() {
    let code = r#"spec test
rule clock: 2024-06-01T09:15:00+02:00 as time"#;
    let out = document::formatted_at(code, "test", "clock", &effective_at(12, 0));
    assert_eq!(out, "09:15:00+02:00");
}

#[test]
fn now_as_time_in_shift() {
    let code = r#"spec test
uses lemma std
data shift: time range
rule in_evening: std.now as time in shift"#;

    assert!(eval_bool(code, "in_evening", &effective_at(12, 0)));
    assert!(!eval_bool(code, "in_evening", &effective_at(18, 0)));
}

#[test]
fn now_in_shift_sugar() {
    let code = r#"spec test
uses lemma std
data shift: time range
rule in_evening: std.now in shift"#;

    assert!(eval_bool(code, "in_evening", &effective_at(12, 0)));
    assert!(!eval_bool(code, "in_evening", &effective_at(18, 0)));
}

#[test]
fn date_literal_in_time_range_uses_midnight() {
    let code = r#"spec test
rule early: 2024-06-01 in 00:00...01:00
rule late: 2024-06-01 in 09:00...17:00"#;
    assert!(document::boolean_at(
        &document::load_ok(code),
        "test",
        "early",
        &effective_at(12, 0)
    ));
    assert!(!document::boolean_at(
        &document::load_ok(code),
        "test",
        "late",
        &effective_at(12, 0)
    ));
}

#[test]
fn time_as_time_is_identity() {
    let code = r#"spec test
rule clock: 09:30:00 as time"#;
    let out = document::formatted_at(code, "test", "clock", &effective_at(12, 0));
    assert_eq!(out, "09:30:00Z");
}

#[test]
fn projection_uses_local_midnight_across_year_boundaries() {
    for (date, clock) in [
        ("2025-01-01T00:15:00+02:00", "00:15:00+02:00"),
        ("2024-12-31T23:15:00-05:00", "23:15:00-05:00"),
        ("2024-06-01T09:15:00Z", "09:15:00Z"),
    ] {
        let code = format!("spec test\nrule clock: {date} as time\nrule same: clock is {clock}");
        let engine = document::load_ok(&code);
        assert!(document::boolean_at(&engine, "test", "same", "2024"));
        assert_eq!(
            document::formatted_at(&code, "test", "clock", "2024"),
            clock
        );
        let answer = document::with_clock(
            "spec test\nuses lemma std\nrule clock: std.now as time",
            date,
        );
        assert_eq!(answer["clock"].format(), Some(clock));
    }
}

#[test]
fn branch_and_import_preserve_the_selected_clock() {
    let code = "spec schedule
data stamp: date
rule clock: stamp as time
spec test
data late: boolean
rule chosen: 2025-01-01T00:15:00+02:00
  unless late then 2024-12-31T23:15:00-05:00
uses schedule -> with stamp: chosen
rule display: schedule.clock";
    let engine = document::load_ok(code);
    for (late, clock) in [(true, "23:15:00-05:00"), (false, "00:15:00+02:00")] {
        let answer = engine
            .evaluate("test", "2024", lemma_engine::data! {"late":late})
            .unwrap();
        assert_eq!(answer["display"].format(), Some(clock));
        assert_eq!(
            answer["display"].explain().root().unwrap().format(),
            Some(clock)
        );
    }
}

#[test]
fn supplied_date_crossing_utc_midnight_compares_as_local_time() {
    let code = "spec test
uses lemma std
rule now: std.now
rule clock: std.now as time
rule same: std.now as time is 00:15:00+02:00
rule next_month: std.now + 1 month
rule current: 2025-01-01 in calendar year";
    let answer = document::with_clock(code, "2025-01-01T00:15:00+02:00");
    assert_eq!(answer["clock"].format(), Some("00:15:00+02:00"));
    assert_eq!(answer["same"].format(), Some("true"));
    assert_eq!(
        answer["next_month"].format(),
        Some("2025-02-01T00:15:00+02:00")
    );
    assert_eq!(answer["current"].format(), Some("true"));
}

#[test]
fn list_items_and_ordered_range_endpoints_keep_their_own_offsets() {
    use lemma_engine::{Engine, InputValue};
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec visit
data stamps: date list
  -> with 2025-01-01T00:15:00+02:00
  -> with 2025-01-01T23:45:00-05:00
data window: date range
  -> with 2025-01-01T23:45:00-05:00...2025-01-01T00:15:00+02:00
rule arrival: (stamps -> first) as time
rule departure: (stamps -> last) as time
rule opening: (lower window) as time
rule closing: (upper window) as time
spec schedule
uses visit
rule start: visit.arrival
rule end_time: visit.closing
"#,
        )
        .unwrap();
    let plan = engine.plan("schedule", "2025").unwrap();
    let answer = plan.evaluate(lemma_engine::data! {}).unwrap();
    for (field, clock) in [
        ("start", "00:15:00+02:00"),
        ("visit.departure", "23:45:00-05:00"),
        ("visit.opening", "00:15:00+02:00"),
        ("end_time", "23:45:00-05:00"),
    ] {
        assert_eq!(answer.get(field).unwrap().format(), Some(clock), "{field}");
    }
    let arrival = || InputValue::Date("2025-03-01T00:45:00+05:30".into());
    let departure = || InputValue::Date("2025-03-01T22:30:00-04:00".into());
    let inputs = lemma_engine::data! {
        "visit.stamps": InputValue::List(vec![arrival(), departure()]),
        "visit.window": InputValue::Range(Box::new((departure(), arrival())))
    };
    let answer = plan.evaluate(inputs).unwrap();
    for field in ["start", "end_time", "visit.window", "visit.departure"] {
        let outcome = answer.get(field).unwrap();
        assert_eq!(
            outcome.explain().root().unwrap().format(),
            outcome.format(),
            "{field}"
        );
    }
    for (field, clock) in [
        ("visit.stamps.1", "2025-03-01T00:45:00+05:30"),
        (
            "visit.window",
            "2025-03-01T00:45:00+05:30...2025-03-01T22:30:00-04:00",
        ),
        ("start", "00:45:00+05:30"),
        ("visit.departure", "22:30:00-04:00"),
        ("visit.opening", "00:45:00+05:30"),
        ("end_time", "22:30:00-04:00"),
    ] {
        assert_eq!(answer.get(field).unwrap().format(), Some(clock), "{field}");
    }
}
