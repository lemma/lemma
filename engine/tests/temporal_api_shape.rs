#![cfg(feature = "compiler")]

//! Declarations preserve authored date precision. Selected plans expose an instant,
//! and evaluated values keep exact numbers alongside a formatted explanation.
use lemma_engine::{
    data,
    parsing::{PrimitiveKind, TypeConstraintCommand},
    Engine,
};
use serde_json::{json, to_value};

fn load(code: &str, file: &str) -> Engine {
    let mut engine = Engine::new();
    engine.load((file, code)).unwrap();
    engine
}
const TWO_VERSION_SPEC: &str = r#"
spec policy 2024-01-01
data amount: number
rule ok: amount

spec policy 2025-06-01
data amount: number
rule ok: amount * 2
"#;

const SINGLE_VERSION_SPEC: &str = r#"
spec solo 2024-01-01
data amount: number
rule ok: amount
"#;

const TEMPORAL_BOUNDS_SPEC: &str = r#"
spec bounds
data start: date
  -> minimum 2020-01-01
  -> maximum 2030-12-31
data when: time
  -> minimum 09:00:00
  -> maximum 17:00:00
rule the_start: start
rule the_when: when
"#;

const DATE_RANGE_VALUE_SPEC: &str = r#"
spec ranges
data window: 2020-01-01...2030-12-31
data shift: 09:00:00...17:00:00
rule the_window: window
rule the_shift: shift
"#;

const DATE_TIME_RULE_SPEC: &str = r#"
spec temporal_rules
data d: 2025-03-04
data t: 12:30:45
rule the_date: d
rule the_time: t
"#;

#[test]
fn show_effective_fields_are_json_strings() {
    let engine = load(TWO_VERSION_SPEC, "policy.lemma");
    for (instant, expected) in [
        ("2024-06-01", "2024-01-01"),
        ("2025-05-31T23:59:59.999999Z", "2024-01-01"),
        ("2025-06-01", "2025-06-01"),
    ] {
        let plan = engine.plan("policy", instant).unwrap();
        let start = plan.show().declaration.effective_from.as_ref().unwrap();
        assert_eq!(to_value(start).unwrap(), expected);
    }
}

#[test]
fn latest_version_has_no_end_boundary() {
    let engine = load(TWO_VERSION_SPEC, "policy.lemma");
    for instant in ["2025-07-01", "9999-12-31"] {
        let plan = engine.plan("policy", instant).unwrap();
        let last = engine.specs().last().unwrap();
        assert_eq!(plan.show().location, last.location);
        assert_eq!(
            to_value(last.declaration.effective_from.as_ref()).unwrap(),
            "2025-06-01"
        );
    }
}

#[test]
fn specs_temporal_fields_are_json_strings() {
    let engine = load(TWO_VERSION_SPEC, "policy.lemma");
    let versions = engine
        .specs()
        .map(|spec| {
            (
                &spec.declaration.name,
                spec.declaration.effective_from.as_ref(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        to_value(versions).unwrap(),
        json!([["policy", "2024-01-01"], ["policy", "2025-06-01"]])
    );
}

#[test]
fn rule_result_date_and_time_are_json_strings() {
    let engine = load(DATE_TIME_RULE_SPEC, "temporal_rules.lemma");
    let plan = engine.plan("temporal_rules", "2025-03-04").unwrap();
    let response = plan.evaluate(data! {}).unwrap();
    for (name, kind, expected) in [
        ("the_date", PrimitiveKind::Date, "2025-03-04"),
        ("the_time", PrimitiveKind::Time, "12:30:45"),
    ] {
        assert_eq!(plan.primitive(name), Some(kind));
        let graph = to_value(response[name].explain().root().unwrap()).unwrap();
        assert_eq!(graph["formatted"], expected);
        assert_eq!(graph["value"], to_value(&response[name]).unwrap()["value"]);
    }
}

#[test]
fn date_and_time_type_bounds_are_json_strings() {
    let engine = load(TEMPORAL_BOUNDS_SPEC, "bounds.lemma");
    let plan = engine.plan("bounds", "2026").unwrap();
    for (name, expected) in [
        ("start", ["2020-01-01", "2030-12-31"]),
        ("when", ["09:00:00", "17:00:00"]),
    ] {
        let bounds = plan.bounds(name).unwrap();
        assert_eq!(
            bounds.iter().map(|b| b.command).collect::<Vec<_>>(),
            [
                TypeConstraintCommand::Minimum,
                TypeConstraintCommand::Maximum
            ]
        );
        for (bound, expected) in bounds.iter().zip(expected) {
            let actual = match &bound.value {
                lemma_engine::parsing::ParsedValue::Time(v) => to_value(v),
                lemma_engine::parsing::ParsedValue::Date(v) => to_value(v),
                other => panic!("expected temporal bound: {other:?}"),
            }
            .unwrap();
            assert_eq!(actual, expected);
        }
    }
}

#[test]
fn date_range_and_time_range_values_have_string_endpoints() {
    let engine = load(DATE_RANGE_VALUE_SPEC, "ranges.lemma");
    let plan = engine.plan("ranges", "2026").unwrap();
    let answer = plan.evaluate(data! {}).unwrap();
    for (name, kind, expected) in [
        (
            "the_window",
            PrimitiveKind::DateRange,
            "2020-01-01...2030-12-31",
        ),
        ("the_shift", PrimitiveKind::TimeRange, "09:00:00...17:00:00"),
    ] {
        assert_eq!(plan.primitive(name), Some(kind));
        let graph = to_value(answer[name].explain().root().unwrap()).unwrap();
        assert_eq!(graph["formatted"], expected);
        assert_eq!(graph["value"]["type"], "range");
        assert_eq!(graph["value"]["value"].as_array().unwrap().len(), 2);
    }
}

#[test]
fn plan_effective_remains_the_selected_instant() {
    let engine = load(SINGLE_VERSION_SPEC, "solo.lemma");
    let effective = "2024-06-15T12:00:00Z";
    let plan = engine.plan("solo", effective).unwrap();
    let response = plan.evaluate(data! {"amount":1}).unwrap();
    assert_eq!(response["ok"], 1);
    assert_eq!(
        plan.effective()
            .to_rfc3339_opts(chrono::SecondsFormat::Secs, true),
        effective
    );
}

#[test]
fn date_granularity_absent_from_api() {
    let engine = load(TWO_VERSION_SPEC, "policy.lemma");
    let plan = engine.plan("policy", "2024-06-01").unwrap();
    assert_eq!(
        to_value(plan.show().declaration.effective_from.as_ref()).unwrap(),
        "2024-01-01"
    );
    let answer = plan.evaluate(data! {"amount":1}).unwrap();
    let json = to_value(&answer).unwrap();
    let exact = json!({"value":{"type":"number","value":{"negative":false,"numerator":"1","denominator":"1"}},"violations":[]});
    assert_eq!(json, json!({"amount":exact,"ok":exact}));
}

#[test]
fn show_carries_only_the_shown_version_window() {
    let engine = load(TWO_VERSION_SPEC, "policy.lemma");
    let first = engine.plan("policy", "2024-06-01").unwrap();
    let last = engine.plan("policy", "2025-06-01").unwrap();
    assert_eq!(engine.specs().count(), 2);
    assert_eq!(first.show().declaration.start_line, 2);
    assert_eq!(last.show().declaration.start_line, 6);
    assert_eq!(first.evaluate(data! {"amount":1}).unwrap()["ok"], 1);
    assert_eq!(last.evaluate(data! {"amount":1}).unwrap()["ok"], 2);
}
