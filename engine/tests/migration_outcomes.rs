#![cfg(feature = "compiler")]
//! Eight formerly vetoed results and two new required inputs from the 0.11.5 sweep.
//! Sources come from cca55a762b8ac306bb52c7517d8a32ef8237c2f7 with the
//! standard import migrated to preserve the local name `units`.
#[path = "support/document.rs"]
pub mod document;
use lemma_engine::runtime::{ExecutionPlan, Input, Requirement, ResultValue, Segment, Value};
use lemma_engine::{compile, data, Engine, ResourceLimits, Selection};
use serde_json::{json, to_value};

fn replay(source: &str, name: &str, rule: &str, display: Option<&str>) -> (Value, ExecutionPlan) {
    let file = format!("{name}.lemma");
    let mut engine = Engine::new();
    engine.load((file.as_str(), source)).unwrap();
    let direct = engine.evaluate(name, "2026", "2026", data! {}).unwrap();
    let result = &direct[rule];
    assert!(result.violations().is_empty(), "{name}.{rule}");
    assert!(result.needed().paths().is_empty(), "{name}.{rule}");
    assert_eq!(result.format(), display, "{name}.{rule}");

    // UTC microseconds since 0001-01-01 at the start of 2026.
    let instant = 63_902_822_400_000_000;
    let bytes = compile(
        &file,
        source,
        Selection {
            repository: None,
            name,
            instant,
        },
        &ResourceLimits::representation(),
    )
    .unwrap()
    .into_bytes()
    .unwrap();
    let plan = ExecutionPlan::from_bytes(&bytes, bytes.len()).unwrap();
    let mut input = Input::default();
    if let Some(clock) = plan.key(&[Segment::Member("now".into())]) {
        input.supply_instant(clock, instant);
    }
    let mut answer = plan.evaluate(input).unwrap();
    let Some(ResultValue::Value(value)) = answer.get(rule).unwrap() else {
        panic!("expected a value for {name}.{rule}")
    };
    assert_eq!(
        to_value(&value).unwrap(),
        to_value(result.value().unwrap()).unwrap(),
        "{name}.{rule}"
    );
    let label = plan.label(rule).unwrap();
    assert!(!answer.trace(label).unwrap().unwrap().is_empty());
    assert!(answer.query(label).unwrap().unwrap().0.ends.is_empty());
    (value, plan)
}

#[test]
fn unavailable_display_scales_leave_exact_amounts() {
    // dynamic_measure_unit_scales.rs lines 502, 943, 1233 and 2780.
    for (source, name, rule, numerator, denominator, dimensions) in [
        (
            include_str!("fixtures/migration/pack_price.lemma"),
            "bedragen",
            "in_usd_ce",
            "8",
            "5",
            &[1, -1][..],
        ),
        (
            include_str!("fixtures/migration/mass_price.lemma"),
            "amounts",
            "in_gbp",
            "2",
            "1",
            &[1, -1],
        ),
        (
            include_str!("fixtures/migration/exchange.lemma"),
            "fx",
            "total",
            "100",
            "1",
            &[1],
        ),
        (
            include_str!("fixtures/migration/empty_sum.lemma"),
            "fx",
            "total",
            "0",
            "1",
            &[1],
        ),
    ] {
        let (amount, _) = replay(source, name, rule, None);
        let Value::Amount(_, units) = &amount else {
            panic!("expected {name}.{rule} to be an amount")
        };
        assert_eq!(
            units.iter().map(|(_, power)| *power).collect::<Vec<_>>(),
            dimensions
        );
        assert_eq!(
            to_value(amount).unwrap()["value"][0],
            json!({"negative":false,"numerator":numerator,"denominator":denominator})
        );
    }
}

#[test]
fn exact_power_exceeds_the_old_decimal_limit() {
    // explanation_parity.rs line 115.
    let expected = format!("1{}", "0".repeat(100));
    let (power, _) = replay(
        include_str!("fixtures/migration/power.lemma"),
        "decimal_limit",
        "huge",
        Some(&expected),
    );
    assert_eq!(
        to_value(power).unwrap(),
        json!({"type":"number","value":{"negative":false,"numerator":expected,"denominator":"1"}})
    );
}

#[test]
fn appended_options_keep_their_own_missing_sources() {
    // options.rs line 1485.
    let (list, plan) = replay(
        include_str!("fixtures/migration/options.lemma"),
        "scale",
        "offered",
        None,
    );
    assert!(matches!(list, Value::List { len: 2 }));
    let mut answer = plan.evaluate(Input::default()).unwrap();
    for (item, path) in [("offered.1", "low"), ("offered.2", "high")] {
        let Some(ResultValue::Violation(violations)) = answer.get(item).unwrap() else {
            panic!("expected unresolved {item}")
        };
        assert_eq!(violations.len(), 1);
        assert_eq!(violations[0].path, path);
        assert_eq!(violations[0].requirement, Requirement::Present);
    }
}

#[test]
fn decisive_disjunctions_keep_their_values() {
    // or_operator.rs lines 193 and 505.
    for (source, name, rule) in [
        (
            include_str!("fixtures/migration/applications.lemma"),
            "applications",
            "accepted",
        ),
        (
            include_str!("fixtures/migration/window.lemma"),
            "dates",
            "r",
        ),
    ] {
        let (decision, _) = replay(source, name, rule, Some("true"));
        assert!(matches!(decision, Value::Boolean(true)));
    }
}

#[test]
fn version_selection_and_a_zero_minimum_still_need_their_inputs() {
    // dynamic_effective.rs line 1022 and dynamic_measure_unit_scales.rs line 353.
    for (source, name, rule, path, requests, unit, numerator, denominator) in [
        (
            include_str!("fixtures/migration/booking_date.lemma"),
            "invoice",
            "fee_in_usd",
            "booking_date",
            ["2026-01-01", "2024-01-01", "2026-01-01"].map(|date| {
                data! {"booking_date": lemma_engine::InputValue::Date(date.into())}
            }),
            "usd",
            125,
            24,
        ),
        (
            include_str!("fixtures/migration/minimum_scale.lemma"),
            "t",
            "rr",
            "x.gewicht",
            [1, 2, 1].map(|weight| data! {"x.gewicht": weight}),
            "kg_per_uur",
            5,
            1,
        ),
    ] {
        let engine = document::load_ok(source);
        let plan = engine.plan(name).unwrap();
        for inputs in requests {
            let missing = plan.evaluate("2026", "2026", data! {}).unwrap();
            assert_eq!(document::present_paths(&missing, rule), [path]);
            assert_eq!(missing[rule].needed().paths(), [path]);

            let supplied = plan.evaluate("2026", "2026", inputs).unwrap();
            document::assert_amount(&supplied[rule], unit, numerator, denominator);
            assert!(supplied[rule].needed().is_empty());
        }
    }
}
