#![cfg(feature = "compiler")]
//! Eight formerly vetoed results and two new required inputs from the 0.11.5 sweep.
//! Sources come from cca55a762b8ac306bb52c7517d8a32ef8237c2f7 with the
//! standard import migrated to preserve the local name `units`.
#[path = "support/document.rs"]
pub mod document;
#[path = "support/migration.rs"]
mod migration;
use lemma_engine::core::math::rationals::from_i64;
use lemma_engine::runtime::{
    ExecutionPlan, Input, ReqVal, Requirement, ResultValue, Segment, Value,
};
use lemma_engine::{data, Engine};
use serde_json::{json, to_value};

fn replay(source: &str, name: &str, rule: &str, display: Option<&str>) -> (Value, ExecutionPlan) {
    let file = format!("{name}.lemma");
    let mut engine = Engine::new();
    engine.load((file.as_str(), source)).unwrap();
    let direct = engine.evaluate(name, "2026", "2026", data! {}).unwrap();
    let result = &direct[rule];
    assert!(result.violations().is_empty(), "{name}.{rule}");
    assert!(result.open().paths().is_empty(), "{name}.{rule}");
    assert_eq!(result.format(), display, "{name}.{rule}");

    let plan = migration::saved_plan(source, name);
    let mut input = Input::default();
    if let Some(clock) = plan.key(&[Segment::Member("now".into())]) {
        input.supply_instant(clock, migration::START_2026);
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
fn an_amount_without_a_size_for_its_unit_shows_another_unit() {
    // dynamic_measure_unit_scales.rs lines 502, 943, 1233 and 2780.
    for (source, name, rule, shown, numerator, denominator, dimensions) in [
        (
            include_str!("fixtures/migration/pack_price.lemma"),
            "bedragen",
            "in_usd_ce",
            "1.6 eur_per_kg",
            "8",
            "5",
            &[1, -1][..],
        ),
        (
            include_str!("fixtures/migration/mass_price.lemma"),
            "amounts",
            "in_gbp",
            "2 eur_per_kg",
            "2",
            "1",
            &[1, -1],
        ),
        (
            include_str!("fixtures/migration/exchange.lemma"),
            "fx",
            "total",
            "100 eur",
            "100",
            "1",
            &[1],
        ),
        (
            include_str!("fixtures/migration/empty_sum.lemma"),
            "fx",
            "total",
            "0 gbp",
            "0",
            "1",
            &[1],
        ),
    ] {
        let (amount, _) = replay(source, name, rule, Some(shown));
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
fn version_selection_still_needs_its_input() {
    // dynamic_effective.rs line 1022.
    const START_2024: u64 = 63_839_664_000_000_000;
    for (source, name, rule, path, requests, unit, numerator, denominator) in [(
        include_str!("fixtures/migration/booking_date.lemma"),
        "invoice",
        "fee_in_usd",
        "booking_date",
        [
            ("2026-01-01", migration::START_2026),
            ("2024-01-01", START_2024),
            ("2026-01-01", migration::START_2026),
        ]
        .map(|(date, instant)| {
            let mut input = Input::default();
            let value = input.instant(instant);
            (
                data! {"booking_date": lemma_engine::InputValue::Date(date.into())},
                input,
                value,
            )
        }),
        "usd",
        125,
        24,
    )] {
        let mut engine = Engine::new();
        let file = format!("{name}.lemma");
        document::plan_all(&mut engine, (file.as_str(), source)).unwrap();
        let plan = engine.plan(name).unwrap();
        let saved = migration::saved_plan(source, name);
        let key = saved
            .key(&lemma_engine::runtime::segments(path).unwrap())
            .unwrap();
        let mandatory = migration::pending(&saved, rule, path, &[]);
        assert!(mandatory);
        for (inputs, mut input, value) in requests {
            let missing = plan.evaluate("2026", "2026", data! {}).unwrap();
            assert_eq!(document::present_paths(&missing, rule), [path]);
            assert_eq!(missing[rule].open().paths(), [path]);

            let supplied = plan.evaluate("2026", "2026", inputs).unwrap();
            document::assert_amount(&supplied[rule], unit, numerator, denominator);
            assert!(supplied[rule].open().is_empty());

            input.supply(key.clone(), value);
            let mut answer = saved.evaluate(input).unwrap();
            let Some(ResultValue::Value(value)) = answer.get(rule).unwrap() else {
                panic!("expected {name}.{rule} to have a value")
            };
            assert_eq!(
                to_value(value).unwrap(),
                to_value(supplied[rule].value().unwrap()).unwrap()
            );
            let label = saved.label(rule).unwrap();
            let (needed, known) = answer.query(label).unwrap().unwrap();
            assert!(needed.ends.is_empty());
            assert!(known.spells(&key));
            assert_eq!(migration::pending(&saved, rule, path, &[]), mandatory);
        }
    }
}

#[test]
fn a_zero_minimum_in_a_unit_sized_by_data_needs_no_size() {
    // dynamic_measure_unit_scales.rs line 353.
    let source = include_str!("fixtures/migration/minimum_scale.lemma");
    let answer = document::load_ok(source)
        .evaluate("t", "2026", "2026", data! {})
        .unwrap();
    document::assert_amount(&answer["rr"], "kg_per_uur", 5, 1);
    assert!(answer["rr"].open().is_empty());

    let saved = migration::saved_plan(source, "t");
    let mut answer = saved.evaluate(Input::default()).unwrap();
    assert!(matches!(
        answer.get("rr").unwrap(),
        Some(ResultValue::Value(_))
    ));
}

#[test]
fn a_lookup_key_can_supply_a_projected_price_only_when_the_menu_has_rows() {
    // show_row_needed_by_rules.rs line 124. A request can replace the default
    // empty menu, but extending a request cannot replace a fallback.
    let source = include_str!("fixtures/migration/coffee.lemma");
    let engine = document::load_ok(source);
    let direct = engine.plan("coffee").unwrap();
    let saved = migration::saved_plan(source, "coffee");
    let label = saved.label("selected_price").unwrap();
    let ordered = saved.key(&[Segment::Member("ordered".into())]).unwrap();
    for populated in [false, true, false] {
        let mut input = Input::default();
        let data = if populated {
            input.set(&saved, "menu", ReqVal::Rows(1)).unwrap();
            input
                .set(
                    &saved,
                    "menu.1.drink",
                    ReqVal::Text("latte".chars().map(u32::from).collect()),
                )
                .unwrap();
            input
                .set(&saved, "menu.1.price", ReqVal::Num(from_i64(3)))
                .unwrap();
            data! {"menu":[{"drink":"latte","price":3}]}
        } else {
            data! {}
        };
        let answer = direct.evaluate("2026", "2026", data).unwrap();
        let expected = if populated { &["ordered"][..] } else { &[] };
        assert_eq!(answer["selected_price"].open().paths(), expected);
        let mut replayed = saved.evaluate(input).unwrap();
        let Some(ResultValue::Violation(causes)) = replayed.get("selected_price").unwrap() else {
            panic!("expected a missing drink selection")
        };
        assert_eq!(
            to_value(answer["selected_price"].violations()).unwrap(),
            to_value(&causes).unwrap()
        );
        assert_eq!(causes.len(), 1);
        assert_eq!(causes[0].path, "ordered");
        assert_eq!(causes[0].requirement, Requirement::Present);
        assert!(!replayed.trace(label).unwrap().unwrap().is_empty());
        assert_eq!(
            replayed.query(label).unwrap().unwrap().0.spells(&ordered),
            populated
        );
    }
    let complete = direct
        .evaluate(
            "2026",
            "2026",
            data! {"menu":[{"drink":"latte","price":3}], "ordered":"latte"},
        )
        .unwrap();
    assert_eq!(complete["selected_price"], 3);
}
