#![cfg(feature = "compiler")]

//! Exact ASCII explanation trees for dates_explain (from 05_date_handling).

#[path = "support/explain.rs"]
mod fixture;

use lemma_engine::{data, InputValue, Outcome};

const SPEC: &str = include_str!("fixtures/explain/dates_explain.lemma");

fn explain(rule: &str, effective: &str, current_date: &str) -> Outcome {
    let data = data! {
        "std.now": InputValue::Date(effective.into()),
        "current_date": InputValue::Date(current_date.into()),
        "membership_start": InputValue::Date("2024-01-01".into()),
        "membership_length": InputValue::Amount(1.into(), "year".into()),
    };
    fixture::evaluate(SPEC, "date_handling", rule, data, effective)
}

#[test]
fn membership_active_ascii() {
    let explanation = explain("membership_active", "2024-06-15", "2024-06-15");
    assert!(matches!(
        explanation.value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/dates_membership_active.ascii.txt")
    );
}

#[test]
fn is_urgent_ascii() {
    let explanation = explain("is_urgent", "2024-09-28", "2024-09-28");
    assert!(matches!(
        explanation.value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/dates_is_urgent.ascii.txt")
    );
}

#[test]
fn not_overdue_ascii() {
    let explanation = explain("is_overdue", "2024-11-01", "2024-11-01");
    assert!(matches!(
        explanation.value(),
        Some(lemma_engine::Value::Boolean(false))
    ));
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/dates_not_overdue.ascii.txt")
    );
}

#[test]
fn probation_complete_ascii() {
    let explanation = explain("is_probation_complete", "2024-07-01", "2024-07-01");
    assert!(matches!(
        explanation.value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/dates_probation_complete.ascii.txt")
    );
}

#[test]
fn supplied_date_span_explains_the_two_projected_endpoints_once() {
    let source =
        "spec membership\nuses lemma std\ndata period: date range\nrule days: period as day";
    let data = data! {
        "period": InputValue::Date("2024-06-01".into())..InputValue::Date("2024-06-15".into()),
    };
    let days = fixture::evaluate(source, "membership", "days", data, "2024-06-01");
    assert_eq!(
        days.explain().to_string(),
        concat!(
            "days: 14 day\n",
            "└─ period as day\n",
            "   ├─ period: 2024-06-01T00:00:00Z...2024-06-15T00:00:00Z\n",
            "   └─ 2024-06-15T00:00:00Z − 2024-06-01T00:00:00Z = 1209600 second"
        )
    );
}
