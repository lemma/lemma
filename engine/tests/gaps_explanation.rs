#![cfg(feature = "compiler")]

//! Exact ASCII for range / ratio+veto / compound-unit / net_salary explain fixtures.

#[path = "support/explain.rs"]
mod fixture;

use fixture::evaluate as explain;
use lemma_engine::{data, InputValue};

#[test]
fn ranges_grade_b_ascii() {
    let data = data! {
        "score": 85,
    };
    let explanation = explain(
        include_str!("fixtures/explain/ranges_explain.lemma"),
        "grading",
        "grade",
        data,
        "2026",
    );
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/ranges_grade_b.ascii.txt")
    );
}

#[test]
fn ranges_in_q1_ascii() {
    let data = data! {
        "hire_date": InputValue::Date("2023-03-15".into()),
    };
    let explanation = explain(
        include_str!("fixtures/explain/ranges_explain.lemma"),
        "employment_window",
        "in_q1_2023",
        data,
        "2026",
    );
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/ranges_in_q1.ascii.txt")
    );
}

#[test]
fn ratio_veto_invalid_ascii() {
    let data = data! {
        "input_value": -5,
    };
    let original = include_str!("fixtures/explain/ratio_veto_explain.lemma");
    let mut engine = lemma_engine::Engine::new();
    engine.load(original).unwrap();
    let error = engine
        .plan("validation", "2026")
        .err()
        .expect("checking a veto is a planning error");
    assert_eq!(error.to_string(),"source-1.lemma:221..230: state the condition that prevents the value and guard the read with unless");
    let guarded = original
        .replace(
            "validated is not veto",
            "input_value >= 0 and input_value <= 1_000",
        )
        .replace(
            "validated is veto",
            "input_value < 0 or input_value > 1_000",
        );
    let explanation = explain(&guarded, "validation", "is_invalid", data, "2026");
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/ratio_veto_invalid.ascii.txt")
    );
    let rejected = explain(
        &guarded,
        "validation",
        "validated",
        data! {"input_value":-5},
        "2026",
    );
    assert_eq!(rejected.explain().to_string(), "validated: Negative values not allowed\n├─ input_value <= 1_000\n│  └─ input_value: -5\n├─ input_value < 0\n│  └─ input_value: -5\n└─ veto\n   └─ veto \"Negative values not allowed\"");
}

#[test]
fn ratio_interest_ascii() {
    let data = data! {
        "principal": 1000,
        "annual_rate": InputValue::Percent(5.into()),
    };
    let explanation = explain(
        include_str!("fixtures/explain/ratio_veto_explain.lemma"),
        "interest",
        "yearly_interest",
        data,
        "2026",
    );
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/ratio_interest.ascii.txt")
    );
}

#[test]
fn compound_total_payment_ascii() {
    let data = data! {
        "hourly_rate": InputValue::Amount(85.into(), "eur_per_hour".into()),
    };
    let explanation = explain(
        include_str!("fixtures/explain/compound_units_explain.lemma"),
        "contractor",
        "total_payment",
        data,
        "2026",
    );
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/compound_total_payment.ascii.txt")
    );
}

#[test]
fn net_salary_month_ascii() {
    let data = data! {
        "gross_salary": InputValue::Amount(3500.into(), "eur".into()),
        "pay_period": "month",
        "income_source": "employment",
        "pension_contribution": InputValue::Amount(0.into(), "eur".into()),
        "payroll_tax_credit": true,
    };
    let explanation = explain(
        include_str!("fixtures/explain/net_salary_explain.lemma"),
        "net_salary",
        "net_salary",
        data,
        "2026-06-01",
    );
    assert_eq!(
        explanation.explain().to_string(),
        include_str!("fixtures/explain/net_salary_month.ascii.txt")
    );
}
