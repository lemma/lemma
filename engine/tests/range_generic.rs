#![cfg(feature = "compiler")]

include!("support/unavailable.rs");
#[path = "support/document.rs"]
pub mod document;
use lemma_engine::InputValue;

unavailable! { fixtures;
use indexmap::IndexMap;
use lemma::{DateGranularity, EvaluateDataValue, ValueKind};
use lemma::{DateTimeValue, Engine, LiteralValue, TimezoneValue};
use std::path::PathBuf;
use std::sync::Arc;

fn source() -> lemma::SourceType {
    lemma::SourceType::Path(Arc::new(PathBuf::from("test.lemma")))
}

fn default_effective() -> DateTimeValue {
    DateTimeValue {
        year: 2026,
        month: 3,
        day: 7,
        hour: 12,
        minute: 0,
        second: 0,
        microsecond: 0,
        timezone: Some(TimezoneValue { offset_minutes: 0 }),
        granularity: DateGranularity::DateTime,
    }
}

fn eval_literal_with_data(
    code: &str,
    spec_name: &str,
    rule_name: &str,
    data: IndexMap<String, EvaluateDataValue>,
) -> LiteralValue {
    let mut engine = Engine::new();
    engine
        .load([(source(), code.to_string())])
        .expect("Should parse and plan");
    let effective = default_effective();
    let response = engine
        .evaluate(
            None,
            spec_name,
            Some(&effective),
            data,
            Some(&[rule_name.to_string()]),
            true,
        )
        .expect("Should evaluate");
    let rule = response
        .results
        .get(rule_name)
        .unwrap_or_else(|| panic!("Rule '{}' not found", rule_name));
    if rule.vetoed {
        panic!(
            "Rule '{}' vetoed: {}",
            rule_name,
            rule.veto_reason.as_deref().unwrap_or("Vetoed")
        );
    }
    rule.explanation
        .as_ref()
        .expect("explanation")
        .result
        .literal_value()
        .expect("BUG: non-vetoed rule missing value")
        .clone()
}

fn eval_literal(code: &str, spec_name: &str, rule_name: &str) -> LiteralValue {
    eval_literal_with_data(code, spec_name, rule_name, IndexMap::new())
}

fn eval_rule(code: &str, spec_name: &str, rule_name: &str) -> String {
    let mut engine = Engine::new();
    engine
        .load([(source(), code.to_string())])
        .expect("Should parse and plan");
    let effective = default_effective();
    let response = engine
        .evaluate(
            None,
            spec_name,
            Some(&effective),
            IndexMap::new(),
            Some(&[rule_name.to_string()]),
            true,
        )
        .expect("Should evaluate");
    response
        .results
        .get(rule_name)
        .unwrap_or_else(|| panic!("Rule '{}' not found", rule_name))
        .result()
        .expect("result")
        .to_string()
}

fn eval_bool(code: &str, spec_name: &str, rule_name: &str) -> bool {
    eval_bool_with_data(code, spec_name, rule_name, IndexMap::new())
}

fn eval_bool_with_data(
    code: &str,
    spec_name: &str,
    rule_name: &str,
    data: IndexMap<String, EvaluateDataValue>,
) -> bool {
    let mut engine = Engine::new();
    engine
        .load([(source(), code.to_string())])
        .expect("Should parse and plan");
    let effective = default_effective();
    let response = engine
        .evaluate(
            None,
            spec_name,
            Some(&effective),
            data,
            Some(&[rule_name.to_string()]),
            true,
        )
        .expect("Should evaluate");
    let rule = response
        .results
        .get(rule_name)
        .unwrap_or_else(|| panic!("Rule '{}' not found", rule_name));
    if rule.vetoed {
        panic!(
            "Rule '{}' vetoed: {}",
            rule_name,
            rule.veto_reason.as_deref().unwrap_or("Vetoed")
        );
    }
    rule.result
        .as_ref()
        .expect("rule result value")
        .boolean
        .expect("boolean rule result")
}

fn expect_plan_error(code: &str, expected_fragment: &str) {
    let mut engine = Engine::new();
    let result = engine.load([(source(), code.to_string())]);
    assert!(result.is_err(), "Expected planning error");
    let combined = result
        .unwrap_err()
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join("; ");
    assert!(
        combined.contains(expected_fragment),
        "Expected error containing '{}', got: {}",
        expected_fragment,
        combined
    );
}

// =============================================================================
// P. Number range
// =============================================================================
}
#[test]
fn p1_containment_inside() {
    let code = r#"spec test
rule ok: 50 in 0...100"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn p2_containment_outside() {
    let code = r#"spec test
rule ok: 150 in 0...100"#;
    assert!(!document::eval_bool(code, "test", "ok"));
}

#[test]
fn p3_containment_at_boundary_left() {
    let code = r#"spec test
rule ok: 0 in 0...100"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn p4_containment_at_boundary_right_excluded() {
    let code = r#"spec test
rule ok: 100 in 0...100"#;
    assert!(!document::eval_bool(code, "test", "ok"));
}

#[test]
fn p4b_containment_just_inside_right_boundary() {
    let code = r#"spec test
rule ok: 99 in 0...100"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn p4c_empty_range_contains_nothing() {
    let code = r#"spec test
rule ok: 5 in 5...5"#;
    assert!(!document::eval_bool(code, "test", "ok"));
}

#[test]
fn p5_containment_negative_range() {
    let code = r#"spec test
rule ok: -25 in -50...50"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn p6_containment_fully_negative() {
    let code = r#"spec test
rule ok: -75 in -100...-50"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn p7_containment_just_outside_left() {
    let code = r#"spec test
rule ok: -1 in 0...100"#;
    assert!(!document::eval_bool(code, "test", "ok"));
}

#[test]
fn p8_span_gte() {
    let code = r#"spec test
rule ok: (0...100) >= 50"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn p9_span_lt() {
    let code = r#"spec test
rule ok: (0...100) < 50"#;
    assert!(!document::eval_bool(code, "test", "ok"));
}

#[test]
fn p10_span_negative_range() {
    let code = r#"spec test
rule ok: (-100...-50) >= 49"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn p11_span_empty_range() {
    let code = r#"spec test
rule ok: (50...50) >= 1"#;
    assert!(!document::eval_bool(code, "test", "ok"));
}

#[test]
fn p12_span_reversed_range_is_absolute() {
    let code = r#"spec test
rule ok: (100...0) >= 50"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn p13_addition_uses_range_size() {
    let code = r#"spec test
rule value: (0...100) + 50"#;
    assert_eq!(
        document::load_ok(code)
            .evaluate("test", "2026-03-07T12:00:00Z", lemma_engine::data! {})
            .expect("evaluate")["value"],
        150
    );
}

#[test]
fn p14_subtraction_uses_range_size() {
    let code = r#"spec test
rule value: (0...100) - 50"#;
    assert_eq!(
        document::load_ok(code)
            .evaluate("test", "2026-03-07T12:00:00Z", lemma_engine::data! {})
            .expect("evaluate")["value"],
        50
    );
}

#[test]
fn p15_chained_arithmetic_uses_range_size() {
    let code = r#"spec test
rule base: 0...100
rule adjusted: base + 50 - 10"#;
    assert_eq!(
        document::load_ok(code)
            .evaluate("test", "2026-03-07T12:00:00Z", lemma_engine::data! {})
            .expect("evaluate")["adjusted"],
        140
    );
}

#[test]
fn p16_negative_addition_uses_range_size() {
    let code = r#"spec test
rule value: (0...100) + -20"#;
    assert_eq!(
        document::load_ok(code)
            .evaluate("test", "2026-03-07T12:00:00Z", lemma_engine::data! {})
            .expect("evaluate")["value"],
        80
    );
}

#[test]
fn p17_comparison_after_range_arithmetic() {
    let code = r#"spec test
rule ok: ((0...100) + 50) >= 149"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn p18_range_through_rules() {
    let code = r#"spec test
data low: number -> suggest 0
data high: number -> suggest 100
data value: number -> suggest 50
rule bounds: low...high
rule check: value in bounds"#;
    let answer = document::load_ok(code)
        .evaluate(
            "test",
            "2026-03-07T12:00:00Z",
            lemma_engine::data! {"low":0,"high":100,"value":50},
        )
        .expect("evaluate");
    assert!(matches!(
        answer["check"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn p19_adjusted_range_through_rules() {
    let code = r#"spec test
data low: 0
data high: 100
data adjustment: 25
rule bounds: low...high
rule adjusted: bounds + adjustment"#;
    assert_eq!(
        document::load_ok(code)
            .evaluate("test", "2026-03-07T12:00:00Z", lemma_engine::data! {})
            .expect("evaluate")["adjusted"],
        125
    );
}

#[test]
fn p20_user_declared() {
    let code = r#"spec test
data bounds: number range -> suggest 0...100
rule check: 50 in bounds"#;
    let answer = document::load_ok(code)
        .evaluate(
            "test",
            "2026-03-07T12:00:00Z",
            lemma_engine::data! {"bounds":0..100},
        )
        .expect("evaluate");
    assert!(matches!(
        answer["check"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn p21_user_declared_dynamic() {
    let code = r#"spec test
data bounds: number range
rule check: 50 in bounds"#;
    let answer = document::load_ok(code)
        .evaluate(
            "test",
            "2026-03-07T12:00:00Z",
            lemma_engine::data! {"bounds":0..100},
        )
        .expect("evaluate");
    assert!(matches!(
        answer["check"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

// =============================================================================
// Q. Measure range
// =============================================================================

#[test]
fn q1_containment_same_unit() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
rule ok: 32 kilogram in 30 kilogram...35 kilogram"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn q2_containment_outside() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
rule ok: 36 kilogram in 30 kilogram...35 kilogram"#;
    assert!(!document::eval_bool(code, "test", "ok"));
}

#[test]
fn q3_containment_cross_unit() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
rule ok: 32000 gram in 30 kilogram...35 kilogram"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn q4_containment_cross_unit_outside() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
rule ok: 29000 gram in 30 kilogram...35 kilogram"#;
    assert!(!document::eval_bool(code, "test", "ok"));
}

#[test]
fn q5_containment_at_boundary_cross_unit() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
rule ok: 30000 gram in 30 kilogram...35 kilogram"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn q5b_containment_at_right_boundary_excluded() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
rule ok: 35 kilogram in 30 kilogram...35 kilogram"#;
    assert!(!document::eval_bool(code, "test", "ok"));
}

#[test]
fn q5c_containment_just_inside_right_boundary() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
rule ok: 34 kilogram in 30 kilogram...35 kilogram"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn q6_span_gte_same_unit() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
rule ok: (30 kilogram...35 kilogram) >= 5 kilogram"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn q7_span_gte_cross_unit() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
rule ok: (30 kilogram...35 kilogram) >= 5000 gram"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn q8_span_lt_cross_unit() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
rule ok: (30 kilogram...35 kilogram) >= 6000 gram"#;
    assert!(!document::eval_bool(code, "test", "ok"));
}

#[test]
fn q9_span_mixed_range_units() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
rule ok: (1000 gram...5 kilogram) >= 4 kilogram"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn q12_subtraction_cross_unit_uses_range_size() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
rule lower_bound: ((30 kilogram...35 kilogram) - 500 gram) >= 4500 gram
rule upper_bound: ((30 kilogram...35 kilogram) - 500 gram) > 4500 gram"#;
    assert!(document::eval_bool(code, "test", "lower_bound"));
    assert!(!document::eval_bool(code, "test", "upper_bound"));
}

#[test]
fn q13_comparison_after_range_arithmetic() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
rule ok: ((30 kilogram...35 kilogram) + 2000 gram) >= 6500 gram"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn q14_range_through_rules() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
data min_weight: 30 kilogram
data max_weight: 35 kilogram
data sample: 32 kilogram
rule acceptable: min_weight...max_weight
rule span_with_allowance: acceptable + 500 gram
rule passes: sample in acceptable
rule margin_ok: span_with_allowance >= 5500 gram"#;
    assert!(document::eval_bool(code, "test", "passes"));
    assert!(document::eval_bool(code, "test", "margin_ok"));
}

#[test]
fn q15_user_declared() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
data acceptable: weight range -> suggest 30 kilogram...35 kilogram
rule check: 32 kilogram in acceptable"#;
    let answer = document::load_ok(code).evaluate("test","2026-03-07T12:00:00Z",lemma_engine::data!{"acceptable": InputValue::Amount(30.into(),"kilogram".into())..InputValue::Amount(35.into(),"kilogram".into())}).expect("evaluate");
    assert!(matches!(
        answer["check"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn q15_mixed_unit_endpoints_gram_to_kilogram() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
data band_low: 3000 gram
data band_high: 35 kilogram
rule band: band_low...band_high
rule inside: 3200 gram in band
rule at_low: 3000 gram in band
rule upper_excluded: 35 kilogram in band"#;
    assert!(document::eval_bool(code, "test", "inside"));
    assert!(document::eval_bool(code, "test", "at_low"));
    assert!(!document::eval_bool(code, "test", "upper_excluded"));
}

#[test]
fn q16_money_named_range() {
    let code = r#"spec test
data money: measure -> unit eur: 1.00
data estimated: money range -> suggest 30 eur...50 eur
rule inside: 40 eur in estimated
rule span: (30 eur...50 eur) >= 20 eur"#;
    let answer = document::load_ok(code).evaluate("test","2026-03-07T12:00:00Z",lemma_engine::data!{"estimated": InputValue::Amount(30.into(),"eur".into())..InputValue::Amount(50.into(),"eur".into())}).expect("evaluate");
    assert!(matches!(
        answer["inside"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(matches!(
        answer["span"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

// =============================================================================
// R. Ratio range
// =============================================================================

#[test]
fn r1_containment_inside() {
    let code = r#"spec test
rule ok: 25% in 10%...50%"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn r2_containment_outside() {
    let code = r#"spec test
rule ok: 75% in 10%...50%"#;
    assert!(!document::eval_bool(code, "test", "ok"));
}

#[test]
fn r3_containment_at_boundary_right_excluded() {
    let code = r#"spec test
rule ok: 50% in 10%...50%"#;
    assert!(!document::eval_bool(code, "test", "ok"));
}

#[test]
fn r3b_containment_just_inside_right_boundary() {
    let code = r#"spec test
rule ok: 49% in 10%...50%"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn r4_containment_zero() {
    let code = r#"spec test
rule ok: 0% in 0%...100%"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn r5_span_gte() {
    let code = r#"spec test
rule ok: (10%...50%) >= 30%"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn r6_span_lt() {
    let code = r#"spec test
rule ok: (10%...50%) >= 50%"#;
    assert!(!document::eval_bool(code, "test", "ok"));
}

#[test]
fn r7_addition_uses_range_size() {
    let code = r#"spec test
rule value: (10%...50%) + 10%"#;
    let answer = document::evaluate(code, "test");
    document::assert_percent(&answer["value"], "50");
}

#[test]
fn r8_subtraction_uses_range_size() {
    let code = r#"spec test
rule value: (10%...50%) - 10%"#;
    let answer = document::evaluate(code, "test");
    document::assert_percent(&answer["value"], "30");
}

#[test]
fn r9_comparison_after_range_arithmetic() {
    let code = r#"spec test
rule ok: ((10%...50%) + 10%) >= 45%"#;
    assert!(document::eval_bool(code, "test", "ok"));
}

#[test]
fn r10_range_through_rules() {
    let code = r#"spec test
data base_discount: 10%
data max_discount: 50%
data customer_discount: 35%
rule discount_range: base_discount...max_discount
rule qualifies: customer_discount in discount_range
rule generous_enough: discount_range >= 30%"#;
    assert!(document::eval_bool(code, "test", "qualifies"));
    assert!(document::eval_bool(code, "test", "generous_enough"));
}

// =============================================================================
// S. Range validation / rejection
// =============================================================================

#[test]
fn s1_date_vs_number() {
    let code = r#"spec test
rule bad: 2024-01-01...100"#;
    document::expect_plan_error(code, "range");
}

#[test]
fn s2_measure_family_mismatch() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
data money: measure -> unit eur: 1.00
rule bad: 30 kilogram...100 eur"#;
    document::expect_plan_error(code, "range");
}

#[test]
fn s3_boolean_range() {
    let code = r#"spec test
rule bad: true...false"#;
    document::expect_plan_error(code, "range");
}

#[test]
fn s4_text_range() {
    let code = r#"spec test
rule bad: "a"..."z""#;
    document::expect_plan_error(code, "range");
}

#[test]
fn s4b_text_type_range() {
    let code = r#"spec test
data label: text
data bad: label range"#;
    document::expect_plan_error(code, "rangeable");
}

#[test]
fn s5_date_vs_duration() {
    let code = r#"spec test
uses lemma std
rule bad: 2024-01-01...7 day"#;
    document::expect_plan_error(code, "range");
}

#[test]
fn s6_number_vs_ratio() {
    let code = r#"spec test
rule bad: 50...50%"#;
    document::expect_plan_error(code, "range");
}

// `(0...100) as number` span semantics: see `range_span_unit_conversion.rs`.

#[test]
fn s8_measure_range_in_months() {
    let code = r#"spec test
data weight: measure -> unit gram: 1 -> unit kilogram: 1000
rule bad: (30 kilogram...35 kilogram) as number"#;
    document::expect_plan_error(code, "as number");
}

#[test]
fn s9_measure_times_number_range() {
    let code = r#"spec test
uses lemma std
data money: measure -> unit eur: 1.00
data rate: measure
  -> unit eur_per_second: eur/second
  -> unit eur_per_hour: eur/hour
data hourly_rate: 50 eur_per_hour
rule bad: hourly_rate * (0...100)"#;
    document::expect_plan_error(code, "range");
}

#[test]
fn range_ellipsis_binds_tighter_than_multiply() {
    // Docs: `rate * a...b` parses as `rate * (a...b)` because `...` binds tighter than `*`.
    // Number × number-range is rejected at planning — proving the range formed first.
    document::expect_plan_error(
        r#"spec test
rule bad: 2 * 0...10"#,
        "range",
    );

    // `(rate * a)...b` makes the product a range endpoint — valid number range.
    let code = r#"spec test
rule ok: (2 * 0)...10
rule width: ((2 * 0)...10) as number"#;
    assert_eq!(document::evaluate(code, "test")["width"], 10);
}
fn named_range_over_element(element_value: &str) -> String {
    format!(
        "spec pricing\ndata price: measure\n  -> unit eur: 1\n  -> {element_value} 5 eur\ndata band: price range\nrule hit: 2 eur in band\n"
    )
}

#[test]
fn named_range_does_not_inherit_element_scalar_suggestion_or_value() {
    for element_value in ["suggest", "with"] {
        let code = named_range_over_element(element_value);
        let engine = document::load_ok(&code);
        let plan = engine
            .plan("pricing", "2026-03-07T12:00:00Z")
            .expect("pricing plan");
        let unbound = plan.evaluate(lemma_engine::data! {}).expect("evaluate");
        let hit = &unbound["hit"];
        assert!(
            hit.value().is_none(),
            "{element_value}: band has no value of its own"
        );
        assert_eq!(
            hit.violations()
                .iter()
                .map(|v| (&v.path[..], &v.requirement))
                .collect::<Vec<_>>(),
            [("band", &lemma_engine::Requirement::Present)],
            "{element_value}"
        );
        assert!(hit.needed().contains("band"));
        let supplied = plan.evaluate(lemma_engine::data!{"band":InputValue::Amount(1.into(), "eur".into())..InputValue::Amount(3.into(), "eur".into())}).expect("evaluate supplied band");
        assert!(
            matches!(
                supplied["hit"].value(),
                Some(lemma_engine::Value::Boolean(true))
            ),
            "{element_value}"
        );
    }
}
