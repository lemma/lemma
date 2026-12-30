#![cfg(feature = "compiler")]

//! Exact arithmetic and arithmetic domain violations.

#[path = "support/document.rs"]
pub mod document;

#[test]
fn literal_division_by_zero_is_planning_error() {
    let code = r#"
        spec exactness
        rule quotient: 1 / 0
    "#;
    assert_eq!(
        document::load_err(code),
        "source-1.lemma:47..52: constant expression divides by zero"
    );
}

#[test]
fn literal_zero_to_negative_power_is_planning_error() {
    let code = r#"
        spec exactness
        rule inverse_of_zero: 0 ^ (-1)
    "#;
    assert_eq!(
        document::load_err(code),
        "source-1.lemma:54..62: constant expression divides by zero"
    );
}

#[test]
fn rationals_with_magnitude_at_two_pow_127_keep_their_sign() {
    let code = r#"
        spec exactness
        data two: number
        rule constant_positive: 2 ^ 127 > 0
        rule constant_quotient: 2 ^ 32767 / 2 ^ 32766
        rule constant_negative: 0 - 2 ^ 127 < 0
        rule data_positive: two ^ 127 > 0
        rule data_quotient: two ^ 32767 / two ^ 32766
        rule data_negative: 0 - two ^ 127 < 0
        rule data_all_ones_exponents: two ^ 255 > 0 and two ^ 1023 > 0 and two ^ 4095 > 0
    "#;
    let response = document::load_ok(code)
        .evaluate("exactness", "2026", "2026", lemma_engine::data! {"two": 2})
        .unwrap();
    for rule in [
        "constant_positive",
        "constant_negative",
        "data_positive",
        "data_negative",
        "data_all_ones_exponents",
    ] {
        assert!(
            matches!(
                response[rule].value(),
                Some(lemma_engine::Value::Boolean(true))
            ),
            "{rule}"
        );
    }
    assert_eq!(response["constant_quotient"], 2);
    assert_eq!(response["data_quotient"], 2);
}

#[test]
fn i128_min_intermediate_divides_without_out_of_memory() {
    let code = r#"
        spec exactness
        data two: number
        rule constant_reciprocal_negative: 1 / (0 - 2 ^ 126 * 2) < 0
        rule data_reciprocal_negative: 1 / (0 - two ^ 126 * two) < 0
    "#;
    let response = document::load_ok(code)
        .evaluate("exactness", "2026", "2026", lemma_engine::data! {"two": 2})
        .unwrap();
    assert!(matches!(
        response["constant_reciprocal_negative"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(matches!(
        response["data_reciprocal_negative"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

fn assert_magnitude_limit(a: &lemma_engine::Answer, rule: &str) {
    let result = &a[rule];
    assert!(result.value().is_none(), "{rule}");
    let v = result.violations();
    assert_eq!(v.len(), 1, "{rule}");
    assert_eq!(
        v[0].requirement,
        lemma_engine::Requirement::WithinExactLimit,
        "{rule}"
    );
}
#[test]
fn constant_beyond_magnitude_limit_is_planning_error() {
    for expression in [
        "2 ^ 1180591620717411303424",
        "2 ^ 32768",
        "2 ^ (0 - 32768)",
        "(1 / 2) ^ 32768",
        "1 / 2 ^ 32768",
        "2 ^ 32767 * 2",
        "2 ^ 32767 + 2 ^ 32767",
        "0 - 2 ^ 32767 - 2 ^ 32767",
        "(2 ^ 32767) / (1 / 2)",
        "x + 2 ^ 32768",
    ] {
        let code = format!("spec exactness\ndata x: number\nrule huge: {expression}\n");
        let mut engine = lemma_engine::Engine::new();
        let err = document::plan_all(&mut engine, &code).unwrap_err();
        let lemma_engine::Error::Source(issue) = err else {
            panic!("expected a constant expression error: {err}")
        };
        let at = issue.source.unwrap();
        let message = issue.message;
        assert_eq!(
            message,
            "constant expression exceeds the exact limit of 32768 bits"
        );
        let offending = match expression {
            "x + 2 ^ 32768" | "1 / 2 ^ 32768" => "2 ^ 32768",
            _ => expression,
        };
        assert_eq!(&code[at.start..at.end], offending);
    }
}

#[test]
fn constant_at_magnitude_limit_and_irrational_constants_load() {
    let code = r#"
        spec exactness
        rule at_limit: 2 ^ 32767 > 1
        rule irrational: 2 ^ 0.5 > 1
    "#;
    let response = document::evaluate(code, "exactness");
    assert!(matches!(
        response["at_limit"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(matches!(
        response["irrational"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn data_power_beyond_magnitude_limit_violates() {
    let a = document::load_ok(
        r#"
        spec exactness
        data years: number
        rule growth: 2 ^ years
    "#,
    )
    .evaluate(
        "exactness",
        "2026",
        "2026",
        lemma_engine::data! {"years":8589934592i64},
    )
    .unwrap();
    assert_magnitude_limit(&a, "growth");
}

#[test]
fn power_at_magnitude_limit_is_exact_and_one_bit_more_violates() {
    let a = document::load_ok(
        r#"
        spec exactness
        data two: number
        rule at_limit: two ^ 32767 > 1
        rule beyond_limit: two ^ 32768 > 1
        rule reciprocal_at_limit: 1 / two ^ 32767 > 0
        rule reciprocal_beyond_limit: 1 / two ^ 32768 > 0
        rule negative_exponent_beyond_limit: two ^ (0 - 32768) > 0
        rule sum_beyond_limit: two ^ 32767 + two ^ 32767 > 1
        rule product_beyond_limit: two ^ 32767 * two > 1
    "#,
    )
    .evaluate("exactness", "2026", "2026", lemma_engine::data! {"two":2})
    .unwrap();
    assert!(matches!(
        a["at_limit"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(matches!(
        a["reciprocal_at_limit"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    for rule in [
        "beyond_limit",
        "reciprocal_beyond_limit",
        "negative_exponent_beyond_limit",
        "sum_beyond_limit",
        "product_beyond_limit",
    ] {
        assert_magnitude_limit(&a, rule);
    }
}

#[test]
fn calendar_add_subtract_beyond_magnitude_limit_violates() {
    let a = document::load_ok(
        r#"
        spec exactness
        uses lemma units
        data two: number
        rule big: two ^ 32767 * 1 month
        rule at_limit: big + 1 month > big
        rule sum_beyond_limit: big + big
        rule difference_beyond_limit: 0 month - big - big
    "#,
    )
    .evaluate("exactness", "2026", "2026", lemma_engine::data! {"two":2})
    .unwrap();
    assert!(matches!(
        a["at_limit"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert_magnitude_limit(&a, "sum_beyond_limit");
    assert_magnitude_limit(&a, "difference_beyond_limit");
}

#[test]
fn measure_times_ratio_beyond_magnitude_limit_violates() {
    let a = document::load_ok(
        r#"
        spec exactness
        uses lemma units
        data two: number
        rule big: two ^ 32767 * 1 meter
        rule at_limit: big * 50% < big
        rule scaled_beyond_limit: big * 200%
    "#,
    )
    .evaluate("exactness", "2026", "2026", lemma_engine::data! {"two":2})
    .unwrap();
    assert!(matches!(
        a["at_limit"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert_magnitude_limit(&a, "scaled_beyond_limit");
}

#[test]
fn repeated_squaring_across_rules_violates_at_magnitude_limit() {
    let mut code = String::from("spec exactness\ndata x: number\nrule r0: x\n");
    for index in 1..=20 {
        let previous = index - 1;
        code.push_str(&format!("rule r{index}: r{previous} * r{previous}\n"));
    }
    let a = document::load_ok(&code)
        .evaluate("exactness", "2026", "2026", lemma_engine::data! {"x":3})
        .unwrap();
    let Some(lemma_engine::Value::Number(n)) = a["r14"].value() else {
        panic!("3^16384 is within the exact limit")
    };
    assert!(!n.is_negative());
    assert_eq!(
        lemma_engine::core::math::naturals::bit_length(&n.numerator()),
        25969
    );
    assert_eq!(n.denominator().limbs, [1]);
    assert_magnitude_limit(&a, "r15");
    assert_magnitude_limit(&a, "r20");
}

#[test]
fn runtime_data_zero_divisor_still_evaluates_to_veto() {
    let code = r#"
        spec exactness
        data denominator: 0
        rule quotient: 10 / denominator
    "#;
    let response = document::evaluate(code, "exactness");
    let quotient = &response["quotient"];
    assert!(quotient.value().is_none());
    assert_eq!(
        quotient.violations()[0].requirement,
        lemma_engine::Requirement::DivisorNotZero
    );
}

fn assert_quotient(result: &lemma_engine::Outcome, negative: bool, numerator: u32) {
    assert!(result.violations().is_empty());
    let explanation = result.explain().last().expect("division step");
    for value in [result.value(), explanation.value()] {
        let Some(lemma_engine::Value::Number(parts)) = value else {
            panic!("expected a rational quotient, got {result:?}");
        };
        assert_eq!(parts.is_negative(), negative);
        assert_eq!(parts.numerator().limbs, [numerator]);
        assert_eq!(parts.denominator().limbs, [3]);
    }
}

#[test]
fn runtime_data_ten_divide_three_returns_value_not_veto() {
    let code = r#"
        spec exactness
        data ten: 10
        data three: 3
        rule quotient: ten / three
    "#;
    let response = document::evaluate(code, "exactness");
    assert_quotient(&response["quotient"], false, 10);
}

#[test]
fn integer_division_is_exact_rational_not_truncation() {
    // `/` yields exact ℚ; does not truncate toward zero (that applies to `%` only).
    let code = r#"
        spec exactness
        rule neg_quot: -7 / 3
        rule pos_quot: 7 / 3
    "#;
    let response = document::evaluate(code, "exactness");
    assert_quotient(&response["neg_quot"], true, 7);
    assert_quotient(&response["pos_quot"], false, 7);
}

#[test]
fn hourly_rate_times_date_range_yields_eur_total() {
    let a = document::load_ok(
        r#"spec wage
uses lemma units
data money: measure
  -> unit eur: 1.00
data rate: measure
  -> unit eur_per_second: eur/second
  -> unit eur_per_hour: eur/hour
data hourly_rate: 50 eur_per_hour
data period_start: 2026-01-01
data period_end: 2026-01-02
rule pay: (hourly_rate * (period_start...period_end as hour))"#,
    )
    .evaluate("wage", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_amount(&a["pay"], "eur", 1200, 1);
}
