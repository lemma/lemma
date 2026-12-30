#![cfg(feature = "compiler")]

//! QA coverage for `DataValue::Definition` with inline literal RHS (`value: Some(Value)`).
//!
//! One test per primitive literal kind + edge cases. Assertions pin exact
//! values. Tests that encode invariants the implementation may not satisfy
//! are EXPECTED TO FAIL and must remain red. Do not weaken.

#[path = "support/document.rs"]
pub mod document;

#[test]
fn number_literal_integer() {
    let code = r#"
spec s
data n: 42
rule r: n
"#;
    let answer = document::evaluate(code, "s");
    assert_eq!(answer["r"], 42);
}

#[test]
fn number_literal_decimal() {
    let code = r#"
spec s
data n: 3.14
rule r: n
"#;
    let answer = document::evaluate(code, "s");
    assert!(
        answer["r"].value().expect("number")
            == rust_decimal::Decimal::from_str_exact("3.14").unwrap()
    );
}

#[test]
fn number_literal_scientific_notation() {
    let code = r#"
spec s
data big: 1.23e10
data small: 5e-3
rule r_big: big
rule r_small: small
"#;
    let answer = document::evaluate(code, "s");
    assert_eq!(answer["r_big"], 12300000000);
    assert!(
        answer["r_small"].value().expect("number")
            == rust_decimal::Decimal::from_str_exact("0.005").unwrap()
    );
}

#[test]
fn number_literal_zero_normalizes() {
    let code = r#"
spec s
data n: 0.0
rule r: n
"#;
    let answer = document::evaluate(code, "s");
    assert_eq!(answer["r"], 0);
}

#[test]
fn number_literal_negative_via_unary_minus() {
    let code = r#"
spec s
data n: -5
rule r: n
"#;
    let answer = document::evaluate(code, "s");
    assert_eq!(answer["r"], -5);
}

#[test]
fn number_literal_explicit_positive_via_unary_plus() {
    let code = r#"
spec s
data n: +7
rule r: n
"#;
    let answer = document::evaluate(code, "s");
    assert_eq!(answer["r"], 7);
}

#[test]
fn number_literal_very_long_decimal_preserves_precision() {
    let code = r#"
spec s
data n: 1.234567890123456789
rule r: n
"#;
    let answer = document::evaluate(code, "s");
    // Pin the exact display. If precision is silently truncated the assertion fails.
    assert!(
        answer["r"].value().expect("number")
            == rust_decimal::Decimal::from_str_exact("1.234567890123456789").unwrap()
    );
}

// ─── Text literals ────────────────────────────────────────────────────

#[test]
fn text_literal_basic() {
    let code = r#"
spec s
data msg: "hello"
rule r: msg
"#;
    let answer = document::evaluate(code, "s");
    assert!(
        matches!(answer["r"].value(), Some(lemma_engine::Value::Text(text)) if text == "hello")
    );
}

#[test]
fn text_literal_empty() {
    let code = "
spec s
data msg: \"\"
rule r: msg
";
    let answer = document::evaluate(code, "s");
    assert!(
        matches!(answer["r"].value(), Some(lemma_engine::Value::Text(text)) if text.is_empty())
    );
}

#[test]
fn text_literal_unicode() {
    let code = "
spec s
data msg: \"日本語 café\"
rule r: msg
";
    let answer = document::evaluate(code, "s");
    assert!(
        matches!(answer["r"].value(), Some(lemma_engine::Value::Text(text)) if text == "日本語 café")
    );
}

// ─── Boolean literals ─────────────────────────────────────────────────

#[test]
fn boolean_literal_true() {
    let code = r#"
spec s
data b: true
rule r: b
"#;
    let answer = document::evaluate(code, "s");
    assert!(matches!(
        answer["r"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn boolean_literal_false() {
    let code = r#"
spec s
data b: false
rule r: b
"#;
    let answer = document::evaluate(code, "s");
    assert!(matches!(
        answer["r"].value(),
        Some(lemma_engine::Value::Boolean(false))
    ));
}

#[test]
fn boolean_literal_yes() {
    let code = r#"
spec s
data b: yes
rule r: b
"#;
    assert_eq!(document::formatted(code, "s", "r"), "true");
}

#[test]
fn boolean_literal_no() {
    let code = r#"
spec s
data b: no
rule r: b
"#;
    assert_eq!(document::formatted(code, "s", "r"), "false");
}

// ─── Date / Time literals ─────────────────────────────────────────────

#[test]
fn date_literal_ymd() {
    let code = r#"
spec s
data d: 2024-01-15
rule r: d
"#;
    assert_eq!(document::formatted(code, "s", "r"), "2024-01-15");
}

#[test]
fn date_literal_invalid_month_rejected() {
    // February 30 does not exist. Must be rejected at parse/plan time, NOT
    // silently clamped or rolled forward.
    let code = r#"
spec s
data d: 2024-02-30
rule r: d
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        !joined.is_empty(),
        "invalid date 2024-02-30 must produce a parse/plan error; engine silently accepted it"
    );
}

#[test]
fn date_literal_zero_day_rejected() {
    let code = r#"
spec s
data d: 2024-05-00
rule r: d
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        !joined.is_empty(),
        "invalid date 2024-05-00 must produce an error"
    );
}

#[test]
fn time_literal_hh_mm() {
    let code = r#"
spec s
data t: 14:30
rule r: t
"#;
    assert_eq!(document::formatted(code, "s", "r"), "14:30:00");
}

#[test]
fn time_literal_hh_mm_ss() {
    let code = r#"
spec s
data t: 14:30:45
rule r: t
"#;
    assert_eq!(document::formatted(code, "s", "r"), "14:30:45");
}

#[test]
fn time_literal_invalid_hour_rejected() {
    let code = r#"
spec s
data t: 25:00
rule r: t
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        !joined.is_empty(),
        "invalid time 25:00 must produce an error; engine silently accepted it"
    );
}

// ─── Duration literals ────────────────────────────────────────────────

#[test]
fn duration_literal_years_plural() {
    let code = r#"
spec s
uses lemma units
data d: 5 year
rule r: d
"#;
    assert_eq!(document::formatted(code, "s", "r"), "5 year");
}

#[test]
fn duration_literal_year_singular() {
    let code = r#"
spec s
uses lemma units
data d: 1 year
rule r: d
"#;
    assert_eq!(document::formatted(code, "s", "r"), "1 year");
}

#[test]
fn duration_literal_months() {
    let code = r#"
spec s
uses lemma units
data d: 3 month
rule r: d
"#;
    assert_eq!(document::formatted(code, "s", "r"), "3 month");
}

#[test]
fn duration_literal_weeks() {
    let code = r#"
spec s
uses lemma units
data d: 2 week
rule r: d
"#;
    assert_eq!(document::formatted(code, "s", "r"), "2 week");
}

#[test]
fn duration_literal_days() {
    let code = r#"
spec s
uses lemma units
data d: 7 day
rule r: d
"#;
    let answer = document::evaluate(code, "s");
    assert!(
        lemma_engine::Value::Number(answer["r"].amount_in("day").expect("day amount"))
            == rust_decimal::Decimal::from(7)
    );
}

#[test]
fn duration_literal_hours() {
    let code = r#"
spec s
uses lemma units
data d: 12 hour
rule r: d
"#;
    assert_eq!(document::formatted(code, "s", "r"), "12 hour");
}

#[test]
fn duration_literal_minutes() {
    let code = r#"
spec s
uses lemma units
data d: 90 minute
rule r: d
"#;
    assert_eq!(document::formatted(code, "s", "r"), "90 minute");
}

#[test]
fn duration_literal_seconds() {
    let code = r#"
spec s
uses lemma units
data d: 45 second
rule r: d
"#;
    assert_eq!(document::formatted(code, "s", "r"), "45 second");
}

#[test]
fn duration_literal_negative_preserves_sign() {
    let code = r#"
spec s
uses lemma units
data d: -5 day
rule r: d
"#;
    assert_eq!(document::formatted(code, "s", "r"), "-5 day");
}
fn assert_ratio_literal(code: &str, expected: rust_decimal::Decimal, display: &str) {
    use lemma_engine::{data, Value};
    let mut engine = lemma_engine::Engine::new();
    engine.load(("literals.lemma", code)).unwrap();
    let answer = engine.evaluate("s", "2026", "2026", data! {}).unwrap();
    let result = &answer["out"];
    assert!(result.violations().is_empty());
    let root = result.explain().root().unwrap();
    let Some(Value::Ratio(ratio)) = root.value() else {
        panic!("expected ratio {display}")
    };
    assert!(Value::Number(ratio) == expected);
    assert_eq!(root.format(), Some(display));
    assert_eq!(result.format(), Some(display));
}

#[test]
fn ratio_literal_percent_sign() {
    assert_ratio_literal(
        r#"
spec s
data r: 50%
rule out: r
"#,
        rust_decimal::Decimal::new(50, 2),
        "50%",
    );
}

#[test]
fn ratio_literal_permille_sign() {
    assert_ratio_literal(
        r#"
spec s
data r: 25%%
rule out: r
"#,
        rust_decimal::Decimal::new(25, 3),
        "25%%",
    );
}

#[test]
fn ratio_literal_percent_keyword_matches_sigil() {
    assert_ratio_literal(
        r#"
spec s
data r: 50 percent
rule out: r
"#,
        rust_decimal::Decimal::new(50, 2),
        "50%",
    );
}

#[test]
fn ratio_literal_permille_keyword_matches_sigil() {
    assert_ratio_literal(
        r#"
spec s
data r: 25 permille
rule out: r
"#,
        rust_decimal::Decimal::new(25, 3),
        "25%%",
    );
}

#[test]
fn ratio_literal_negative_percent_sign() {
    assert_ratio_literal(
        r#"
spec s
data r: -50%
rule out: r
"#,
        rust_decimal::Decimal::new(-50, 2),
        "-50%",
    );
}

#[test]
fn ratio_literal_bare_number_has_no_unit() {
    let mut engine = lemma_engine::Engine::new();
    engine
        .load((
            "literals.lemma",
            r#"
spec s
data r: 0.25
rule out: r
"#,
        ))
        .unwrap();
    let answer = engine
        .evaluate("s", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    let result = &answer["out"];
    assert!(result.violations().is_empty());
    let root = result.explain().root().unwrap();
    assert!(root.value().unwrap() == rust_decimal::Decimal::new(25, 2));
    assert_eq!(root.format(), Some("0.25"));
}

// ─── Measure literals (require user-defined unit) ───────────────────────

#[test]
fn measure_literal_with_defined_unit() {
    let code = r#"
spec s
data money: measure
  -> unit eur: 1
  -> unit usd: 0.84
data price: 10 eur
rule r: price
"#;
    assert_eq!(document::formatted(code, "s", "r"), "10 eur");
}

#[test]
fn measure_literal_with_unknown_unit_is_rejected() {
    // No measure type defines `banana` as a unit; the literal must fail.
    let code = r#"
spec s
data money: measure -> unit eur: 1
data price: 10 banana
rule r: price
"#;
    let mut engine = lemma_engine::Engine::new();
    let joined = document::plan_all(&mut engine, code)
        .expect_err("expected failure")
        .to_string();
    assert!(
        joined.contains("unknown unit")
            || joined.contains("Unknown unit")
            || joined.contains("'banana'"),
        "expected unknown-unit error, got: {joined}"
    );
}

#[test]
fn measure_literal_conversion_to_defined_unit() {
    let code = r#"
spec s
data money: measure
  -> unit eur: 1
  -> unit usd: 0.84
data price: 10 usd
rule r: price
"#;
    assert_eq!(document::formatted(code, "s", "r"), "10 usd");
}
