#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn in_percent_produces_ratio_and_compares_with_percent_literal() {
    let a = document::load_ok(
        r#"
spec savings
data savings_amount: 75
data total_amount: 300

rule savings_ratio: (savings_amount / total_amount) as percent
rule is_above_20: savings_ratio > 20%
rule is_above_30: savings_ratio > 30%
"#,
    )
    .evaluate("savings", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_percent(&a["savings_ratio"], "25");
    assert!(matches!(
        a["is_above_20"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(matches!(
        a["is_above_30"].value(),
        Some(lemma_engine::Value::Boolean(false))
    ));
}

#[test]
fn in_percent_then_chained_comparison_with_multiple_thresholds() {
    let a = document::load_ok(
        r#"
spec summary
data part: 18
data whole: 60

rule pct: (part / whole) as percent
rule tier: "low"
    unless pct > 25% then "mid"
    unless pct > 50% then "high"
"#,
    )
    .evaluate("summary", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(a["tier"].format(), Some("mid"));
}

#[test]
fn in_permille_produces_ratio() {
    let a = document::load_ok(
        r#"
spec permille_spec
data value: 0.025

rule as_permille: value as permille
rule above_20_permille: as_permille > 20 permille
"#,
    )
    .evaluate("permille_spec", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_percent(&a["as_permille"], "2.5");
    assert!(matches!(
        a["above_20_permille"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn unknown_unit_in_conversion_fails_planning() {
    let code = r#"
spec bad
data x: 100

rule bad_conv: x as not_a_unit
"#;

    let mut engine = lemma_engine::Engine::new();
    let err = document::plan_all(&mut engine, code).unwrap_err();

    let msg = format!("{:?}", err);
    assert!(
        msg.contains("Unknown unit") && msg.contains("not_a_unit"),
        "expected unknown unit error, got: {}",
        msg
    );
}

#[test]
fn number_minus_ratio_data_is_rejected() {
    let code = r#"
spec pricing
data discount: ratio

rule price: 100 - discount
"#;

    let mut engine = lemma_engine::Engine::new();
    let result = document::plan_all(&mut engine, code);
    assert!(result.is_err(), "number - ratio should be rejected");
    let msg = result.unwrap_err().to_string();
    assert!(
        msg.contains("scale explicitly"),
        "expected scale-explicitly hint, got: {}",
        msg
    );
}

#[test]
fn ratio_display_with_none_unit_shows_number_only() {
    let a = document::evaluate("spec share\nrule half: 50%", "share");
    document::assert_percent(&a["half"], "50");
    let Some(lemma_engine::Value::Ratio(half)) = a["half"].value() else {
        panic!("expected ratio")
    };
    assert!(lemma_engine::Value::Number(half) == rust_decimal::Decimal::new(5, 1));
}

#[test]
fn chained_ratio_conversion_and_arithmetic() {
    let a = document::load_ok(
        r#"
spec chained
data a: 10
data b: 40

rule pct: (a / b) as percent
rule plus_five: pct + 5%
rule compared: plus_five > 25%
"#,
    )
    .evaluate("chained", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_percent(&a["pct"], "25");
    document::assert_percent(&a["plus_five"], "30");
    assert!(matches!(
        a["compared"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn measure_and_ratio_conversion_in_same_spec() {
    let a = document::load_ok(
        r#"
spec mixed
data money: measure
  -> unit eur: 1

data amount: 200
data part: 50

rule as_eur: amount as eur
rule share_pct: (part / amount) as percent
rule share_above_20: share_pct > 20%
"#,
    )
    .evaluate("mixed", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    document::assert_amount(&a["as_eur"], "eur", 200, 1);
    document::assert_percent(&a["share_pct"], "25");
    assert!(matches!(
        a["share_above_20"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}
