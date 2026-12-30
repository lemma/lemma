#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn test_number_type_validation_rejects_text() {
    let engine = document::load_ok(
        r#"
spec test
data age: number
rule doubled: age * 2
"#,
    );
    let a = engine
        .evaluate("test", "2026", "2026", lemma_engine::data! {"age":"twenty"})
        .unwrap();
    let v = a["doubled"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "age");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Shape);
    assert!(a["doubled"].value().is_none());
}

#[test]
fn test_multiple_type_validations() {
    let engine = document::load_ok(
        r#"
spec test
data price: number
data quantity: number
data active: boolean
rule total: price * quantity
rule flagged: active
"#,
    );
    let a = engine
        .evaluate(
            "test",
            "2026",
            "2026",
            lemma_engine::data! {"price":"expensive","quantity":5,"active":true},
        )
        .unwrap();
    let v = a["total"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "price");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Shape);
    assert!(a["total"].value().is_none());
    let a = engine
        .evaluate(
            "test",
            "2026",
            "2026",
            lemma_engine::data! {"price":100,"quantity":"five","active":true},
        )
        .unwrap();
    let v = a["total"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "quantity");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Shape);
    assert!(a["total"].value().is_none());
    let a = engine
        .evaluate(
            "test",
            "2026",
            "2026",
            lemma_engine::data! {"price":100,"quantity":5,"active":"maybe"},
        )
        .unwrap();
    let v = a["flagged"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "active");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Shape);
    assert!(a["flagged"].value().is_none());
    let a = engine
        .evaluate(
            "test",
            "2026",
            "2026",
            lemma_engine::data! {"price":100,"quantity":5,"active":true},
        )
        .unwrap();
    assert_eq!(a["total"], 500);
    assert!(matches!(
        a["flagged"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn test_literal_data_type_validation() {
    let engine = document::load_ok(
        r#"
spec test
data base_price: 50
rule total: base_price * 1.2
"#,
    );
    let a = engine
        .evaluate(
            "test",
            "2026",
            "2026",
            lemma_engine::data! {"base_price":"sixty"},
        )
        .unwrap();
    let v = a["total"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "base_price");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Shape);
    assert!(a["total"].value().is_none());
    let a = engine
        .evaluate(
            "test",
            "2026",
            "2026",
            lemma_engine::data! {"base_price":60},
        )
        .unwrap();
    assert_eq!(a["total"], 72);
}

#[test]
fn test_unknown_data_binding_rejected() {
    let engine = document::load_ok(
        r#"
spec test
data price: number
rule total: price * 1.1
"#,
    );
    let Err(lemma_engine::Error::UnknownInput {
        path,
        suggestion: None,
    }) = engine.evaluate(
        "test",
        "2026",
        "2026",
        lemma_engine::data! {"price":100,"unknown_data":42},
    )
    else {
        panic!("expected invalid path")
    };
    assert_eq!(path, "unknown_data");
    let a = engine
        .evaluate("test", "2026", "2026", lemma_engine::data! {"price":100})
        .unwrap();
    assert_eq!(a["total"], 110);
}

#[test]
fn percent_minimum_violation_on_override() {
    let a = document::load_ok(
        r#"
spec s
data p: ratio -> minimum 10%
rule r: p
"#,
    )
    .evaluate("s", "2026", "2026", lemma_engine::data! {"p":"5%"})
    .unwrap();
    let v = a["r"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "p");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Minimum);
    assert!(a["r"].value().is_none());
}

#[test]
fn percent_override_value_is_pinned() {
    use lemma_engine::{data, Engine, InputValue, Value};
    let mut engine = Engine::new();
    engine
        .load((
            "m.lemma",
            r#"
spec s
data p: ratio
rule r: p
"#,
        ))
        .unwrap();
    let answer = engine
        .evaluate(
            "s",
            "2026",
            "2026",
            data! {"p":InputValue::Percent(5.into())},
        )
        .unwrap();
    assert!(answer["r"].violations().is_empty());
    let root = answer["r"].explain().root().unwrap();
    let Some(Value::Ratio(ratio)) = root.value() else {
        panic!("expected a ratio")
    };
    assert!(Value::Number(ratio) == rust_decimal::Decimal::new(5, 2));
    assert_eq!(root.format(), Some("5%"));
}

#[test]
fn percent_maximum_violation_on_override() {
    let a = document::load_ok(
        r#"
spec s
data p: ratio -> maximum 50%
rule r: p
"#,
    )
    .evaluate("s", "2026", "2026", lemma_engine::data! {"p":"90%"})
    .unwrap();
    let v = a["r"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "p");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Maximum);
    assert!(a["r"].value().is_none());
}

#[test]
fn duration_minimum_violation_on_override() {
    let a = document::load_ok(
        r#"
spec s
uses lemma units
data d: units.duration -> minimum 1 day
rule r: d
"#,
    )
    .evaluate("s", "2026", "2026", lemma_engine::data! {"d":"12 hour"})
    .unwrap();
    let v = a["r"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "d");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Minimum);
    assert!(a["r"].value().is_none());
}

#[test]
fn date_minimum_violation_on_override() {
    let a = document::load_ok(
        r#"
spec s
data when: date -> minimum 2024-01-01
rule r: when
"#,
    )
    .evaluate(
        "s",
        "2026",
        "2026",
        lemma_engine::data! {"when":lemma_engine::InputValue::Date("2023-06-15".into())},
    )
    .unwrap();
    let v = a["r"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "when");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Minimum);
    assert!(a["r"].value().is_none());
}

#[test]
fn number_precision_constraint_rounds_a_value_between_steps() {
    let a = document::load_ok(
        r#"
spec s
data n: number -> precision 0.01
rule r: n
"#,
    )
    .evaluate(
        "s",
        "2026",
        "2026",
        lemma_engine::data! {"n":rust_decimal::Decimal::from_str_exact("3.14159").unwrap()},
    )
    .unwrap();
    assert!(a["r"].violations().is_empty());
    assert_eq!(a["r"].format(), Some("3.14"));
}

#[test]
fn text_length_exactly_at_boundary_accepted() {
    let a = document::load_ok(
        r#"
spec s
data msg: text -> length 5
rule r: msg
"#,
    )
    .evaluate("s", "2026", "2026", lemma_engine::data! {"msg":"exact"})
    .unwrap();
    assert_eq!(a["r"].format(), Some("exact"));
}

#[test]
fn import_binding_unit_factor_override_errors() {
    assert_eq!(
        document::files_planning_error(&[
            (
                "finance.lemma",
                r#"
spec finance
data money: measure
  -> unit eur: 1.00
  -> unit usd: 0.91
"#
            ),
            (
                "pricing.lemma",
                r#"
spec pricing
uses fin: finance
data currency: fin.money
  -> unit usd: 0.84
rule r: currency
"#
            )
        ]),
        "pricing.lemma:59..76: The unit 'usd' is inherited. Choose a different unit name."
    );
}

#[test]
fn measure_override_with_wrong_unit_rejected() {
    let engine = document::load_ok(
        r#"
spec s
data money: measure -> unit eur: 1 -> unit usd: 0.84
data price: money
rule r: price
"#,
    );
    let Err(lemma_engine::Error::InvalidValue { path, message }) = engine.evaluate(
        "s",
        "2026",
        "2026",
        lemma_engine::data! {"price":"100 meter"},
    ) else {
        panic!("expected invalid value")
    };
    assert_eq!(path, "price");
    assert_eq!(message, "unknown or ambiguous unit");
}

#[test]
fn test_veto_reason_on_invalid_measure_unit_override() {
    let engine = document::load_ok(
        r#"
spec bridge
data bridge_height: measure -> unit meter: 1.0
rule span: bridge_height
"#,
    );
    let Err(lemma_engine::Error::InvalidValue { path, message }) = engine.evaluate(
        "bridge",
        "2026",
        "2026",
        lemma_engine::data! {"bridge_height":"4 mete"},
    ) else {
        panic!("expected invalid value")
    };
    assert_eq!(path, "bridge_height");
    assert_eq!(message, "unknown or ambiguous unit");
}
