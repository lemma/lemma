#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::InputValue;
const FARES_SPEC: &str = "spec fares\ndata money: measure\n  -> unit eur: 1.00\ndata fares: money list\nrule total: fares -> sum\n";
const ORDER_SPEC: &str = "spec line\ndata money: measure\n  -> unit eur: 1.00\ndata prices: money list\ndata qty: number\n\nspec order\nuses line\ndata lines: line list\n";
#[test]
fn nested_boolean_item_violates_list_shape() {
    let engine = document::load_ok(FARES_SPEC);
    let fares = InputValue::List(vec![
        InputValue::Amount(1.into(), "eur".into()),
        InputValue::Boolean(true),
    ]);
    let a = engine
        .evaluate("fares", "2026", "2026", lemma_engine::data! {"fares":fares})
        .unwrap();
    let v = a["total"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "fares");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Shape);
    assert!(a["total"].value().is_none());
}

#[test]
fn nested_list_item_is_request_error() {
    let engine = document::load_ok(FARES_SPEC);
    let fares = InputValue::List(vec![InputValue::List(vec![InputValue::Amount(
        1.into(),
        "eur".into(),
    )])]);
    let Err(lemma_engine::Error::InvalidValue { path, message }) =
        engine.evaluate("fares", "2026", "2026", lemma_engine::data! {"fares":fares})
    else {
        panic!("expected invalid value")
    };
    assert_eq!(path, "fares");
    assert_eq!(message, "expected a scalar value");
}

#[test]
fn nested_multi_unit_map_item_is_request_error() {
    let engine = document::load_ok(FARES_SPEC);
    let fares = InputValue::List(vec![InputValue::Rows(vec![
        lemma_engine::data! {"eur":1,"usd":2},
    ])]);
    let Err(lemma_engine::Error::InvalidValue { path, message }) =
        engine.evaluate("fares", "2026", "2026", lemma_engine::data! {"fares":fares})
    else {
        panic!("expected invalid value")
    };
    assert_eq!(path, "fares");
    assert_eq!(message, "expected a scalar value");
}

#[test]
fn nested_item_in_instance_list_row_violates_shape() {
    let engine = document::load_ok(ORDER_SPEC);
    let prices = InputValue::List(vec![InputValue::Boolean(true)]);
    let data = lemma_engine::data! {"lines":[{"qty":1,"prices":prices}]};
    let a = engine.evaluate("order", "2026", "2026", data).unwrap();
    let outcome = a.get("lines.1.prices").unwrap();
    let v = outcome.violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "lines.1.prices");
    assert_eq!(v[0].requirement, lemma_engine::Requirement::Shape);
    assert!(outcome.value().is_none());
}

#[test]
fn valid_nested_items_still_evaluate() {
    let engine = document::load_ok(FARES_SPEC);
    let fares = InputValue::List(vec![
        InputValue::Amount(1.into(), "eur".into()),
        InputValue::Amount(2.into(), "eur".into()),
    ]);
    let a = engine
        .evaluate("fares", "2026", "2026", lemma_engine::data! {"fares":fares})
        .unwrap();
    document::assert_amount(&a["total"], "eur", 3, 1);
}
