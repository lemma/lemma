#![cfg(feature = "compiler")]

//! Guard reads at their source. A violation cannot be caught in an expression.
#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{Requirement, Value};

#[test]
fn unless_validated_price_is_veto_then_fallback_value() {
    let code = r#"
spec pricing
data price: -5
data quantity: 2
rule validated_price: price
    unless price < 0 then veto "Price cannot be negative"
rule total: validated_price * quantity
    unless validated_price is veto then 0
"#;
    document::assert_uncatchable(code, "validated_price is veto", "validated_price");
    let guarded = code.replace("validated_price is veto", "price < 0");
    let answer = document::evaluate(&guarded, "pricing");
    assert_eq!(answer["total"], 0);
}

#[test]
fn unless_re_veto_uses_outer_message_only() {
    let code = r#"
spec pricing
data price: -5
rule validated_price: price
    unless price < 0 then veto "Price cannot be negative"
rule total: validated_price
    unless validated_price is veto then veto "Upstream failed"
"#;
    document::assert_uncatchable(code, "validated_price is veto", "validated_price");
    let guarded = code.replace("validated_price is veto", "price < 0");
    let answer = document::evaluate(&guarded, "pricing");
    let violations = answer["total"].violations();
    assert_eq!(violations.len(), 1);
    assert_eq!(violations[0].path, "total");
    assert_eq!(violations[0].requirement, Requirement::Stated);
    assert_eq!(violations[0].message.as_deref(), Some("Upstream failed"));
}

#[test]
fn rule_reference_is_veto_when_rule_vetoed() {
    let code = r#"
spec pricing
data quantity: -1
rule validated_quantity: quantity
    unless quantity < 0 then veto "Measure cannot be negative"
rule flag: validated_quantity is veto
"#;
    document::assert_uncatchable(code, "validated_quantity is veto", "validated_quantity");
    let guarded = code.replace("validated_quantity is veto", "quantity < 0");
    let answer = document::evaluate(&guarded, "pricing");
    assert!(matches!(answer["flag"].value(), Some(Value::Boolean(true))));
}

#[test]
fn unless_on_rule_reference_is_veto_uses_rule_result_not_inlined_body() {
    let code = r#"
spec pricing
data price: 10
data quantity: -1
rule validated_quantity: quantity
    unless quantity < 0 then veto "Measure cannot be negative"
rule total: price * validated_quantity
    unless validated_quantity is veto then 0
"#;
    document::assert_uncatchable(code, "validated_quantity is veto", "validated_quantity");
    let guarded = code.replace("validated_quantity is veto", "quantity < 0");
    let answer = document::evaluate(&guarded, "pricing");
    assert_eq!(answer["total"], 0);
}

#[test]
fn operand_is_veto_false_when_operand_has_value() {
    let code = r#"
spec pricing
data price: 10
rule validated_price: price
    unless price < 0 then veto "Price cannot be negative"
rule flag: validated_price is veto
"#;
    document::assert_uncatchable(code, "validated_price is veto", "validated_price");
    let guarded = code.replace("validated_price is veto", "price < 0");
    let answer = document::evaluate(&guarded, "pricing");
    assert!(matches!(
        answer["flag"].value(),
        Some(Value::Boolean(false))
    ));
}

#[test]
fn commutative_veto_is_validated_price_matches_is_veto() {
    let code = r#"
spec pricing
data price: -5
rule validated_price: price
    unless price < 0 then veto "negative"
rule left_to_right: validated_price is veto
rule right_to_left: veto is validated_price
"#;
    document::assert_uncatchable(code, "validated_price is veto", "validated_price");
    document::assert_uncatchable(
        &code.replace("validated_price is veto", "false"),
        "veto is validated_price",
        "veto is validated_price",
    );
    let guarded = code
        .replace("validated_price is veto", "price < 0")
        .replace("veto is validated_price", "0 > price");
    let answer = document::evaluate(&guarded, "pricing");
    for name in ["left_to_right", "right_to_left"] {
        assert!(matches!(answer[name].value(), Some(Value::Boolean(true))));
    }
}

#[test]
fn not_veto_is_x_matches_is_not_veto() {
    let code = r#"
spec pricing
data price: 10
rule validated_price: price
rule a: validated_price is not veto
rule b: not veto is validated_price
"#;
    document::assert_uncatchable(code, "validated_price is not veto", "validated_price");
    document::assert_uncatchable(
        &code.replace("validated_price is not veto", "false"),
        "not veto is validated_price",
        "not veto is validated_price",
    );
    let guarded = code
        .replace("validated_price is not veto", "price >= 0")
        .replace("not veto is validated_price", "0 <= price");
    let answer = document::evaluate(&guarded, "pricing");
    for name in ["a", "b"] {
        assert!(matches!(answer[name].value(), Some(Value::Boolean(true))));
    }
}

#[test]
fn explanation_records_result_is_veto_on_unless_fallback() {
    let code = r#"
spec pricing
data price: -5
data quantity: 1
rule validated_price: price
    unless price < 0 then veto "negative"
rule total: validated_price * quantity
    unless validated_price is veto then 0
"#;
    document::assert_uncatchable(code, "validated_price is veto", "validated_price");
    let guarded = code.replace("validated_price is veto", "price < 0");
    let answer = document::evaluate(&guarded, "pricing");
    let graph = answer["total"].explain();
    let [condition, selected] = graph.root().expect("total").reads.as_slice() else {
        panic!("expected one guard and one selected result")
    };
    assert_eq!(graph[*condition].expression, "price < 0");
    assert_eq!(graph[*condition].format(), Some("true"));
    assert_eq!(graph[*selected].format(), Some("0"));
}

#[test]
fn parse_rejects_veto_with_message_in_is_veto_comparison() {
    let code = r#"
spec bad
data x: 1
rule r: x is veto "no"
"#;
    let error =
        document::plan_all(&mut lemma_engine::Engine::new(), code).expect_err("invalid comparison");
    let lemma_engine::Error::Parse(error) = error else {
        panic!("{error:?}")
    };
    assert_eq!(error.message(), "Expected an expression, found 'veto'");
}
