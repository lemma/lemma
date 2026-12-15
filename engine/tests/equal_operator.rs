#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn test_equal_operator_numbers() {
    let response = document::evaluate(
        r#"
spec test_equal_numbers

data a: 42
data b: 42
data c: 100

rule equal_true: a is b
rule equal_false: a is c
"#,
        "test_equal_numbers",
    );
    assert!(matches!(
        response["equal_true"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(matches!(
        response["equal_false"].value(),
        Some(lemma_engine::Value::Boolean(false))
    ));
}

#[test]
fn test_equal_operator_text() {
    let response = document::evaluate(
        r#"
spec test_equal_text

data greeting: "hello"
data other: "world"

rule same_greeting: greeting is "hello"
rule different_greeting: greeting is other
"#,
        "test_equal_text",
    );
    assert!(matches!(
        response["same_greeting"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(matches!(
        response["different_greeting"].value(),
        Some(lemma_engine::Value::Boolean(false))
    ));
}

#[test]
fn test_equal_operator_booleans() {
    let response = document::evaluate(
        r#"
spec test_equal_booleans

data flag_a: true
data flag_b: true
data flag_c: false

rule both_true: flag_a is flag_b
rule mixed: flag_a is flag_c
"#,
        "test_equal_booleans",
    );
    assert!(matches!(
        response["both_true"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
    assert!(matches!(
        response["mixed"].value(),
        Some(lemma_engine::Value::Boolean(false))
    ));
}

#[test]
fn test_equal_operator_in_conditions() {
    let response = document::evaluate(
        r#"
spec test_equal_conditions

data status: "active"
data item_count: 10

rule message: "inactive"
  unless status is "active" then "active"
  unless item_count is 10 then "item_count is 10"
"#,
        "test_equal_conditions",
    );
    assert!(
        matches!(response["message"].value(),Some(lemma_engine::Value::Text(s)) if s=="item_count is 10")
    );
}
