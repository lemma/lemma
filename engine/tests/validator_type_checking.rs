#![cfg(feature = "compiler")]

use lemma_engine::Engine;

#[test]
fn test_logical_and_requires_boolean_operands() {
    let code = r#"
spec test
rule result: 5 and true
"#;

    let mut engine = Engine::new();
    let result = engine
        .load(code)
        .and_then(|()| engine.plan("test").map(drop));
    assert!(result.is_err(), "Should reject non-boolean in 'and'");
    let errs = result.unwrap_err();
    let lemma_engine::Error::Source(issue) = errs else {
        panic!("expected operand diagnostic")
    };
    let message = issue.message;
    assert_eq!(message, "and requires boolean operand 1, got number");
}

#[test]
fn test_logical_and_requires_boolean_right_operand() {
    let code = r#"
spec test
data flag: boolean
rule result: flag and 5
"#;

    let mut engine = Engine::new();
    let result = engine
        .load(code)
        .and_then(|()| engine.plan("test").map(drop));
    assert!(
        result.is_err(),
        "Should reject non-boolean right operand of 'and'"
    );
    let errs = result.unwrap_err();
    assert_eq!(
        errs.to_string(),
        "source-1.lemma:52..53: and requires boolean operand 2, got number"
    );
}

#[test]
fn test_mixed_text_and_number_not_allowed() {
    let code = r#"
spec test
data flag: true
rule value: "default"
  unless flag then 42
"#;

    let mut engine = Engine::new();
    let result = engine
        .load(code)
        .and_then(|()| engine.plan("test").map(drop));
    assert!(
        result.is_err(),
        "Should reject mixing text and number types"
    );
    let errs = result.unwrap_err();
    assert_eq!(
        errs.to_string(),
        "source-1.lemma:68..70: The branch returns a different data type from the rule."
    );
}

#[test]
fn test_time_cannot_use_in_logical_operators() {
    let code = r#"
spec test
data time1: 14:30:00
data time2: 15:00:00
rule result: time1 and time2
"#;

    let mut engine = Engine::new();
    let result = engine
        .load(code)
        .and_then(|()| engine.plan("test").map(drop));
    assert!(
        result.is_err(),
        "Should reject time values in logical operators"
    );
    let errs = result.unwrap_err();
    let lemma_engine::Error::Source(issue) = errs else {
        panic!("expected operand diagnostic")
    };
    let message = issue.message;
    assert_eq!(message, "and requires boolean operand 1, got time");
}

#[test]
fn test_mathematical_function_requires_number_operand() {
    let code = r#"
spec test
data money: measure -> unit eur: 1.00
data price: 100 eur
rule bad: sqrt price
"#;

    let mut engine = Engine::new();
    let result = engine
        .load(code)
        .and_then(|()| engine.plan("test").map(drop));
    assert!(
        result.is_err(),
        "sqrt(measure) should be rejected at planning"
    );
    let errs = result.unwrap_err();
    let lemma_engine::Error::Source(issue) = errs else {
        panic!("expected sqrt diagnostic")
    };
    let message = issue.message;
    assert_eq!(message, "sqrt requires a number, got measure");
}
