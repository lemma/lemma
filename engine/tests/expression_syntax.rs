#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{data, Requirement, Value};

#[test]
fn parentheses_syntax_evaluates_correctly() {
    // Integration test: parentheses syntax is accepted by parser and behaves correctly in evaluation.
    let code = r#"
spec test
data x: true
data y: false
data num: 16
rule not_x: not(x)
rule sqrt_num: sqrt(num)
rule sin_zero: sin(0)
rule log_ten: log(10)
rule combined: not(x) and sqrt(16) is 4
rule with_spaces: not  (  x  )
"#;

    let a = document::evaluate(code, "test");
    for name in ["not_x", "combined", "with_spaces"] {
        assert!(matches!(a[name].value(), Some(Value::Boolean(false))));
    }
    assert_eq!(a["sqrt_num"].format(), Some("4"));
    assert_eq!(a["sin_zero"].format(), Some("0"));
}

#[test]
fn accept_and_reject_are_valid_data_and_rule_names() {
    let code = r#"
spec test
data accept: true
rule reject: false
"#;

    let a = document::evaluate(code, "test");
    assert!(matches!(a["accept"].value(), Some(Value::Boolean(true))));
    assert!(matches!(a["reject"].value(), Some(Value::Boolean(false))));
}

#[test]
fn accept_and_reject_are_not_boolean_runtime_strings() {
    let code = r#"
spec test
data flag: boolean
rule r: flag
"#;

    let engine = document::load_ok(code);
    for invalid in ["accept", "reject"] {
        let a = engine
            .evaluate("test", "2026", "2026", data! {"flag":invalid})
            .unwrap();
        let failures = a["r"].violations();
        assert_eq!(failures.len(), 1);
        assert_eq!(failures[0].path, "flag");
        assert_eq!(failures[0].requirement, Requirement::Shape);
    }
}

#[test]
fn commentary_after_spec_is_accepted() {
    let code = r#"
spec exam 2026-01-01
"""
This spec determines graduation.
"""
data score: number
rule graduates: score > 5
"#;
    let plan = document::load_ok(code).plan("exam").unwrap();
    assert_eq!(
        plan.show("2026-01-01")
            .unwrap()
            .declaration
            .commentary
            .as_deref(),
        Some("This spec determines graduation.")
    );
}

#[test]
fn commentary_after_data_is_parse_error() {
    let code = r#"
spec exam
data score: number
"""
bad place
"""
rule graduates: score > 5
"#;
    let mut engine = lemma_engine::Engine::new();
    let err = document::plan_all(&mut engine, code).expect_err("commentary after data must fail");
    let joined = err.to_string();
    assert!(
        !joined.is_empty(),
        "expected parse error for misplaced commentary"
    );
}

#[test]
fn commentary_after_rule_is_parse_error() {
    let code = r#"
spec exam
data score: 1
rule graduates: score > 5
"""
bad place
"""
"#;
    let mut engine = lemma_engine::Engine::new();
    let err = document::plan_all(&mut engine, code).expect_err("commentary after rule must fail");
    let joined = err.to_string();
    assert!(
        !joined.is_empty(),
        "expected parse error for misplaced commentary"
    );
}

#[test]
fn keyword_declaration_order_does_not_change_eval() {
    let ordered = r#"
spec s
uses lemma units
meta title: "Order"
data n: 2
rule doubled: n * 2
"#;
    let reordered = r#"
spec s
rule doubled: n * 2
meta title: "Order"
data n: 2
uses lemma units
"#;
    for source in [ordered, reordered] {
        let plan = document::load_ok(source).plan("s").unwrap();
        let a = plan.evaluate("2026", "2026", data! {}).unwrap();
        assert_eq!(a["doubled"], 4);
        let meta = &plan.show("2026").unwrap().declaration.meta_fields;
        assert_eq!(meta.len(), 1);
        assert_eq!(meta[0].key, "title");
        assert_eq!(meta[0].value.to_string(), "Order");
    }
}

#[test]
fn insignificant_whitespace_one_line_vs_multiline_eval_equal() {
    let multiline = r#"
spec s
data n: 3
rule r: n * 2
"#;
    let oneline = "spec s data n: 3 rule r: n * 2";
    for source in [multiline, oneline] {
        let a = document::evaluate(source, "s");
        assert_eq!(a["r"].format(), Some("6"));
    }
}
