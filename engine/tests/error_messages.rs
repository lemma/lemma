#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{Engine, Error, Requirement};

fn source_error(file: &str, code: &str, message: &str) {
    let err = document::plan_all(&mut Engine::new(), (file, code)).unwrap_err();
    let Error::Source(issue) = &err else {
        panic!("expected source diagnostic: {err:?}")
    };
    let at = issue.source.as_ref().unwrap();
    let actual = &issue.message;
    assert_eq!(at.file, file);
    assert!(at.start < at.end && at.end <= code.len());
    assert_eq!(actual, message);
    let mut expected = format!("{file}:{}..{}: {message}", at.start, at.end);
    if let lemma_engine::DiagnosticKind::DuplicateProperty { property, .. } = &issue.kind {
        let [first] = issue.related.as_slice() else {
            panic!("{issue:?}")
        };
        let site = &first.source;
        assert_eq!(site.file, file);
        assert!(site.end <= at.start);
        assert!(code[site.start..site.end].contains(property));
        expected.push_str(&format!(
            "\n{file}:{}..{}: First declaration",
            site.start, site.end
        ));
    }
    assert_eq!(err.to_string(), expected);
}

#[test]
fn test_duplicate_data_definition_error() {
    let code = r#"
        spec test
        data salary: 50000
        data salary: 60000
    "#;
    source_error("test.lemma", code, "Property 'salary' is already declared.");
}

#[test]
fn test_uses_and_data_same_name_error() {
    let code = r#"
spec test
uses age
data age: age.age
"#;
    let mut engine = Engine::new();
    engine
        .load((
            "age.lemma",
            r#"
spec age
data age: number
"#,
        ))
        .unwrap();
    let err = document::plan_all(&mut engine, code).unwrap_err();
    let Error::Source(issue) = err else {
        panic!("{err:?}")
    };
    let message = issue.summary();
    assert_eq!(
        message,
        "Property 'age' is already declared. Rename the import to 'uses age_spec: age'."
    );
}

#[test]
fn test_duplicate_rule_definition_error() {
    let code = r#"
        spec test
        data x: 10
        rule total: x * 2
        rule total: x * 3
    "#;
    source_error("test.lemma", code, "Property 'total' is already declared.");
}

#[test]
fn test_duplicate_data_shows_name() {
    let code = r#"
        spec test
        data name: "Alice"
        data age: 30
        data name: "Bob"
    "#;
    source_error("test.lemma", code, "Property 'name' is already declared.");
}

#[test]
fn test_runtime_veto_division_by_zero() {
    let code = r#"
        spec test
        data numerator: 100
        data denominator: 0
        rule result: numerator / denominator
    "#;
    let a = document::evaluate(code, "test");
    let violations = a["result"].violations();
    assert_eq!(violations.len(), 1);
    assert_eq!(violations[0].requirement, Requirement::DivisorNotZero);
    assert_eq!(
        violations[0].to_string(),
        "Division by zero is not allowed."
    );
}

#[test]
fn test_transpile_error_self_referencing_rule() {
    let code = r#"
        spec test
        rule x: x + 1
    "#;
    let cycle = document::planning_cycle(code);
    assert_eq!(cycle.rules, ["x"]);
}

#[test]
fn test_duplicate_error_contains_data_name() {
    let code = r#"
        spec my_spec
        data price: 100
        data price: 200
    "#;
    source_error(
        "my_file.lemma",
        code,
        "Property 'price' is already declared.",
    );
}

#[test]
fn test_duplicate_error_is_reported() {
    let code = r#"
        spec test
        data x: 10
        data x: 20
    "#;
    source_error("test.lemma", code, "Property 'x' is already declared.");
}

#[test]
fn test_duplicate_in_second_spec_is_caught() {
    let code = r#"
        spec first_spec
        data a: 1

        spec second_spec
        data b: 2
        data b: 3
    "#;
    source_error("multi.lemma", code, "Property 'b' is already declared.");
}

#[test]
fn test_error_display_contains_duplicate_info() {
    let code = r#"
        spec test
        data value: 100
        data value: 200
    "#;
    source_error("test.lemma", code, "Property 'value' is already declared.");
}

#[test]
fn test_division_by_zero_returns_veto_with_message() {
    let code = r#"
        spec test
        data x: 100
        data y: 0
        rule result: x / y
    "#;
    let a = document::evaluate(code, "test");
    let violations = a["result"].violations();
    assert_eq!(violations.len(), 1);
    assert_eq!(violations[0].requirement, Requirement::DivisorNotZero);
    assert_eq!(
        violations[0].to_string(),
        "Division by zero is not allowed."
    );
}

#[test]
fn test_circular_dependency_has_helpful_suggestion() {
    let code = r#"
        spec test
        rule x: y
        rule y: x
    "#;
    let cycle = document::planning_cycle(code);
    assert_eq!(cycle.rules, ["x", "y"]);
}

#[test]
fn test_duplicate_data_is_detected() {
    let code = r#"spec test
data line2: 1
data line3: 2
data line4: 3
data line4: 4"#;
    source_error("test.lemma", code, "Property 'line4' is already declared.");
}

#[test]
fn test_duplicate_detected_from_database_source() {
    let code = r#"
        spec contract
        data amount: 1000
        data amount: 2000
    "#;
    source_error(
        "db://contracts/123",
        code,
        "Property 'amount' is already declared.",
    );
}

#[test]
fn test_multiple_error_phases_reported_together() {
    let code = r#"
        spec pricing

        data money: measure
          -> unit eur: 1
          -> unit usd: 0.84

        data price    : money
        data quantity : number -> minimum 0
        data is_member: false

        rule discount: 0%
          unless quantity >= 10 then 10%
          unless quantity >= 50 then 20%
          unless is_member then 15

        rule total: price * quantity - non_existent_rule
          unless price > 100 usd then veto "This price is too high."
    "#;
    let mut engine = Engine::new();
    engine.load(("pricing.lemma", code)).unwrap();
    let errors = engine.validate().unwrap_err();
    let messages = errors
        .iter()
        .map(|error| match error {
            Error::Source(issue) => {
                let at = issue.source.as_ref().unwrap();
                let message = &issue.message;
                assert_eq!(at.file, "pricing.lemma");
                message.as_str()
            }
            e => panic!("{e:?}"),
        })
        .collect::<Vec<_>>();
    assert_eq!(
        messages,
        [
            "The branch returns a different data type from the rule.",
            "Spec 'pricing' has no property 'non_existent_rule'."
        ]
    );
}

#[test]
fn unversioned_spec_missing_dep_message_names_specs() {
    let code = r#"
spec app
uses z: no_such_dep
rule r: 1
"#;
    source_error(
        "t.lemma",
        code,
        "Spec 'app' requires the unknown spec 'no_such_dep'.",
    );
}

#[test]
fn unversioned_consumer_temporal_coverage_gap_names_consumer_and_dep() {
    let code = r#"
spec app
uses d: dep
rule r: d.x

spec dep 2025-12-01
data x: 1
"#;
    let err = document::plan_all(&mut Engine::new(), ("gap.lemma", code)).unwrap_err();
    let Error::DependencyGap { at, message, .. } = err else {
        panic!("{err:?}")
    };
    assert_eq!(at.file, "gap.lemma");
    assert_eq!(message,"'app' depends on 'dep', but 'app' has no effective date and the first 'dep' starts at 2025-12-01.");
}

#[test]
fn compare_number_with_text_uses_lowercase_type_names() {
    let code = r#"
spec test
rule r: 1 > "x"
"#;
    source_error("test.lemma", code, "Cannot compare number and text.");
}

#[test]
fn logical_and_non_boolean_left_uses_lowercase() {
    let code = r#"
spec test
rule r: 1 and true
"#;
    source_error(
        "test.lemma",
        code,
        "and requires boolean operand 1, got number",
    );
}

#[test]
fn logical_and_non_boolean_right_uses_lowercase() {
    let code = r#"
spec test
data flag: boolean
rule r: flag and 5
"#;
    source_error(
        "test.lemma",
        code,
        "and requires boolean operand 2, got number",
    );
}

#[test]
fn logical_or_non_boolean_left_uses_lowercase() {
    let code = r#"
spec test
rule r: 1 or true
"#;
    source_error(
        "test.lemma",
        code,
        "or requires boolean operand 1, got number",
    );
}

#[test]
fn logical_or_non_boolean_right_uses_lowercase() {
    let code = r#"
spec test
data flag: boolean
rule r: flag or 5
"#;
    source_error(
        "test.lemma",
        code,
        "or requires boolean operand 2, got number",
    );
}

#[test]
fn logical_negation_non_boolean_uses_lowercase() {
    let code = r#"
spec test
rule r: not 1
"#;
    source_error(
        "test.lemma",
        code,
        "not requires a boolean operand, got number",
    );
}

#[test]
fn unless_condition_non_boolean_uses_lowercase() {
    let code = r#"
spec test
rule r: 0
  unless 1 then 1
"#;
    source_error(
        "test.lemma",
        code,
        "unless requires a boolean condition, got number",
    );
}

#[test]
fn math_function_requires_number_uses_lowercase() {
    let code = r#"
spec test
rule r: sqrt true
"#;
    source_error("test.lemma", code, "sqrt requires a number, got boolean");
}
