#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
const INNER_SPEC: &str = r#"spec product_structure
data primary_weight: measure
  -> unit kilogram: 1
  -> minimum 0 kilogram
"#;
#[test]
fn fill_bare_number_into_measure_slot_returns_planning_error() {
    let code = format!(
        r#"{INNER_SPEC}
spec almonds
uses product_structure
  -> with primary_weight: 10
"#
    );
    let err = document::load_err(code);
    assert_eq!(
        err,
        "source-1.lemma:140..163: binding data type mismatch: expected a compatible measure unit"
    );
}

#[test]
fn fill_text_into_measure_slot_returns_planning_error() {
    let code = format!(
        r#"{INNER_SPEC}
spec almonds
uses product_structure
  -> with primary_weight: "hello"
"#
    );
    let err = document::load_err(code);
    assert_eq!(
        err,
        "source-1.lemma:140..168: binding data type mismatch: expected a compatible measure unit"
    );
}

#[test]
fn fill_number_into_boolean_slot_returns_planning_error() {
    let code = r#"spec inner
data flag: boolean

spec outer
uses inner
  -> with flag: 10
"#;
    let err = document::load_err(code);
    assert_eq!(
        err,
        "source-1.lemma:58..71: binding data type mismatch: expected a boolean"
    );
}

#[test]
fn fill_measure_with_unit_succeeds() {
    let code = format!(
        r#"{INNER_SPEC}
spec almonds
uses product_structure
  -> with primary_weight: 10 kilogram
"#
    );
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(&mut engine, &code).expect("plan");
}

#[test]
fn fill_bare_number_into_literal_measure_slot_returns_planning_error() {
    let code = r#"
spec inner
uses lemma units
data weight: 5 kilogram

spec outer
uses lemma units
uses inner
  -> with weight: 10
"#;
    let err = document::load_err(code);
    assert_eq!(
        err,
        "source-1.lemma:98..113: binding data type mismatch: expected a compatible measure unit"
    );
}

#[test]
fn fill_text_into_literal_number_slot_returns_planning_error() {
    let code = r#"
spec inner
data rate: 5

spec outer
uses inner
  -> with rate: "fast"
"#;
    let err = document::load_err(code);
    assert_eq!(
        err,
        "source-1.lemma:53..70: binding data type mismatch: expected a number"
    );
}

#[test]
fn fill_compatible_unit_into_literal_measure_slot_succeeds() {
    let code = r#"
spec inner
uses lemma units
data weight: 5 kilogram

spec outer
uses lemma units
uses inner
  -> with weight: 10 kilogram
"#;
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(&mut engine, code).expect("plan");
}

#[test]
fn binding_type_errors_follow_with_source_order() {
    let mut engine = lemma_engine::Engine::new();
    engine
        .load(
            r#"
spec inner
data zeta: number
data alpha: number

spec outer
uses inner
  -> with alpha: "no"
  -> with zeta: "also no"
"#,
        )
        .unwrap();
    let errors = engine.validate().unwrap_err();
    assert_eq!(errors.len(), 2, "{errors:?}");
    assert_eq!(
        errors.iter().map(ToString::to_string).collect::<Vec<_>>(),
        [
            "source-1.lemma:77..93: binding data type mismatch: expected a number",
            "source-1.lemma:99..119: binding data type mismatch: expected a number"
        ]
    );
}

#[test]
fn fill_foreign_unit_into_literal_measure_slot_returns_planning_error() {
    let code = r#"
spec inner
uses lemma units
data weight: 5 kilogram

spec outer
uses lemma units
uses inner
  -> with weight: 10 eur
"#;
    let err = document::load_err(code);
    assert_eq!(err, "source-1.lemma:98..117: Unknown unit 'eur'");
}
