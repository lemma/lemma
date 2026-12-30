#![cfg(feature = "compiler")]

//! Unknown and duplicate paths fail intake. Failed checks affect dependent rules.
#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{data, Error, Requirement};

#[test]
fn import_alias_override_ignored_missing_leaf_if_needed() {
    let engine = document::load_ok(
        r#"
spec inner
data amount: number

spec outer
uses p: inner
rule total: p.amount
"#,
    );
    let err = engine
        .evaluate("outer", "2026", "2026", data! {"p":42})
        .err()
        .expect("invalid request");
    assert!(
        matches!(
            err,
            Error::Input(lemma_engine::runtime::RequestError::Intake)
        ),
        "{err:?}"
    );
    let answer = engine.evaluate("outer", "2026", "2026", data! {}).unwrap();
    assert_eq!(document::present_paths(&answer, "total"), ["p.amount"]);
    assert!(answer["total"].value().is_none());
}

#[test]
fn ignored_typo_suggests_on_missing_data() {
    let engine = document::load_ok(
        r#"
spec s
data age: number
rule r: age
"#,
    );
    let err = engine
        .evaluate("s", "2026", "2026", data! {"agge":1})
        .err()
        .expect("invalid request");
    assert!(
        matches!(&err,Error::UnknownInput{path,suggestion:Some(suggestion)} if suggestion=="age" && path=="agge"),
        "{err:?}"
    );
    let answer = engine.evaluate("s", "2026", "2026", data! {}).unwrap();
    assert_eq!(document::present_paths(&answer, "r"), ["age"]);
    assert!(answer["r"].value().is_none());
}

#[test]
fn bound_key_no_typo_nag_for_extra_ignored() {
    let engine = document::load_ok(
        r#"
spec s
data age: number
rule r: age
"#,
    );
    let err = engine
        .evaluate("s", "2026", "2026", data! {"age":1,"agge":2})
        .err()
        .expect("invalid request");
    assert!(
        matches!(&err,Error::UnknownInput{path,suggestion:None} if path=="agge"),
        "{err:?}"
    );
    let answer = engine
        .evaluate("s", "2026", "2026", data! {"age":1})
        .unwrap();
    assert_eq!(answer["r"], 1);
}

#[test]
fn duplicate_canonical_keys_request_error() {
    let engine = document::load_ok(
        r#"
spec s
data age: number
rule r: age
"#,
    );
    let err = engine
        .evaluate("s", "2026", "2026", data! {"Age":1,"age":2})
        .err()
        .expect("invalid request");
    assert!(
        matches!(
            err,
            Error::Input(lemma_engine::runtime::RequestError::DuplicateKey(1))
        ),
        "{err:?}"
    );
}

#[test]
fn maximum_constraint_vetoes_dependent_rule_others_still_evaluate() {
    let engine = document::load_ok(
        r#"
spec s
data x: number -> maximum 30
data y: number
rule uses_x: x * 2
rule uses_y: y * 2
"#,
    );
    let answer = engine
        .evaluate("s", "2026", "2026", data! {"x":42,"y":3})
        .unwrap();
    assert!(answer["uses_x"].value().is_none());
    let failures = answer["uses_x"].violations();
    assert_eq!(failures.len(), 1);
    assert_eq!(failures[0].path, "x");
    assert_eq!(failures[0].requirement, Requirement::Maximum);
    assert_eq!(answer["uses_y"], 6);
}

#[test]
fn parse_failure_vetoes_dependent_rule() {
    let engine = document::load_ok(
        r#"
spec s
data age: number
rule r: age
"#,
    );
    let answer = engine
        .evaluate("s", "2026", "2026", data! {"age":"thirty"})
        .unwrap();
    assert!(answer["r"].value().is_none());
    let failures = answer["r"].violations();
    assert_eq!(failures.len(), 1);
    assert_eq!(failures[0].path, "age");
    assert_eq!(failures[0].requirement, Requirement::Shape);
}

#[test]
fn default_never_auto_commits() {
    let engine = document::load_ok(
        r#"
spec s
data age: number -> suggest 18
rule r: age
"#,
    );
    let answer = engine.evaluate("s", "2026", "2026", data! {}).unwrap();
    assert_eq!(document::present_paths(&answer, "r"), ["age"]);
    assert!(answer["r"].value().is_none());
}

#[test]
fn typo_with_default_still_missing() {
    let engine = document::load_ok(
        r#"
spec s
data age: number -> suggest 18
rule r: age
"#,
    );
    let err = engine
        .evaluate("s", "2026", "2026", data! {"agge":99})
        .err()
        .expect("invalid request");
    assert!(
        matches!(&err,Error::UnknownInput{path,suggestion:Some(suggestion)} if suggestion=="age" && path=="agge"),
        "{err:?}"
    );
    let answer = engine.evaluate("s", "2026", "2026", data! {}).unwrap();
    assert_eq!(document::present_paths(&answer, "r"), ["age"]);
    assert!(answer["r"].value().is_none());
}

#[test]
fn typo_hint_case_insensitive() {
    let engine = document::load_ok(
        r#"
spec s
data age: number
rule r: age
"#,
    );
    let err = engine
        .evaluate("s", "2026", "2026", data! {"Agge":1})
        .err()
        .expect("invalid request");
    assert!(
        matches!(&err,Error::UnknownInput{path,suggestion:Some(suggestion)} if suggestion=="age" && path=="Agge"),
        "{err:?}"
    );
    let answer = engine.evaluate("s", "2026", "2026", data! {}).unwrap();
    assert_eq!(document::present_paths(&answer, "r"), ["age"]);
    assert!(answer["r"].value().is_none());
}
