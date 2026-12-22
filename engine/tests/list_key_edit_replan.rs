#![cfg(feature = "compiler")]

//! Same-engine edits of instance-list keys, row fields, and element data must
//! replan or reject through planning, never abort at planning or evaluation.

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::Engine;
const BASE: &str = r#"spec xx
data z: number
data name: text
spec test
uses xx
data zz: xx list
  -> key z
  -> with z: 5, name: "b"
  -> with z: 7, name: "a"
rule x:
  zz -> avg z
"#;
fn evaluate(engine: &Engine, spec: &str, rule: &str) -> lemma_engine::Outcome {
    engine
        .evaluate(spec, "2026", "2026", lemma_engine::data! {})
        .unwrap()
        .get(rule)
        .unwrap()
}
fn loaded_base() -> Engine {
    let mut engine = Engine::new();
    engine.load(("order.lemma", BASE)).unwrap();
    assert_eq!(evaluate(&engine, "test", "x"), 6);
    engine
}
#[test]
fn renamed_key_and_row_fields_replan_without_panic() {
    let mut engine = loaded_base();
    let renamed = BASE
        .replace("data z: number", "data score: number")
        .replace("-> key z", "-> key score")
        .replace("-> with z:", "-> with score:")
        .replace("zz -> avg z", "zz -> avg score");
    engine
        .replace("order.lemma", &renamed)
        .expect("renamed key must replan");
    assert_eq!(evaluate(&engine, "test", "x"), 6);
}

#[test]
fn key_only_change_replans_without_panic() {
    let mut engine = loaded_base();
    let key_on_name = BASE.replace("-> key z", "-> key name");
    engine
        .replace("order.lemma", &key_on_name)
        .expect("key-only change must replan");
    assert_eq!(evaluate(&engine, "test", "x"), 6);
}

#[test]
fn row_value_edit_replans() {
    let mut engine = loaded_base();
    let edited = BASE.replace("-> with z: 7, name: \"a\"", "-> with z: 9, name: \"a\"");
    engine
        .replace("order.lemma", &edited)
        .expect("row edit must replan");
    assert_eq!(evaluate(&engine, "test", "x"), 7);
}

#[test]
fn renamed_element_field_still_used_by_rows_is_planning_error() {
    let mut engine = loaded_base();
    let element_renamed = BASE.replace("data name: text", "data label: text");
    let result = engine.replace("order.lemma", &element_renamed);
    assert!(
        result.is_err(),
        "rows still reading `name` must fail planning, not evaluation"
    );
    assert_eq!(evaluate(&engine, "test", "x"), 6);
}

#[test]
fn duplicate_key_introduced_is_planning_error() {
    let mut engine = loaded_base();
    let duplicated = BASE.replace(
        "  -> with z: 7, name: \"a\"",
        "  -> with z: 7, name: \"a\"\n  -> with z: 5, name: \"c\"",
    );
    let result = engine.replace("order.lemma", &duplicated);
    assert!(
        result.is_err(),
        "duplicate source key must be a planning error"
    );
    assert_eq!(evaluate(&engine, "test", "x"), 6);
}

#[test]
fn undefined_key_field_is_planning_error() {
    let mut engine = loaded_base();
    let undefined_key = BASE.replace("-> key z", "-> key nope");
    let result = engine.replace("order.lemma", &undefined_key);
    assert!(
        result.is_err(),
        "undefined key field must be a planning error"
    );
    assert_eq!(evaluate(&engine, "test", "x"), 6);
}

#[test]
fn element_key_type_change_is_planning_error() {
    let mut engine = loaded_base();
    let retyped = BASE.replace("data z: number", "data z: text");
    let result = engine.replace("order.lemma", &retyped);
    assert!(
        result.is_err(),
        "retyped element key must be a planning error"
    );
    assert_eq!(evaluate(&engine, "test", "x"), 6);
}

#[test]
fn dependency_type_change_under_element_is_planning_error() {
    let source = r#"spec dd 2025-01-01
data code: number

spec dd 2026-01-01
data code: text

spec xx
uses dd
data z: dd.code

spec test 2025-01-01
uses xx
data zz: xx list
  -> key z
  -> with z: 5
  -> with z: 7
rule x:
  zz -> count
"#;
    let mut engine = lemma_engine::Engine::new();
    let result = document::plan_all(&mut engine, source);
    assert!(
        result.is_err(),
        "a type change across dependency versions under a list element must fail planning"
    );
}

#[test]
fn edit_of_unrelated_consumer_preserves_existing_and_new_list_results() {
    let source = format!("{BASE}spec report\nuses t: test\nrule y: t.x\n");
    let mut engine = Engine::new();
    engine.load(("order.lemma", source.as_str())).unwrap();
    let before = engine.plan("test").unwrap();
    assert_eq!(evaluate(&engine, "report", "y"), 6);
    let consumer_edited = source.replace("rule y: t.x", "rule y: t.x + 1");
    engine.replace("order.lemma", &consumer_edited).unwrap();
    let after = engine.plan("test").unwrap();
    assert_eq!(
        before
            .evaluate("2026", "2026", lemma_engine::data! {})
            .unwrap()["x"],
        6
    );
    assert_eq!(
        after
            .evaluate("2026", "2026", lemma_engine::data! {})
            .unwrap()["x"],
        6
    );
    assert_eq!(evaluate(&engine, "report", "y"), 7);
}
