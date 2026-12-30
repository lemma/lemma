#![cfg(feature = "compiler")]

//! Rule references bound to input slots must respect the declared type.
#[path = "support/document.rs"]
pub mod document;

#[test]
fn rule_target_via_with_binding_plans_after_phase4_cache_clear() {
    let code = r#"
spec inner
data slot: number

spec source_spec
data v: 5
rule computed: v * 2

spec outer
uses i: inner
  -> with slot: src.computed
uses src: source_spec
rule r: i.slot
"#;
    let plan = document::load_ok(code).plan("outer").unwrap();
    let answer = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(answer["r"], 10);
    assert_eq!(
        plan.primitive("2026", "r"),
        Some(lemma_engine::parsing::PrimitiveKind::Number)
    );
    assert!(answer["r"].explain().iter().any(|s| s.path() == "i.slot"));
}

#[test]
fn rule_target_with_binding_type_mismatch_errors_after_phase4_merge() {
    let code = r#"
spec inner
data slot: number

spec source_spec
rule computed: "not-a-number"

spec outer
uses i: inner
  -> with slot: src.computed
uses src: source_spec
rule r: i.slot
"#;
    let err = document::plan_all(&mut lemma_engine::Engine::new(), code)
        .expect_err("text supplied to a number slot");
    let lemma_engine::Error::Source(issue) = err else {
        panic!("{err:?}")
    };
    let at = issue.source.unwrap();
    let message = issue.message;
    assert_eq!(&code[at.start..at.end], "with slot: src.computed");
    assert_eq!(message, "binding data type mismatch: expected a number");
}
