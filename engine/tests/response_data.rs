#![cfg(feature = "compiler")]

//! Report the current missing inputs and distinguish possible future reads.
#[path = "support/document.rs"]
pub mod document;
use document::{load_ok, present_paths};
use lemma_engine::{data, Requirement};
const CHOOSER_LEMMA: &str = r#"
spec chooser

data mode: text -> options "simple", "complex"
data simple_input: number
data complex_input_a: number
data complex_input_b: number

rule result: veto "pick mode"
  unless mode is "simple" then simple_input
  unless mode is "complex" then complex_input_a + complex_input_b
"#;

#[test]
fn missing_data_only_for_requested_rules_live_inputs() {
    let plan = load_ok(
        r#"
spec demo
uses lemma std
data expensive: 10
data threshold: number
data unrelated: 5
rule main: expensive * 2
  unless now > 1970-01-01 then threshold + 1
rule other: unrelated * 2
"#,
    )
    .plan("demo")
    .unwrap();
    let answer = plan
        .evaluate("2026-03-07", "2026-03-07", data! {"threshold":4})
        .unwrap();
    assert_eq!(answer["main"], 5);
    assert!(present_paths(&answer, "main").is_empty());
    assert!(answer["main"]
        .explain()
        .iter()
        .all(|s| !matches!(s.path().as_str(), "expensive" | "unrelated" | "other")));
}

#[test]
fn missing_data_lists_unbound_reachable_inputs() {
    let plan = load_ok(
        r#"
spec demo
data supplied: number
data missing: number
rule main: supplied + missing
"#,
    )
    .plan("demo")
    .unwrap();
    let answer = plan
        .evaluate("2026-03-07", "2026-03-07", data! {"supplied":4})
        .unwrap();
    assert_eq!(present_paths(&answer, "main"), ["missing"]);
}

#[test]
fn missing_data_reports_all_unbound_operands() {
    let plan = load_ok(
        r#"
spec demo
data a: number
data b: number
data c: number
rule main: a + b + c
"#,
    )
    .plan("demo")
    .unwrap();
    let answer = plan.evaluate("2026-03-07", "2026-03-07", data! {}).unwrap();
    assert!(answer["main"].value().is_none());
    assert_eq!(present_paths(&answer, "main"), ["a", "b", "c"]);
}

#[test]
fn missing_data_follows_rule_target_reference() {
    let plan = load_ok(
        r#"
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
"#,
    )
    .plan("outer")
    .unwrap();
    let answer = plan.evaluate("2026-03-07", "2026-03-07", data! {}).unwrap();
    assert!(present_paths(&answer, "r").is_empty());
    assert_eq!(answer["r"], 10);
}

#[test]
fn suggest_does_not_bind_prefill_does() {
    let plan = load_ok(
        r#"
spec demo
data prefilled: 10
data suggested: number -> suggest 5
data required: number
rule main: prefilled + suggested + required
"#,
    )
    .plan("demo")
    .unwrap();
    let answer = plan.evaluate("2026-03-07", "2026-03-07", data! {}).unwrap();
    assert_eq!(present_paths(&answer, "main"), ["suggested", "required"]);
    assert_eq!(
        plan.suggestion("2026-03-07", "suggested")
            .unwrap()
            .to_string(),
        "5"
    );
    assert!(answer["suggested"].value().is_none());
    assert_eq!(answer["prefilled"], 10);
    assert!(answer["main"].value().is_none());
}

#[test]
fn invalid_overlay_veto_binds_path_not_missing() {
    let plan = load_ok(
        r#"
spec demo
data amount: number -> minimum 0
rule main: amount * 2
"#,
    )
    .plan("demo")
    .unwrap();
    let answer = plan
        .evaluate("2026-03-07", "2026-03-07", data! {"amount":-5})
        .unwrap();
    let v = answer["main"].violations();
    assert_eq!(v.len(), 1);
    assert_eq!(v[0].path, "amount");
    assert_eq!(v[0].requirement, Requirement::Minimum);
    assert!(answer["main"].value().is_none());
    assert!(answer["main"].needed().is_empty());
}

#[test]
fn missing_data_prunes_dead_branch_after_unless_discriminator() {
    let plan = load_ok(CHOOSER_LEMMA).plan("chooser").unwrap();
    let answer = plan
        .evaluate("2026-03-07", "2026-03-07", data! {"mode":"simple"})
        .unwrap();
    assert_eq!(present_paths(&answer, "result"), ["simple_input"]);
    for key in ["complex_input_a", "complex_input_b"] {
        assert!(!answer["result"].needed().contains(key));
    }
}

#[test]
fn missing_data_prunes_simple_branch_when_mode_is_complex() {
    let plan = load_ok(CHOOSER_LEMMA).plan("chooser").unwrap();
    let answer = plan
        .evaluate("2026-03-07", "2026-03-07", data! {"mode":"complex"})
        .unwrap();
    assert_eq!(
        present_paths(&answer, "result"),
        ["complex_input_a", "complex_input_b"]
    );
    assert!(!answer["result"].needed().contains("simple_input"));
}

#[test]
fn missing_data_order_follows_evaluation_order() {
    let plan = load_ok(CHOOSER_LEMMA).plan("chooser").unwrap();
    let answer = plan.evaluate("2026-03-07", "2026-03-07", data! {}).unwrap();
    assert_eq!(present_paths(&answer, "result"), ["mode"]);
    for key in ["complex_input_a", "complex_input_b", "simple_input"] {
        assert!(answer["result"].needed().contains(key));
    }
    assert!(answer["result"].explain().iter().all(|s| !matches!(
        s.path().as_str(),
        "complex_input_a" | "complex_input_b" | "simple_input"
    )));
}

#[test]
fn suggest_metadata_lives_on_show_not_run() {
    let plan = load_ok(
        r#"
spec demo
data n: number -> suggest 42
rule main: n
"#,
    )
    .plan("demo")
    .unwrap();
    let answer = plan.evaluate("2026-03-07", "2026-03-07", data! {}).unwrap();
    assert_eq!(
        plan.suggestion("2026-03-07", "n").unwrap().to_string(),
        "42"
    );
    assert_eq!(present_paths(&answer, "main"), ["n"]);
}
