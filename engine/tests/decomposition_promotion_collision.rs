#![cfg(feature = "compiler")]

//! Decomposition promotion with cross-book `units` basename collision (bugs.md §1–§3).

#[path = "support/document.rs"]
pub mod document;

#[test]
fn area_calc_promotes_to_sqwidget() {
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(
        &mut engine,
        (
            "decomposition_promotion_collision.lemma",
            r#"book alpha
spec units
data length: measure
  -> unit widget: 1
data area: measure
  -> unit sqwidget: widget*widget

spec worker
uses myunits: alpha units
data l: 3 widget
data w: 4 widget
rule area_calc: l * w
"#,
        ),
    )
    .unwrap();
    let answer = engine
        .evaluate(("alpha", "worker"), "2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(answer["area_calc"].format(), Some("12 sqwidget"));
}
