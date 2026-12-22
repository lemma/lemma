#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn evaluate_plan_does_not_commit_typedecl_suggestion() {
    let plan = document::load_ok(
        r#"
        spec s
        data n: number -> suggest 42
        rule r: n
    "#,
    )
    .plan("s")
    .unwrap();
    assert_eq!(plan.suggestion("2026", "n").unwrap().to_string(), "42");
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(document::present_paths(&a, "r"), ["n"]);
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {"n":42})
        .unwrap();
    assert_eq!(a["r"], 42);
}

#[test]
fn show_shows_suggestion_not_prefilled_without_overlay() {
    let plan = document::load_ok(
        r#"
        spec s
        data n: number -> suggest 42
        rule r: n
    "#,
    )
    .plan("s")
    .unwrap();
    assert_eq!(plan.suggestion("2026", "n").unwrap().to_string(), "42");
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(document::present_paths(&a, "r"), ["n"]);
}

#[test]
fn template_literal_with_prefills_nested_slot_not_suggestion() {
    let engine = document::load_ok(
        r#"
spec a
data x: number -> minimum 0 -> suggest 1
rule r: x

spec a/template
uses a
  -> with x: 2
rule r: a.r
"#,
    );
    let base = engine.plan("a").unwrap();
    assert_eq!(base.suggestion("2026", "x").unwrap().to_string(), "1");
    let a = base
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(document::present_paths(&a, "r"), ["x"]);
    let plan = engine.plan("a/template").unwrap();
    assert_eq!(plan.needed_by("2026", "a.x"), None);
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(a["r"], 2);
}

#[test]
fn show_omits_inner_with_literal_through_uses_chain() {
    let engine = document::load_ok(
        r#"
spec a
data x: number
  -> minimum 4

spec b
uses a
  -> with x: 6

spec c
uses b
rule z: b.a.x
"#,
    );
    let plan = engine.plan("c").unwrap();
    assert_eq!(plan.needed_by("2026", "b.a.x"), None);
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(a["z"], 6);
}

#[test]
fn show_inner_with_overrides_leaf_data_literal() {
    let engine = document::load_ok(
        r#"
spec a
data x: 1

spec b
uses a
  -> with x: 2

spec c
uses b
rule z: b.a.x
"#,
    );
    let plan = engine.plan("c").unwrap();
    assert_eq!(plan.needed_by("2026", "b.a.x"), None);
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(a["z"], 2);
}

#[test]
fn show_inner_with_through_three_uses_hops() {
    let engine = document::load_ok(
        r#"
spec a
data x: number
  -> minimum 4

spec b
uses a
  -> with x: 6

spec c
uses b

spec d
uses c
rule z: c.b.a.x
"#,
    );
    let plan = engine.plan("d").unwrap();
    assert_eq!(plan.needed_by("2026", "c.b.a.x"), None);
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(a["z"], 6);
}

#[test]
fn show_outer_deep_with_cannot_rebind_sealed_inner_with() {
    let source = r#"
spec a
data x: number

spec b
uses a
  -> with x: 6

spec c
uses b
  -> with a.x: 9
rule z: b.a.x
"#;
    assert_eq!(
        document::load_err(source),
        "source-1.lemma:43..52: duplicate binding for x"
    );
    let open = source.replace("  -> with x: 6\n", "");
    let engine = document::load_ok(open);
    let plan = engine.plan("c").unwrap();
    assert_eq!(plan.needed_by("2026", "b.a.x"), None);
    assert_eq!(
        plan.evaluate("2026", "2026", lemma_engine::data! {})
            .unwrap()["z"],
        9
    );
}

#[test]
fn evaluate_cannot_override_inner_with_listed_on_show() {
    let engine = document::load_ok(
        r#"
spec a
data x: number
  -> minimum 4

spec b
uses a
  -> with x: 6

spec c
uses b
rule z: b.a.x
"#,
    );
    let plan = engine.plan("c").unwrap();
    assert_eq!(plan.needed_by("2026", "b.a.x"), None);
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(a["z"], 6);
    assert!(matches!(
        plan.evaluate("2026", "2026", lemma_engine::data! {"b.a.x":8}),
        Err(lemma_engine::Error::Input(
            lemma_engine::runtime::RequestError::Intake
        ))
    ));
}
