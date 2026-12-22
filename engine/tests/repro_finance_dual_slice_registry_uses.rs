#![cfg(feature = "compiler")]

#[test]
fn wasm_dep_batch_user_dual_slice_finance_must_not_share_plan_blob_with_foreign_finance() {
    let mut engine = lemma_engine::Engine::new();
    let code = format!(
        r#"{consumer}

{constants}

{tess}

{collide}"#,
        consumer = r#"repo x

spec finance

  rule x:
    4


spec finance 2024-01-02

  uses c: @benrogmans/test constants

  uses b: @benrogmans/tess x

  rule x:
    c.pi"#,
        constants = r#"repo @benrogmans/test

spec constants
data pi: 3.14"#,
        tess = r#"repo @benrogmans/tess

spec x
rule ready: true"#,
        collide = r#"repo collide

spec finance
rule sentinel: false"#,
    );
    engine.load(("wasm-bundle-dep", code.as_str())).unwrap();
    for (repo, expected) in [("x", "x"), ("collide", "sentinel")] {
        let plan = engine.plan((repo, "finance")).unwrap();
        let rules = plan
            .show("2026-06-01")
            .unwrap()
            .declaration
            .rules
            .iter()
            .map(|r| r.name.as_str())
            .collect::<Vec<_>>();
        assert_eq!(rules, [expected]);
    }
}
