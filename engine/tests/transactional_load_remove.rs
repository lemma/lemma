#![cfg(feature = "compiler")]

use lemma_engine::{Data, Engine};

fn loaded() -> Engine {
    let mut engine = Engine::new();
    engine
        .load((
            "dep.lemma",
            r#"
spec dep
data value: 10
rule out: value"#,
        ))
        .unwrap();
    engine
        .load((
            "consumer.lemma",
            r#"spec consumer
uses d: dep
rule total: d.value
"#,
        ))
        .unwrap();
    engine.validate().unwrap();
    engine
}

#[test]
fn failed_load_leaves_prior_specs_and_plans_intact() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec good
data x: 1
rule y: x
"#,
        )
        .unwrap();
    let before = engine.plan("good").unwrap();
    let mut draft = engine.clone();
    draft
        .load((
            "bad.lemma",
            r#"
spec consumer
uses @missing/dep some_spec
data x: number
rule y: x + some_spec.value
"#,
        ))
        .unwrap();
    let errors = draft.validate().expect_err("missing dependency");
    assert_eq!(errors.len(), 1);
    assert_eq!(
        engine
            .specs()
            .map(|spec| spec.declaration.name.as_str())
            .collect::<Vec<_>>(),
        ["good"]
    );
    assert!(engine
        .plan("consumer")
        .and_then(|plan| plan.show("2026").map(drop))
        .is_err());
    let saved = before.evaluate("2026", "2026", Data::new()).unwrap();
    let after = engine
        .evaluate("good", "2026", "2026", Data::new())
        .unwrap();
    assert_eq!(saved["y"].format(), Some("1"));
    assert_eq!(
        serde_json::to_value(saved).unwrap(),
        serde_json::to_value(after).unwrap()
    );
}

#[test]
fn remove_rolls_back_when_replan_fails() {
    let mut engine = loaded();
    let before = engine.plan("consumer").unwrap();
    engine
        .remove("dep.lemma")
        .expect_err("dependent must stay valid");
    assert_eq!(engine.specs().count(), 2);
    assert_eq!(
        engine
            .plan("dep")
            .unwrap()
            .show("2026")
            .unwrap()
            .declaration
            .name,
        "dep"
    );
    for plan in [before, engine.plan("consumer").unwrap()] {
        assert_eq!(
            plan.evaluate("2026", "2026", Data::new()).unwrap()["total"].format(),
            Some("10")
        );
    }
}

#[test]
fn update_replaces_spec_with_dependents() {
    let mut engine = loaded();
    let before = engine.plan("consumer").unwrap();
    engine
        .replace(
            "dep.lemma",
            r#"
spec dep
data value: 20
rule out: value
"#,
        )
        .unwrap();
    assert_eq!(
        engine
            .evaluate("consumer", "2026", "2026", Data::new())
            .unwrap()["total"]
            .format(),
        Some("20")
    );
    assert_eq!(
        before.evaluate("2026", "2026", Data::new()).unwrap()["total"].format(),
        Some("10")
    );
}

#[test]
fn update_rolls_back_when_new_source_invalid() {
    let mut engine = loaded();
    let before = engine
        .evaluate("consumer", "2026", "2026", Data::new())
        .unwrap();
    engine
        .replace(
            "dep.lemma",
            r#"
spec dep
uses missing: nonexistent_spec
data value: 99
rule out: value + missing.x
"#,
        )
        .expect_err("invalid dependency");
    let after = engine
        .evaluate("consumer", "2026", "2026", Data::new())
        .unwrap();
    assert_eq!(engine.specs().count(), 2);
    assert_eq!(after["total"].format(), Some("10"));
    assert_eq!(
        serde_json::to_value(before).unwrap(),
        serde_json::to_value(after).unwrap()
    );
}
