#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn show_omits_repository_for_unnamed_workspace_local_paths_empty() {
    let mut engine = lemma_engine::Engine::new();
    engine
        .load((
            "local.lemma",
            r#"
spec s
data n: number
rule r: n
"#,
        ))
        .unwrap();
    let plan = engine.plan("s").unwrap();
    assert!(plan.show("2026").unwrap().repository.is_none());
    assert_eq!(
        plan.show("2026").unwrap().declaration.data[0]
            .reference
            .to_string(),
        "n"
    );
    assert_eq!(plan.show("2026").unwrap().declaration.rules[0].name, "r");
}

#[test]
fn show_interns_named_repository() {
    let mut engine = lemma_engine::Engine::new();
    engine
        .load((
            "alpha.lemma",
            r#"repo alpha
spec duped
rule answer: 1
"#,
        ))
        .unwrap();
    engine
        .load((
            "beta.lemma",
            r#"repo beta
spec duped
rule answer: 99
"#,
        ))
        .unwrap();
    let plan = engine.plan(("alpha", "duped")).unwrap();
    assert_eq!(
        plan.show("2026").unwrap().repository.as_deref(),
        Some("alpha")
    );
    assert_eq!(
        plan.evaluate("2026", "2026", lemma_engine::data! {})
            .unwrap()["answer"],
        1
    );
}

#[test]
fn show_data_path_one_level_same_repo_import() {
    let mut engine = lemma_engine::Engine::new();
    engine
        .load((
            "compose.lemma",
            r#"
spec pricing
data price: number

spec cashier
uses calc: pricing
rule total: calc.price
"#,
        ))
        .unwrap();
    let plan = engine.plan("cashier").unwrap();
    let id = plan.identity_at("2026", "calc").unwrap();
    assert_eq!(id.name, "pricing");
    assert_eq!(id.repository.as_deref(), None);
    assert_eq!(plan.needed_by("2026", "calc.price"), Some(vec!["total"]));
}

#[test]
fn show_data_path_two_level_unnamed_import() {
    let mut engine = lemma_engine::Engine::new();
    engine
        .load((
            "nested.lemma",
            r#"
spec leaf
data x: number

spec mid
uses b: leaf

spec outer
uses a: mid
rule r: a.b.x
"#,
        ))
        .unwrap();
    let plan = engine.plan("outer").unwrap();
    let id = plan.identity_at("2026", "a").unwrap();
    assert_eq!(id.name, "mid");
    assert_eq!(id.repository.as_deref(), None);
    let id = plan.identity_at("2026", "a.b").unwrap();
    assert_eq!(id.name, "leaf");
    assert_eq!(id.repository.as_deref(), None);
    assert_eq!(plan.needed_by("2026", "a.b.x"), Some(vec!["r"]));
}

#[test]
fn show_data_path_cross_repo_same_spec_basename() {
    let mut engine = lemma_engine::Engine::new();
    engine
        .load((
            "alpha.lemma",
            r#"repo alpha
spec duped
data n: number
"#,
        ))
        .unwrap();
    engine
        .load((
            "beta.lemma",
            r#"repo beta
spec duped
data n: number
"#,
        ))
        .unwrap();
    engine
        .load((
            "consumer.lemma",
            r#"
spec consumer
uses a: alpha duped
uses b: beta duped
rule left: a.n
rule right: b.n
"#,
        ))
        .unwrap();
    let plan = engine.plan("consumer").unwrap();
    let id = plan.identity_at("2026", "a").unwrap();
    assert_eq!(id.name, "duped");
    assert_eq!(id.repository.as_deref(), Some("alpha"));
    let id = plan.identity_at("2026", "b").unwrap();
    assert_eq!(id.name, "duped");
    assert_eq!(id.repository.as_deref(), Some("beta"));
    assert_eq!(plan.needed_by("2026", "a.n"), Some(vec!["left"]));
    assert_eq!(plan.needed_by("2026", "b.n"), Some(vec!["right"]));
}

#[test]
fn show_lemma_units_segment_has_lemma_repository() {
    let mut engine = lemma_engine::Engine::new();
    engine
        .load((
            "units_user.lemma",
            r#"
spec s
uses u: lemma std
data elapsed: u.duration
rule r: elapsed
"#,
        ))
        .unwrap();
    let plan = engine.plan("s").unwrap();
    let id = plan.identity_at("2026", "u").unwrap();
    assert_eq!(id.name, "std");
    assert_eq!(id.repository.as_deref(), Some("lemma"));
    assert_eq!(plan.needed_by("2026", "elapsed"), Some(vec!["r"]));
    let lemma_engine::parsing::DataValue::Definition {
        base: Some(base), ..
    } = &plan.show("2026").unwrap().declaration.data[1].value
    else {
        panic!("elapsed type")
    };
    assert_eq!(base.to_string(), "u.duration");
}
