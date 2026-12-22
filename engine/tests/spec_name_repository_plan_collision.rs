#![cfg(feature = "compiler")]

//! Spec names can be reused across repositories.
use lemma_engine::{data, Engine};
use rust_decimal::Decimal;

#[test]
fn distinct_repositories_same_spec_basename_must_not_alias_execution_plan() {
    let mut engine = Engine::new();
    engine
        .load((
            "alpha.lemma",
            r#"repo alpha
spec duped
rule answer: 1
"#,
        ))
        .expect("alpha repository loads");
    engine
        .load((
            "beta.lemma",
            r#"repo beta
spec duped
rule answer: 99
"#,
        ))
        .expect("beta repository loads");
    for (repository, expected) in [("alpha", Decimal::ONE), ("beta", Decimal::from(99))] {
        let answer = engine
            .evaluate((repository, "duped"), "2026-01-01", "2026-01-01", data! {})
            .expect("evaluate");
        let result = answer.get("answer").expect("spec defines rule answer");
        let step = result.explain().last().expect("explanation");
        assert_eq!(step.repository.as_deref(), Some(repository));
        assert!(
            step.value().expect("value") == expected,
            "{repository}::duped rule answer must be {expected}"
        );
    }
}
