#![cfg(feature = "compiler")]

//! Spec names can be reused across books.
use lemma_engine::{data, Engine};
use rust_decimal::Decimal;

#[test]
fn distinct_books_same_spec_basename_must_not_alias_execution_plan() {
    let mut engine = Engine::new();
    engine
        .load((
            "alpha.lemma",
            r#"book alpha
spec duped
rule answer: 1
"#,
        ))
        .expect("alpha book loads");
    engine
        .load((
            "beta.lemma",
            r#"book beta
spec duped
rule answer: 99
"#,
        ))
        .expect("beta book loads");
    for (book, expected) in [("alpha", Decimal::ONE), ("beta", Decimal::from(99))] {
        let answer = engine
            .evaluate((book, "duped"), "2026-01-01", "2026-01-01", data! {})
            .expect("evaluate");
        let result = answer.get("answer").expect("spec defines rule answer");
        let step = result.explain().last().expect("explanation");
        assert_eq!(step.book.as_deref(), Some(book));
        assert!(
            step.value().expect("value") == expected,
            "{book}::duped rule answer must be {expected}"
        );
    }
}
