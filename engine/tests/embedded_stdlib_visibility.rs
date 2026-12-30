#![cfg(feature = "compiler")]

use lemma_engine::Engine;

#[test]
fn list_includes_embedded_lemma_book_with_units() {
    let engine = Engine::new();
    assert_eq!(engine.specs().count(), 0);
    assert_eq!(engine.specs_in("lemma").count(), 1);
    assert_eq!(engine.specs_in("workspace").count(), 0);
    assert!(
        engine
            .specs_in("lemma")
            .any(|s| s.book.as_deref() == Some("lemma") && s.declaration.name == "units"),
        "expected spec units in lemma book"
    );
}

#[test]
fn source_lemma_book_contains_units_source() {
    let engine = Engine::new();
    let plan = engine
        .plan(("lemma", "units"))
        .expect("embedded standard library");
    assert_eq!(
        plan.show("2026").unwrap().source.as_ref(),
        include_str!("../src/compiler/units.lemma")
    );
}

#[test]
fn source_unknown_qualifier_errors() {
    let engine = Engine::new();
    let err = engine
        .plan(("workspace", "units"))
        .err()
        .expect("unknown book");
    assert!(
        matches!(&err, lemma_engine::Error::MissingBook {at:None, book, name,..} if book=="workspace" && name=="units"),
        "{err}"
    );
}

#[test]
fn user_workspace_cannot_claim_book_lemma() {
    let mut engine = Engine::new();
    let err = engine
        .load("book lemma\nspec x\ndata a: 1")
        .expect_err("user book lemma must be rejected");
    let msg = err.to_string();
    assert_eq!(msg, "source-1.lemma:11..17: book lemma is reserved");
}

#[test]
fn the_embedded_book_exposes_no_second_name_for_units() {
    let engine = Engine::new();
    assert!(matches!(
        engine.plan(("lemma", "std")),
        Err(lemma_engine::Error::SpecNotFound {book: Some(book), name})
            if book == "lemma" && name == "std"
    ));
}
