#![cfg(feature = "compiler")]

use lemma_engine::Engine;

#[test]
fn list_includes_embedded_lemma_book_with_global_std() {
    let engine = Engine::new();
    assert_eq!(engine.specs().count(), 0);
    assert_eq!(engine.specs_in("lemma").count(), 1);
    assert_eq!(engine.specs_in("workspace").count(), 0);
    assert!(
        engine
            .specs_in("lemma")
            .any(|s| s.book.as_deref() == Some("lemma")
                && s.declaration.name == "std"
                && s.declaration.global),
        "expected global spec std in lemma book"
    );
}

#[test]
fn source_lemma_book_contains_std_duration() {
    let engine = Engine::new();
    let plan = engine
        .plan(("lemma", "std"))
        .expect("embedded standard library");
    assert_eq!(
        plan.show("2026").unwrap().source.as_ref(),
        include_str!("../src/compiler/std.lemma")
    );
}

#[test]
fn source_unknown_qualifier_errors() {
    let engine = Engine::new();
    let err = engine
        .plan(("workspace", "std"))
        .err()
        .expect("unknown book");
    assert!(
        matches!(&err, lemma_engine::Error::MissingBook {at:None, book, name,..} if book=="workspace" && name=="std"),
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
