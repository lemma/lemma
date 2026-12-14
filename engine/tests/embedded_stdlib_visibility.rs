use lemma_engine::Engine;

#[test]
fn list_includes_embedded_lemma_repository_with_global_std() {
    let engine = Engine::new();
    assert!(
        engine
            .specs()
            .any(|s| s.repository.as_deref() == Some("lemma")
                && s.declaration.name == "std"
                && s.declaration.global),
        "expected global spec std in lemma repo"
    );
}

#[test]
fn source_lemma_repo_contains_std_duration() {
    let engine = Engine::new();
    let plan = engine
        .plan(("lemma", "std"), "2026")
        .expect("embedded standard library");
    let text = &plan.show().source;
    assert!(text.contains("repo lemma"));
    assert!(text.contains("global spec std"));
    assert!(text.contains("data duration: measure") && text.contains("trait duration"));
    assert!(text.contains("data now: date"));
}

#[test]
fn source_unknown_qualifier_errors() {
    let engine = Engine::new();
    let err = engine
        .plan(("workspace", "std"), "2026")
        .err()
        .expect("unknown repository");
    assert!(matches!(err, lemma_engine::Error::Source { .. }), "{err}");
}

#[test]
fn user_workspace_cannot_claim_repo_lemma() {
    let mut engine = Engine::new();
    let err = engine
        .load("repo lemma\nspec x\ndata a: 1")
        .expect_err("user repo lemma must be rejected");
    let msg = err.to_string();
    assert!(msg.contains("lemma") && msg.contains("reserved"), "{msg}");
}
