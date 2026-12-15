#![cfg(feature = "compiler")]

use lemma_engine::Engine;

#[test]
fn test_reference_not_found_fails() {
    let mut engine = Engine::new();

    let lemma_code = r#"
spec test_validation

data base: 100

rule usage: nonexistent + 1
"#;

    let result = engine
        .load(lemma_code)
        .and_then(|()| engine.plan("test_validation", "2026").map(drop));
    assert!(
        result.is_err(),
        "Reference to non-existent name should fail"
    );
    let errs = result.unwrap_err();
    let lemma_engine::Error::Source { at, message } = errs else {
        panic!("expected a missing reference")
    };
    assert_eq!(&lemma_code[at.start..at.end], "nonexistent");
    assert_eq!(
        message,
        "test_validation lacks nonexistent required by test_validation"
    );
}

#[test]
fn test_ambiguous_data_and_rule_fails() {
    let mut engine = Engine::new();

    let lemma_code = r#"
spec test_validation

data ambiguous: 10
rule ambiguous: 20

rule usage: ambiguous + 1
"#;

    let result = engine
        .load(lemma_code)
        .and_then(|()| engine.plan("test_validation", "2026").map(drop));
    assert!(
        result.is_err(),
        "Reference that is both data and rule should fail"
    );
    let errs = result.unwrap_err();
    assert_eq!(
        errs.to_string(),
        "source-1.lemma:42..60: duplicate member ambiguous"
    );
}
