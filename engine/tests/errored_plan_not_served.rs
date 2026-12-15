#![cfg(feature = "compiler")]

use lemma_engine::Engine;

#[test]
fn missing_dependency_fails_validation_and_blocks_planning() {
    let mut engine = Engine::new();
    let code = r#"
spec consumer
uses @missing/dep some_spec
data x: number
rule y: x + some_spec.value
    "#;
    engine.load(code).expect("well-formed source");
    let errors = engine.validate().expect_err("missing dependency");
    let [lemma_engine::Error::MissingRepository {
        at: Some(at),
        message,
        repository,
        name,
    }] = errors.as_slice()
    else {
        panic!("expected one missing dependency, got {errors:?}");
    };
    assert_eq!(repository, "@missing/dep");
    assert_eq!(name, "some_spec");
    assert_eq!(&code[at.start..at.end], "uses @missing/dep some_spec");
    assert_eq!(message, "unknown spec some_spec required by consumer");
    let err = engine.plan("consumer", "2026").err().expect("invalid plan");
    let lemma_engine::Error::MissingRepository {
        at: Some(site),
        repository: repo,
        name: spec,
        message: detail,
    } = err
    else {
        panic!("expected source error")
    };
    assert_eq!(&repo, repository);
    assert_eq!(&spec, name);
    assert_eq!(&detail, message);
    assert_eq!(&site, at);
}
