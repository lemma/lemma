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
    let [lemma_engine::Error::MissingBook {
        at: Some(at),
        message,
        book,
        name,
    }] = errors.as_slice()
    else {
        panic!("expected one missing dependency, got {errors:?}");
    };
    assert_eq!(book, "@missing/dep");
    assert_eq!(name, "some_spec");
    assert_eq!(&code[at.start..at.end], "uses @missing/dep some_spec");
    assert_eq!(
        message,
        "Book '@missing/dep' is not loaded. Load it to use spec 'some_spec'."
    );
    let err = engine.plan("consumer").err().expect("invalid plan");
    let lemma_engine::Error::MissingBook {
        at: Some(site),
        book: planned_book,
        name: spec,
        message: detail,
    } = err
    else {
        panic!("expected source error")
    };
    assert_eq!(&planned_book, book);
    assert_eq!(&spec, name);
    assert_eq!(&detail, message);
    assert_eq!(&site, at);
}
