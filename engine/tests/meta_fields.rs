#![cfg(feature = "compiler")]

use lemma_engine::Engine;

#[test]
fn test_meta_fields_parsing_and_planning() {
    let mut engine = Engine::new();
    let code = r#"
spec meta_test 2025-01-01

meta title: "Test Spec"
meta version: "v1.2.3"
meta author: "Alice"

data x: 1
"#;
    let loaded = engine.load(("meta_test.lemma", code));
    loaded.unwrap();
    let plan = engine.plan("meta_test").unwrap();
    let meta = &plan.show("2025-06-01").unwrap().declaration.meta_fields;
    let expected = [
        ("title", "Test Spec"),
        ("version", "v1.2.3"),
        ("author", "Alice"),
    ];
    assert_eq!(meta.len(), expected.len());
    for (field, (name, value)) in meta.iter().zip(expected) {
        assert_eq!(field.key, name);
        assert_eq!(field.value.to_string(), value);
    }
}

#[test]
fn test_meta_title_accepts_number_literal() {
    let mut engine = Engine::new();
    let code = r#"
spec meta_numeric_title

meta title: 123

data x: 1
"#;
    let loaded = engine.load(("meta_numeric_title.lemma", code));
    loaded.unwrap();
    let plan = engine.plan("meta_numeric_title").unwrap();
    let meta = &plan.show("2025-06-01").unwrap().declaration.meta_fields;
    let expected = [("title", "123")];
    assert_eq!(meta.len(), expected.len());
    for (field, (name, value)) in meta.iter().zip(expected) {
        assert_eq!(field.key, name);
        assert_eq!(field.value.to_string(), value);
    }
}

#[test]
fn test_meta_unquoted_identifier_rejected() {
    let mut engine = Engine::new();
    let code = r#"
spec meta_unquoted

meta version: v1.2.3
"#;
    let loaded = engine.load(("meta_unquoted.lemma", code));
    let err = loaded.expect_err("invalid metadata");
    let lemma_engine::Error::Parse(parse) = err else {
        panic!("{err:?}")
    };
    assert_eq!(parse.message(), "Expected a meta literal, found 'v1'");
    assert_eq!(
        parse.location().unwrap().source_type.to_string(),
        "meta_unquoted.lemma"
    );
}

#[test]
fn test_duplicate_meta_key() {
    let mut engine = Engine::new();
    let code = r#"
spec meta_dup

meta title: "First"
meta title: "Second"
"#;
    let loaded = engine.load(("meta_dup.lemma", code));
    let err = loaded.expect_err("invalid metadata");
    let lemma_engine::Error::Parse(parse) = err else {
        panic!("{err:?}")
    };
    assert_eq!(parse.message(), "Duplicate meta key 'title'");
    assert_eq!(
        parse.location().unwrap().source_type.to_string(),
        "meta_dup.lemma"
    );
}
