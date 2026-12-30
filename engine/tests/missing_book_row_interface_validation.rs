#![cfg(feature = "compiler")]

use lemma_engine::Engine;
#[test]
fn missing_book_and_incompatible_sibling_are_both_reported() {
    let mut engine = Engine::new();
    engine
        .load((
            "unstable.lemma",
            r#"
spec unstable_dep
data y: 5

spec unstable_dep 2025-06-01
data y: "five"
"#,
        ))
        .unwrap();
    engine
        .load((
            "consumer.lemma",
            r#"
spec consumer 2024-01-01
uses ext: @org/absent helper
rule v: ext.value

spec consumer 2025-01-01
uses b: unstable_dep
rule sy: b.y
"#,
        ))
        .unwrap();
    let errors = engine.validate().unwrap_err();
    assert_eq!(
        errors.iter().map(ToString::to_string).collect::<Vec<_>>(),
        ["consumer.lemma:26..54: Book '@org/absent' is not loaded. Load it to use spec 'helper'.","consumer.lemma:129..132: consumer effective 2025-01-01T00:00:00Z reads b.y from unstable_dep and unstable_dep effective 2025-06-01T00:00:00Z. The selected versions need a common data type for the result"]
    );
    assert_eq!(
        serde_json::to_value(&errors[0]).unwrap(),
        serde_json::json!([{
            "code":"missing_book","label":null,"related":[],"help":null,"suggestions":[],
            "message":"Book '@org/absent' is not loaded. Load it to use spec 'helper'.",
            "details":{"book":"@org/absent","spec":"helper"},
            "source":{"file":"consumer.lemma","start":26,"end":54}
        }])
    );
    for at in ["2025-01-01", "2025-06-01"] {
        assert!(engine
            .plan("consumer")
            .and_then(|plan| plan.show(at).map(drop))
            .is_err());
    }
}
