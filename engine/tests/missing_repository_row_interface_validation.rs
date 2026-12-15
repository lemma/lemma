#![cfg(feature = "compiler")]

use lemma_engine::{data, Engine};
#[test]
fn missing_repository_is_reported_and_sibling_rows_select_their_own_interfaces() {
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
        ["consumer.lemma:26..54: unknown spec helper required by consumer"]
    );
    assert_eq!(
        serde_json::to_value(&errors[0]).unwrap(),
        serde_json::json!({
            "kind":"missing_repository",
            "message":"consumer.lemma:26..54: unknown spec helper required by consumer",
            "repository":"@org/absent",
            "spec":"helper",
            "source":{"file":"consumer.lemma","start":26,"end":54}
        })
    );
    for (at, sy) in [("2025-01-01", "5"), ("2025-06-01", "five")] {
        let answer = engine.evaluate("consumer", at, data! {}).unwrap();
        assert_eq!(answer["sy"].format(), Some(sy));
    }
}
