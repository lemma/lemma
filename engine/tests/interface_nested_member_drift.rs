#![cfg(feature = "compiler")]

//! A fixed selection resolves one nested type. A runtime selection must have one common type.

use lemma_engine::{data, Engine};

const SOURCE: &str = r#"
spec sub 2025-01-01
rule r: 1

spec sub 2025-07-01
rule r: "one"

spec mid 2025-01-01
uses s: sub

spec app 2025-01-01
uses m: mid
rule out: m.s.r
"#;

#[test]
fn fixed_date_selects_the_nested_member_type() {
    let mut engine = Engine::new();
    engine.load(("nested_drift.lemma", SOURCE)).unwrap();
    assert_eq!(
        engine.evaluate("app", "2025-01-01", data! {}).unwrap()["out"],
        1
    );
    assert!(
        matches!(engine.evaluate("app","2025-07-01",data!{}).unwrap()["out"].value(),Some(lemma_engine::Value::Text(text)) if text=="one")
    );
}

#[test]
fn nested_member_type_drift_across_dynamic_versions_is_rejected() {
    let mut engine = Engine::new();
    let code = SOURCE.replace(
        "uses m: mid",
        "data chosen: date\nuses m: mid -> effective chosen",
    );
    let err = engine
        .load(("nested_drift.lemma", code.as_str()))
        .and_then(|()| engine.plan("app", "2025-01-01").map(drop))
        .expect_err("nested r has incompatible types");
    assert_eq!(
        err.to_string(),
        "nested_drift.lemma:180..185: selected versions need one common result type"
    );
}
