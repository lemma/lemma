#![cfg(feature = "compiler")]

//! All reachable nested projections must have one common type.

use lemma_engine::Engine;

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
fn inherited_selection_rejects_nested_member_drift() {
    let mut engine = Engine::new();
    engine.load(("nested_drift.lemma", SOURCE)).unwrap();
    for at in ["2025-01-01", "2025-07-01"] {
        let error = engine
            .plan("app")
            .and_then(|plan| plan.show(at).map(drop))
            .expect_err("incompatible nested member");
        assert!(
            error
                .to_string()
                .contains("a common data type for the result"),
            "{error}"
        );
    }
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
        .and_then(|()| engine.plan("app").map(drop))
        .expect_err("nested r has incompatible types");
    assert_eq!(
        err.to_string(),
        "nested_drift.lemma:180..185: selected versions need a common data type for the result"
    );
}
