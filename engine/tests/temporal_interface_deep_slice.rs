#![cfg(feature = "compiler")]

//! Transitive unpinned imports inherit the selected instant.
use lemma_engine::Engine;
#[test]
fn transitive_interface_follows_unqualified_chain() {
    let mut engine = Engine::new();
    engine
        .load((
            "chain.lemma",
            r#"
spec leaf 2025-01-01
data rate: number

spec leaf 2025-07-01
data rate: text

spec middle 2025-01-01
uses L: leaf
rule m: L.rate

spec app 2025-01-01
uses M: middle
rule out: M.m
"#,
        ))
        .unwrap();
    let errors = engine.validate().expect_err("incompatible leaf");
    assert_eq!(errors.len(), 2);
    for root in ["middle", "app"] {
        for at in ["2025-01-01", "2025-07-01"] {
            let error = engine
                .plan(root)
                .and_then(|plan| plan.show(at).map(drop))
                .expect_err("incompatible leaf");
            assert!(
                error
                    .to_string()
                    .contains("a common data type for the result"),
                "{error}"
            );
        }
    }
}
