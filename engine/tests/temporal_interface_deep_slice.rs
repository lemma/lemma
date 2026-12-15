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
    engine.validate().unwrap();
    for (at, expected) in [
        ("2025-01-01", lemma_engine::parsing::PrimitiveKind::Number),
        ("2025-07-01", lemma_engine::parsing::PrimitiveKind::Text),
    ] {
        let plan = engine.plan("app", at).unwrap();
        assert_eq!(plan.primitive("out"), Some(expected));
    }
}
