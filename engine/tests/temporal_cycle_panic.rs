#![cfg(feature = "compiler")]

//! Adversarial: dependency cycles must surface as errors, never panic during
//! `validate_dependency_interfaces`.

use lemma_engine::{Engine, Error};

#[test]
fn cross_spec_data_reference_cycle_surfaces_error_not_panic() {
    let mut engine = Engine::new();
    let err = engine
        .load((
            "cycle.lemma",
            r#"
spec a
uses b
data x: b.x

spec b
uses a
data x: a.x
"#,
        ))
        .and_then(|()| engine.plan("a", "2025-01-01").map(drop))
        .expect_err("cross-spec data cycle must fail load");

    let joined = err.to_string();
    assert_eq!(
        joined,
        "Spec dependency cycle: b depends on a at cycle.lemma:1..7 at cycle.lemma:35..41"
    );
}

#[test]
fn third_spec_depending_on_cyclic_pair_gets_error_not_panic() {
    let mut engine = Engine::new();
    let err = engine
        .load((
            "cycle2.lemma",
            r#"
spec a
uses b
data x: b.x

spec b
uses a
data x: a.x

spec c 2025-01-01
uses b
data y: b.x
rule r: y
"#,
        ))
        .and_then(|()| engine.plan("c", "2025-01-01").map(drop))
        .expect_err("must fail");

    let joined = err.to_string();
    assert_eq!(
        joined,
        "Spec dependency cycle: a depends on b at cycle2.lemma:28..34 at cycle2.lemma:8..14"
    );
}

#[test]
fn rule_only_cycle_still_errors_without_panic() {
    let mut engine = Engine::new();
    let err = engine
        .load((
            "rule_cycle.lemma",
            r#"
spec t
rule x: y
rule y: x
"#,
        ))
        .and_then(|()| engine.plan("t", "2025-01-01").map(drop))
        .expect_err("rule cycle");

    assert!(matches!(err, Error::Cycle(_)));
}
