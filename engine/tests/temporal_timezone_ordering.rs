#![cfg(feature = "compiler")]

//! Select offset-qualified versions at the requested UTC instant.
use lemma_engine::{data, Engine};

#[test]
fn two_offsets_same_civil_time_distinct_versions() {
    let mut engine = Engine::new();
    engine
        .load((
            "tz.lemma",
            r#"
spec rate 2026-01-01T12:00:00+00:00
data v: 1
rule out: v

spec rate 2026-01-01T12:00:00+05:00
data v: 2
rule out: v
"#,
        ))
        .expect("parse specs with offset on effective_from");

    let r = engine
        .evaluate(
            "rate",
            "2026-01-01T12:00:00Z",
            "2026-01-01T12:00:00Z",
            data! {},
        )
        .expect("evaluate");
    assert_eq!(r["out"], 1);
}

#[test]
fn later_lexicographic_effective_from_wins_at_shared_instant_query() {
    let mut engine = Engine::new();
    engine
        .load((
            "tz2.lemma",
            r#"
spec rate 2026-01-01T12:00:00+00:00
rule out: 10

spec rate 2026-01-01T12:00:00+05:00
rule out: 20
"#,
        ))
        .unwrap();

    let r = engine
        .evaluate(
            "rate",
            "2026-01-01T12:00:00Z",
            "2026-01-01T12:00:00Z",
            data! {},
        )
        .unwrap();
    assert_eq!(r["out"], 10);
}
