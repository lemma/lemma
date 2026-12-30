#![cfg(feature = "compiler")]

//! Integration tests for temporal range and spec references.
//!
//! Normative source: [Composing specs](../../cli/documentation/learn/composing_specs.md).

use lemma_engine::Engine;
#[test]
fn unqualified_dep_must_cover_consumer_temporal_range_gap_errors() {
    let mut engine = Engine::new();
    engine
        .load((
            "t.lemma",
            r#"
spec consumer 2025-01-01
uses d: dep
rule out: d.v

spec dep 2025-08-01
rule v: 42
"#,
        ))
        .expect("load");
    let Err(lemma_engine::Error::DependencyGap {
        at,
        message,
        suggestion,
    }) = engine.plan("consumer")
    else {
        panic!("expected an uncovered dependency");
    };
    assert_eq!(at.file, "t.lemma");
    assert_eq!(
        message,
        "'consumer' starts at 2025-01-01, but no version of 'dep' is active until 2025-08-01."
    );
    assert_eq!(suggestion,"Give 'consumer' an effective_from on or after 2025-08-01, or add a 'dep' without effective_from.");
}

#[test]
fn undated_consumer_of_dated_dep_names_the_first_dep_version() {
    let mut engine = Engine::new();
    engine
        .load((
            "t.lemma",
            r#"
spec consumer
uses d: dep
rule out: d.v

spec dep 2025-08-01
rule v: 42
"#,
        ))
        .expect("load");
    let Err(lemma_engine::Error::DependencyGap {
        at,
        message,
        suggestion,
    }) = engine.plan("consumer")
    else {
        panic!("expected an uncovered dependency");
    };
    assert_eq!(at.file, "t.lemma");
    assert_eq!(message,"'consumer' depends on 'dep', but 'consumer' has no effective date and the first 'dep' starts at 2025-08-01.");
    assert_eq!(suggestion,"Give 'consumer' an effective_from on or after 2025-08-01, or add a 'dep' without effective_from.");
}

// --- Case C: qualified ref must not require full-range coverage of dep ---

#[test]
fn qualified_dep_allows_consumer_starting_before_dep_exists() {
    let mut engine = Engine::new();
    engine
        .load((
            "t.lemma",
            r#"
spec consumer 2025-01-01
uses d: dep 2025-08-01
rule out: d.v

spec dep 2025-08-01
rule v: 42
"#,
        ))
        .expect("qualified dep at T should not require dep to cover entire consumer range");

    assert_eq!(
        engine
            .evaluate(
                "consumer",
                "2025-03-01",
                "2025-03-01",
                lemma_engine::data! {}
            )
            .expect("evaluate")["out"]
            .format(),
        Some("42")
    );
}

// --- Case A: qualified ref — nested unqualified subtree at T, not slice.from ---

#[test]
fn qualified_dep_nested_unqualified_child_resolves_at_qualifier_instant() {
    let mut engine = Engine::new();
    engine
        .load((
            "t.lemma",
            r#"
spec consumer 2025-01-01
uses d: dep 2025-10-01
rule out: d.nested_val

spec dep 2025-01-01
uses nested: child
rule nested_val: nested.x

spec dep 2025-12-01
uses nested: child
rule nested_val: nested.x

spec child 2025-01-01
rule x: 1

spec child 2025-06-01
rule x: 2
"#,
        ))
        .unwrap();

    // Consumer slice start is 2025-01-01; nested `child` must use T=2025-10-01 → x=2.
    assert_eq!(
        engine
            .evaluate(
                "consumer",
                "2025-03-01",
                "2025-03-01",
                lemma_engine::data! {}
            )
            .expect("evaluate")["out"]
            .format(),
        Some("2")
    );
}

#[test]
fn qualified_dep_nested_resolution_independent_of_run_effective() {
    let mut engine = Engine::new();
    engine
        .load((
            "t.lemma",
            r#"
spec consumer 2025-01-01
uses d: dep 2025-10-01
rule out: d.nested_val

spec dep 2025-01-01
uses nested: child
rule nested_val: nested.x

spec dep 2025-12-01
uses nested: child
rule nested_val: nested.x

spec child 2025-01-01
rule x: 1

spec child 2025-06-01
rule x: 2
"#,
        ))
        .unwrap();

    assert_eq!(
        engine
            .evaluate(
                "consumer",
                "2025-11-01",
                "2025-11-01",
                lemma_engine::data! {}
            )
            .expect("evaluate")["out"]
            .format(),
        Some("2")
    );
}

// --- Case B: qualified-only dep edge must not split consumer on dep version boundaries ---

#[test]
fn qualified_only_dep_reference_does_not_split_consumer_temporal_slices() {
    let mut engine = Engine::new();
    engine
        .load((
            "t.lemma",
            r#"
spec consumer 2025-01-01
uses d: dep 2025-06-15
rule out: d.v

spec dep 2025-03-01
rule v: 10

spec dep 2025-09-01
rule v: 20
"#,
        ))
        .unwrap();

    assert_eq!(
        engine
            .evaluate(
                "consumer",
                "2025-02-01",
                "2025-02-01",
                lemma_engine::data! {}
            )
            .expect("evaluate")["out"]
            .format(),
        Some("10")
    );
}

// --- Case E: mixed unqualified + qualified deps — only unqualified drives slice boundaries ---

#[test]
fn mixed_unqualified_and_qualified_deps_slice_count_from_unqualified_only() {
    let mut engine = Engine::new();
    engine
        .load((
            "t.lemma",
            r#"
spec consumer 2025-01-01
uses a: dep_a
uses b: dep_b 2025-04-01
rule out_a: a.v
rule out_b: b.v

spec dep_a 2025-01-01
rule v: 1

spec dep_a 2025-06-01
rule v: 2

spec dep_b 2025-01-01
rule v: 10

spec dep_b 2025-08-01
rule v: 20
"#,
        ))
        .unwrap();

    // Slice 1: [2025-01-01, 2025-06-01) — dep_a Jan, dep_b pinned at T=2025-04-01 → Jan
    let r1 = engine
        .evaluate(
            "consumer",
            "2025-03-01",
            "2025-03-01",
            lemma_engine::data! {},
        )
        .expect("evaluate");
    assert_eq!(r1["out_a"].format(), Some("1"));
    assert_eq!(r1["out_b"].format(), Some("10"));

    // Slice 2: [2025-06-01, +inf) — dep_a June, dep_b still pinned at T=2025-04-01 → Jan
    let r2 = engine
        .evaluate(
            "consumer",
            "2025-09-01",
            "2025-09-01",
            lemma_engine::data! {},
        )
        .expect("evaluate");
    assert_eq!(r2["out_a"].format(), Some("2"));
    assert_eq!(r2["out_b"].format(), Some("10"));
}

// --- Qualified parents: same subtree instant as data-level qualified ref (section 2.1) ---

#[test]
fn qualified_dep_data_import_from_child_uses_qualifier_not_slice_start() {
    let mut engine = Engine::new();
    engine
        .load(("t.lemma", r#"
spec consumer 2025-01-01
uses d: dep 2025-10-01
rule out: d.doubled

spec dep 2025-01-01
uses c: child 2025-06-01
data money: c.money
data p: 5 usd
rule doubled: p * 2

spec child 2025-01-01
data money: measure
 -> unit eur: 1.00

spec child 2025-06-01
data money: measure
 -> unit eur: 1.00
 -> unit usd: 0.91"#))
        .expect("qualified parent `c.money` under `uses c: child …` must resolve child at qualifier instant so `usd` exists");

    assert_eq!(
        engine
            .evaluate(
                "consumer",
                "2025-03-01",
                "2025-03-01",
                lemma_engine::data! {}
            )
            .expect("evaluate")["out"]
            .format(),
        Some("10 usd")
    );
}
