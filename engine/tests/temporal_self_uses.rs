#![cfg(feature = "compiler")]

//! Cross-temporal same-name `uses`: a later `spec finance …` body may depend on an
//! earlier body via `uses finance 2026` or `uses fin: finance 2026`.

#[path = "support/temporal.rs"]
mod temporal;
use lemma_engine::{Engine, Error};
use temporal::{assert_rule_value, date, eval};

fn assert_rejected(engine: &mut Engine, code: &str) -> String {
    engine
        .load(code)
        .and_then(|()| engine.plan("finance", "2026-05-20"))
        .err()
        .expect("expected rejection")
        .to_string()
}

fn load_finance_origin_and_consumer(engine: &mut Engine, consumer_body: &str) -> Result<(), Error> {
    engine.load((
        "finance_origin.lemma",
        r#"
spec finance
data rate: number -> suggest 0
"#,
    ))?;
    engine.load(("finance_consumer.lemma", consumer_body))
}

fn load_finance_specs(engine: &mut Engine, consumer_body: &str) {
    engine
        .load((
            "finance_base.lemma",
            r#"
spec finance 2026-01-01
data rate: 1

spec finance 2024-01-01
data rate: 2
"#,
        ))
        .expect("base finance temporal rows");

    engine
        .load(("finance_consumer.lemma", consumer_body))
        .expect("consumer spec");
}

#[test]
fn temporal_self_uses_without_alias() {
    let mut engine = Engine::new();
    load_finance_specs(
        &mut engine,
        r#"
spec finance 2027-01-01
uses f26: finance 2026-01-01
rule ok: f26.rate
"#,
    );

    assert_rule_value(&eval(&engine, "finance", &date(2027, 1, 15)), "ok", "1");
}

#[test]
fn temporal_self_uses_with_explicit_alias() {
    let mut engine = Engine::new();
    load_finance_specs(
        &mut engine,
        r#"
spec finance 2026-05-20
uses fin: finance 2024-01-01
rule ok: fin.rate
"#,
    );

    assert_rule_value(&eval(&engine, "finance", &date(2026, 5, 20)), "ok", "2");
}

#[test]
fn true_self_uses_on_origin_spec_is_rejected() {
    let mut engine = Engine::new();
    let joined = assert_rejected(
        &mut engine,
        r#"
spec finance
data rate: 1

uses finance
rule ok: finance.rate
"#,
    );
    assert_eq!(
        joined,
        "finance cannot reference itself at source-1.lemma:1..13 at source-1.lemma:28..40"
    );
}

#[test]
fn true_self_uses_implicit_alias_on_origin_is_rejected() {
    let mut engine = Engine::new();
    let joined = assert_rejected(&mut engine, "spec finance\nuses finance\nrule ok: 1");
    assert_eq!(
        joined,
        "finance cannot reference itself at source-1.lemma:0..12 at source-1.lemma:13..25"
    );
}

#[test]
fn true_self_rejects_cannot_reference_itself() {
    let mut engine = Engine::new();
    let joined = assert_rejected(
        &mut engine,
        r#"
spec finance
data rate: 1

uses finance
rule ok: finance.rate
"#,
    );
    assert_eq!(
        joined,
        "finance cannot reference itself at source-1.lemma:1..13 at source-1.lemma:28..40"
    );
}

#[test]
fn forward_pin_no_matching_slice_explicit_alias() {
    let mut engine = Engine::new();
    let joined = load_finance_origin_and_consumer(
        &mut engine,
        r#"
spec finance 2026-05-20
uses fin: finance 2027
"#,
    )
    .and_then(|()| engine.plan("finance", "2026-05-20"))
    .err()
    .expect("expected rejection")
    .to_string();
    assert_eq!(joined,"finance effective 2026-05-20T00:00:00Z cannot reference itself at finance_consumer.lemma:1..24 at finance_consumer.lemma:25..47");
}

#[test]
fn forward_pin_no_matching_slice_implicit_alias() {
    let mut engine = Engine::new();
    let joined = load_finance_origin_and_consumer(
        &mut engine,
        r#"
spec finance 2026-05-20
uses finance 2027
"#,
    )
    .and_then(|()| engine.plan("finance", "2026-05-20"))
    .err()
    .expect("expected rejection")
    .to_string();
    assert_eq!(joined,"finance effective 2026-05-20T00:00:00Z cannot reference itself at finance_consumer.lemma:1..24 at finance_consumer.lemma:25..42");
}

#[test]
fn forward_pin_with_rules_not_cycle_only() {
    let mut engine = Engine::new();
    let joined = assert_rejected(
        &mut engine,
        r#"
spec finance
data rate: number -> suggest 0

spec finance 2026-05-20
uses fin: finance 2027
rule x: 1

spec finance 2024-01-01
uses prev: finance 2026-05-20
rule y: prev.x
"#,
    );
    assert_eq!(joined,"finance effective 2026-05-20T00:00:00Z cannot reference itself at source-1.lemma:46..69 at source-1.lemma:70..92");
}

#[test]
fn forward_pin_missing_year_body() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec finance 2026-01-01
data rate: 1

spec finance 2024-01-01
data rate: 2
"#,
        )
        .expect("base rows");
    let joined = assert_rejected(
        &mut engine,
        r#"
spec finance 2026-05-20
uses fin: finance 2028
"#,
    );
    assert_eq!(joined,"finance effective 2026-05-20T00:00:00Z cannot reference itself at source-2.lemma:1..24 at source-2.lemma:25..47");
}

#[test]
fn temporal_self_uses_three_slice_chain() {
    let mut engine = Engine::new();
    engine
        .load(
            r#"
spec finance 2024-01-01
data rate: 2

spec finance 2026-01-01
data rate: 1

spec finance 2027-01-01
uses f26: finance 2026-01-01
rule from_2026: f26.rate
"#,
        )
        .expect("2027 slice");

    engine
        .load(
            r#"
spec finance 2026-05-20
uses fin: finance 2024-01-01
rule from_2024: fin.rate
"#,
        )
        .expect("2026 consumer");

    assert_rule_value(
        &eval(&engine, "finance", &date(2027, 1, 15)),
        "from_2026",
        "1",
    );
    assert_rule_value(
        &eval(&engine, "finance", &date(2026, 5, 20)),
        "from_2024",
        "2",
    );
}

#[test]
fn same_instant_pin_is_rejected() {
    let mut engine = Engine::new();
    let joined = assert_rejected(
        &mut engine,
        r#"
spec finance 2026-01-01
data rate: 1

uses finance 2026-01-01
rule ok: finance.rate
"#,
    );
    assert_eq!(joined,"finance effective 2026-01-01T00:00:00Z cannot reference itself at source-1.lemma:1..24 at source-1.lemma:39..62");
}

#[test]
fn temporal_self_uses_cycle_is_rejected() {
    let mut engine = Engine::new();
    let joined = assert_rejected(
        &mut engine,
        r#"
spec finance 2026-01-01
uses f27: finance 2027-01-01
rule a: 1

spec finance 2027-01-01
uses f26: finance 2026-01-01
rule b: 1
"#,
    );
    assert_eq!(joined,"Spec dependency cycle: finance effective 2026-01-01T00:00:00Z depends on finance effective 2027-01-01T00:00:00Z at source-1.lemma:65..88 at source-1.lemma:25..53");
}
