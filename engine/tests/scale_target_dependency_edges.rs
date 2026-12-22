#![cfg(feature = "compiler")]

//! A rule that holds a value in a dynamic unit whose scale is a uses-qualified
//! member (`-> unit usd: i.x`) forces that member when it settles the unit.
//! When the member is bound to a rule of this plan (`-> with x: z_rate`), the
//! rule must be ordered after that bound rule, and a cycle through the binding
//! must be a planning error.

#[path = "support/document.rs"]
pub mod document;

#[test]
fn scale_target_bound_to_later_rule_evaluates() {
    let code = r#"
repo scale_repo

spec inner
data x: number

spec outer
uses i: inner
    -> with x: z_rate
data money: measure
    -> unit eur: 1
    -> unit usd: i.x
rule a_total: 100 usd as eur
rule z_rate: 2
"#;
    let engine = document::load_ok(code);
    let response = engine
        .evaluate(
            ("scale_repo", "outer"),
            "2026",
            "2026",
            lemma_engine::data! {},
        )
        .expect("evaluation must succeed");
    document::assert_amount(&response["a_total"], "eur", 200, 1);
    assert_eq!(response["a_total"].format(), Some("200 eur"));
}

#[test]
fn scale_target_bound_to_dependent_rule_is_cycle() {
    let code = r#"
repo scale_repo

spec inner
data x: number

spec outer
uses i: inner
    -> with x: z_rate
data money: measure
    -> unit eur: 1
    -> unit usd: i.x
rule a_total: 100 usd as eur
rule z_rate: a_total as eur as number
"#;
    let cycle = document::planning_cycle(code);
    assert_eq!(cycle.rules, ["a_total", "z_rate"]);
}

#[test]
fn scale_target_bound_to_earlier_rule_evaluates() {
    let code = r#"
repo scale_repo

spec inner
data x: number

spec outer
uses i: inner
    -> with x: a_rate
data money: measure
    -> unit eur: 1
    -> unit usd: i.x
rule z_total: 100 usd as eur
rule a_rate: 2
"#;
    let engine = document::load_ok(code);
    let response = engine
        .evaluate(
            ("scale_repo", "outer"),
            "2026",
            "2026",
            lemma_engine::data! {},
        )
        .expect("evaluation must succeed");
    document::assert_amount(&response["z_total"], "eur", 200, 1);
    assert_eq!(response["z_total"].format(), Some("200 eur"));
}
