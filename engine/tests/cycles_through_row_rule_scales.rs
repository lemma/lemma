#![cfg(feature = "compiler")]

//! A rule whose result unit is a dynamic unit scaled by data has a scale
//! dependency on that data. When the data is bound to a rule that reads the
//! scaled rule back, planning must report the cycle; when the binding is not
//! cyclic, evaluation must order the scale target before the rule body.

#[path = "support/document.rs"]
pub mod document;

fn assert_rate_cycle(code: &str, nested: &str) {
    let cycle = document::planning_cycle(code);
    assert_eq!(cycle.rules, ["r", nested]);
    assert!(cycle
        .sites
        .iter()
        .any(|at| code[at.start..at.end].starts_with("rule r:")));
}

const INNER: &str = r#"
spec inner
data rate: number
data money: measure
    -> unit eur: 1
    -> unit usd: rate
rule t: 5 usd
"#;

#[test]
fn cycle_through_scale_dependency_on_uses_is_planning_error() {
    let code = format!(
        "{INNER}
spec outer
uses i: inner
  -> with rate: r
rule r: 2
  unless i.t > 100 eur then 3
"
    );
    assert_rate_cycle(&code, "i.t");
}

#[test]
fn cycle_through_scale_dependency_in_list_row_is_planning_error() {
    let code = format!(
        "{INNER}
spec line
uses i: inner
  -> with rate: r
rule r: 2
  unless i.t > 100 eur then 3

spec order
uses line
data lines: line list
rule first_r: (lines -> first).r
"
    );
    assert_rate_cycle(&code, "i.t");
}

#[test]
fn cycle_through_scale_dependency_on_row_rule_is_planning_error() {
    let code = format!(
        "{INNER}
spec order
uses inner
data items: inner list
  -> with rate: r
rule r: 2
  unless (items -> first).t > 100 eur then 3
"
    );
    assert_rate_cycle(&code, "items.t");
}

#[test]
fn acyclic_scale_dependency_in_list_row_evaluates() {
    let code = format!(
        "{INNER}
spec line
data base: number
uses i: inner
  -> with rate: r
rule r: base * 2
rule t_eur: i.t as eur

spec order
uses line
data lines: line list
  -> with base: 3
rule first_t: (lines -> first).t_eur
"
    );
    let answer = document::evaluate(&code, "order");
    assert_eq!(answer["first_t"].format(), Some("30 eur"));
}

#[test]
fn acyclic_scale_dependency_on_row_rule_evaluates() {
    let code = format!(
        "{INNER}
spec order
uses inner
data base: 3
data items: inner list
  -> with rate: r
rule r: base * 2
rule first_t: (items -> first).t as eur
rule total: items -> sum items.t
"
    );
    let answer = document::evaluate(&code, "order");
    assert_eq!(answer["first_t"].format(), Some("30 eur"));
}
