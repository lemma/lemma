//! A rule whose result unit is a dynamic unit scaled by data has a scale
//! dependency on that data. When the data is bound to a rule that reads the
//! scaled rule back, planning must report the cycle; when the binding is not
//! cyclic, evaluation must order the scale target before the rule body.

include!("support/unavailable.rs");
#[path = "support/document.rs"]
pub mod document;

unavailable! { fixtures;
use indexmap::IndexMap;
use lemma::{DateTimeValue, Engine, EvaluateDataValue, SourceType};
}

const INNER: &str = r#"
spec inner
data rate: number
data money: measure
    -> unit eur: 1
    -> unit usd: rate
rule t: 5 usd
"#;

unavailable! { fixtures;
fn load_err(code: &str) -> String {
    let mut engine = Engine::new();
    engine
        .load([(SourceType::Volatile, code.to_string())])
        .expect_err("cyclic spec must fail to load")
        .errors
        .iter()
        .map(|e| e.to_string())
        .collect::<Vec<_>>()
        .join("; ")
}

fn eval_value(code: &str, spec: &str, rule: &str) -> String {
    let mut engine = Engine::new();
    engine
        .load([(SourceType::Volatile, code.to_string())])
        .expect("spec must load");
    let now = DateTimeValue::now();
    let response = engine
        .evaluate(
            None,
            spec,
            Some(&now),
            IndexMap::<String, EvaluateDataValue>::new(),
            None,
            false,
        )
        .expect("evaluation must succeed");
    let result = response
        .results
        .get(rule)
        .unwrap_or_else(|| panic!("rule '{rule}' missing"));
    result
        .result
        .as_ref()
        .unwrap_or_else(|| panic!("rule '{rule}' vetoed: {:?}", result.veto_reason))
        .to_string()
}
}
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
    let err = document::load_err(&code);
    eprintln!("planning error: {err}");
    assert!(err.contains("Circular dependency"), "got: {err}");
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
    let err = document::load_err(&code);
    eprintln!("planning error: {err}");
    assert!(err.contains("Circular dependency"), "got: {err}");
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
    let err = document::load_err(&code);
    eprintln!("planning error: {err}");
    assert!(err.contains("Circular dependency"), "got: {err}");
}

unavailable! { "Formatted rule result strings";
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
    let value = eval_value(&code, "order", "first_t");
    assert!(value.starts_with("30 eur"), "got: {value}");
}
}

unavailable! { "Formatted rule result strings";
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
    let value = eval_value(&code, "order", "first_t");
    assert!(value.starts_with("30 eur"), "got: {value}");
}
}
