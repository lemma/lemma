//! A rule that holds a value in a dynamic unit whose scale is a uses-qualified
//! member (`-> unit usd: i.x`) forces that member when it settles the unit.
//! When the member is bound to a rule of this plan (`-> with x: z_rate`), the
//! rule must be ordered after that bound rule, and a cycle through the binding
//! must be a planning error.

include!("support/unavailable.rs");
#[path = "support/document.rs"]
pub mod document;

unavailable! { fixtures;
use indexmap::IndexMap;
use lemma::{DateTimeValue, Engine, SourceType};

fn load(code: &str) -> Result<Engine, String> {
    let mut engine = Engine::new();
    match engine.load([(SourceType::Volatile, code.to_string())]) {
        Ok(_) => Ok(engine),
        Err(e) => Err(e
            .errors
            .iter()
            .map(|e| e.to_string())
            .collect::<Vec<_>>()
            .join("; ")),
    }
}
}
unavailable! { "Formatted rule result strings";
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
    let engine = load(code).expect("spec must load");
    let now = DateTimeValue::now();
    let response = engine
        .evaluate(
            Some("scale_repo"),
            "outer",
            Some(&now),
            IndexMap::new(),
            None,
            false,
        )
        .expect("evaluation must succeed");
    let total = response.results.get("a_total").expect("a_total result");
    let value = total
        .result
        .as_ref()
        .unwrap_or_else(|| panic!("a_total must have a value, got veto: {:?}", total));
    let eur = value
        .measure
        .as_ref()
        .expect("measure map")
        .get("eur")
        .expect("eur column");
    assert_eq!(eur.to_string(), "200");
}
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
    let msg = match document::plan_all(&mut lemma_engine::Engine::new(), code) {
        Ok(_) => panic!("cycle a_total -> i.x -> z_rate -> a_total must fail to load"),
        Err(msg) => msg.to_string(),
    };
    assert!(
        msg.contains("Circular dependency"),
        "cycle through a uses-qualified scale target must be a planning error, got: {msg}"
    );
}

unavailable! { "Formatted rule result strings";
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
    let engine = load(code).expect("spec must load");
    let now = DateTimeValue::now();
    let response = engine
        .evaluate(
            Some("scale_repo"),
            "outer",
            Some(&now),
            IndexMap::new(),
            None,
            false,
        )
        .expect("evaluation must succeed");
    let total = response.results.get("z_total").expect("z_total result");
    let value = total
        .result
        .as_ref()
        .unwrap_or_else(|| panic!("z_total must have a value, got veto: {:?}", total));
    let eur = value
        .measure
        .as_ref()
        .expect("measure map")
        .get("eur")
        .expect("eur column");
    assert_eq!(eur.to_string(), "200");
}
}
