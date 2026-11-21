//! Elaboration from Lemma source, end to end (phase 4 of `plan-unified-graph-poc.md`).

use crate::elaborate::{elaborate, Elaborated};
use crate::eval::{evaluate, Request, RequestValue};
use crate::limits::ResourceLimits;
use crate::parsing::parse;
use crate::parsing::source::SourceType;
use crate::rational::rational_new;
use crate::term::parse_date;
use crate::value::{Outcome, Value, VetoReason};

fn load(source: &str) -> Elaborated {
    let parsed = parse(source, SourceType::Volatile, &ResourceLimits::default())
        .expect("the test source parses");
    match elaborate(&parsed) {
        Ok(elaborated) => elaborated,
        Err(errors) => panic!(
            "the test source elaborates: {}",
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("; ")
        ),
    }
}

fn run(
    elaborated: &Elaborated,
    spec: &str,
    data: Vec<(&str, RequestValue)>,
) -> Vec<(String, Outcome)> {
    let request = Request {
        now: parse_date("2025-01-01"),
        data: data
            .into_iter()
            .map(|(key, value)| (key.to_string(), value))
            .collect(),
    };
    evaluate(&elaborated.checked, elaborated.specs[spec], &request)
        .results
        .into_iter()
        .map(|result| (result.name, result.outcome))
        .collect()
}

fn outcome<'a>(results: &'a [(String, Outcome)], name: &str) -> &'a Outcome {
    &results
        .iter()
        .find(|(rule, _)| rule == name)
        .expect("the rule exists")
        .1
}

#[test]
fn unless_chain_from_the_reference() {
    let elaborated = load(
        r#"
spec order_discount

data quantity: number
data is_vip:   false

rule discount:
  0%
  unless quantity >= 10 then 10%
  unless quantity >= 50 then 20%
  unless is_vip         then 25%
"#,
    );
    let results = run(
        &elaborated,
        "order_discount",
        vec![
            (
                "quantity",
                RequestValue::Value(Value::Number(rational_new(75, 1))),
            ),
            ("is_vip", RequestValue::Value(Value::Bool(true))),
        ],
    );
    assert_eq!(
        outcome(&results, "discount"),
        &Outcome::Val(Value::Ratio(rational_new(1, 4)))
    );
    let missing = run(&elaborated, "order_discount", vec![]);
    assert_eq!(
        outcome(&missing, "discount"),
        &Outcome::Veto(VetoReason::Missing(["quantity".to_string()].into()))
    );
}

#[test]
fn uses_with_bindings_and_units() {
    let elaborated = load(
        r#"
spec base_employee

data money: measure
  -> unit eur: 1.00

data name:   text
data salary: money

rule bonus:
  salary * 10%


spec manager

uses employee: base_employee
  -> with name: "Alice Smith"
  -> with salary: 8_000 eur

rule manager_bonus:
  employee.bonus as eur as number
"#,
    );
    let results = run(&elaborated, "manager", vec![]);
    assert_eq!(
        outcome(&results, "manager_bonus"),
        &Outcome::Val(Value::Number(rational_new(800, 1)))
    );
}

#[test]
fn unknown_names_are_errors() {
    let parsed = parse(
        "spec broken\n\nrule r:\n  missing_thing + 1\n",
        SourceType::Volatile,
        &ResourceLimits::default(),
    )
    .expect("parses");
    let Err(errors) = elaborate(&parsed) else {
        panic!("an unknown name is an error");
    };
    assert!(errors[0]
        .to_string()
        .contains("Unknown name 'missing_thing'"));
}
