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
    run_at(elaborated, spec, "2025-01-01", data)
}

fn run_at(
    elaborated: &Elaborated,
    spec: &str,
    instant: &str,
    data: Vec<(&str, RequestValue)>,
) -> Vec<(String, Outcome)> {
    let request = Request {
        now: parse_date(instant),
        data: data
            .into_iter()
            .map(|(key, value)| (key.to_string(), value))
            .collect(),
    };
    let root = elaborated
        .version_at(spec, &request.now)
        .expect("a version is in force at the request date");
    evaluate(&elaborated.checked, root, &request)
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

#[test]
fn a_pin_selects_a_version_and_now_stays_the_request_date() {
    let elaborated = load(
        r#"
spec clock_source 2020-01-01

data label: "first"

rule seen_now:
  now


spec clock_source 2025-01-01

data label: "second"

rule seen_now:
  now


spec consumer 2020-01-01

uses pinned: clock_source 2021-06-01

uses unpinned: clock_source

rule pinned_label:
  pinned.label

rule pinned_now:
  pinned.seen_now

rule unpinned_label:
  unpinned.label
"#,
    );
    let text = |value: &str| Outcome::Val(Value::Text(value.to_string()));
    let late = run_at(&elaborated, "consumer", "2026-03-01", vec![]);
    assert_eq!(outcome(&late, "pinned_label"), &text("first"));
    assert_eq!(outcome(&late, "unpinned_label"), &text("second"));
    assert_eq!(
        outcome(&late, "pinned_now"),
        &Outcome::Val(Value::Date(parse_date("2026-03-01").in_zone(0))),
        "a pin selects a version; now stays the request date"
    );
    let early = run_at(&elaborated, "consumer", "2022-03-01", vec![]);
    assert_eq!(outcome(&early, "unpinned_label"), &text("first"));
}

fn elaboration_errors(source: &str) -> String {
    let parsed = parse(source, SourceType::Volatile, &ResourceLimits::default()).expect("parses");
    match elaborate(&parsed) {
        Ok(_) => panic!("the source is invalid Lemma"),
        Err(errors) => errors
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("; "),
    }
}

#[test]
fn an_unpinned_dependency_must_cover_the_importer() {
    let errors = elaboration_errors(
        "spec dep 2020-01-01\n\ndata x: 1\n\n\nspec consumer\n\nuses dep\n\nrule r:\n  dep.x\n",
    );
    assert!(
        errors.contains("has no effective date and the first 'dep' starts at"),
        "{errors}"
    );
}

#[test]
fn a_name_read_through_an_unpinned_import_has_one_type_in_every_version() {
    let errors = elaboration_errors(
        "spec calc\n\nrule fee:\n  1\n\n\nspec calc 2025-06-01\n\nrule fee:\n  \"one\"\n\n\nspec shop\n\nuses calc\n\nrule r:\n  calc.fee\n",
    );
    assert!(errors.contains("'fee' has type"), "{errors}");
}

#[test]
fn option_rows_of_one_declaration_form_one_set() {
    let elaborated = load(
        "spec country\n\ndata code: text\n  -> option \"NL\"\n  -> option \"BE\"\n\nrule is_dutch:\n  code is \"NL\"\n",
    );
    let text = |value: &str| RequestValue::Value(Value::Text(value.to_string()));
    let dutch = run(&elaborated, "country", vec![("code", text("NL"))]);
    assert_eq!(
        outcome(&dutch, "is_dutch"),
        &Outcome::Val(Value::Bool(true))
    );
    let belgian = run(&elaborated, "country", vec![("code", text("BE"))]);
    assert_eq!(
        outcome(&belgian, "is_dutch"),
        &Outcome::Val(Value::Bool(false))
    );
    let other = run(&elaborated, "country", vec![("code", text("DE"))]);
    assert!(matches!(
        outcome(&other, "is_dutch"),
        Outcome::Veto(VetoReason::InvalidData { .. })
    ));
}
