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

#[test]
fn a_slot_bound_to_another_instances_rule() {
    let elaborated = load(
        "spec source_spec\ndata x: number\nrule computed: x * 2\n\nspec inner\ndata slot: number\n\nspec outer\nuses src: source_spec\nuses i: inner\n  -> with slot: src.computed\nrule r: i.slot\n",
    );
    let results = run(
        &elaborated,
        "outer",
        vec![(
            "src.x",
            RequestValue::Value(Value::Number(rational_new(5, 1))),
        )],
    );
    assert_eq!(
        outcome(&results, "r"),
        &Outcome::Val(Value::Number(rational_new(10, 1)))
    );
}

#[test]
fn a_name_declared_twice_in_a_spec_is_an_error() {
    let rules = elaboration_errors("spec t\ndata x: 10\nrule total: x * 2\nrule total: x * 3\n");
    assert!(
        rules.contains("'total' is declared as a rule but is already used for a rule"),
        "{rules}"
    );
    let aliases = elaboration_errors(
        "spec rate\ndata band: text\n\nspec parcel\nuses rate\nuses rate\nrule r: rate.band\n",
    );
    assert!(
        aliases.contains(
            "'rate' is declared as a 'uses' alias but is already used for a 'uses' alias"
        ),
        "{aliases}"
    );
    let mixed = elaboration_errors("spec t\ndata x: 1\nrule x: 2\n");
    assert!(
        mixed.contains("'x' is declared as a rule but is already used for data"),
        "{mixed}"
    );
}

#[test]
fn approximate_functions_are_correctly_rounded_or_veto() {
    let elaborated = load(
        r#"
spec geometry

data side: number

rule diagonal: sqrt (side * side * 2)
rule rise:     sin side
rule run:      cos side
rule slope:    tan side
rule angle:    atan side
rule growth:   exp side
rule scale:    log side
rule wedge:    asin (side / 2)
rule spread:   acos (side / 2)
rule cube:     side ^ (1 / 3)
"#,
    );
    let decimal = |text: &str| {
        Outcome::Val(Value::Number(
            crate::rational::decimal_to_rational(text.parse().expect("decimal")).expect("rational"),
        ))
    };
    let side = |value: i64| {
        vec![(
            "side",
            RequestValue::Value(Value::Number(rational_new(value, 1))),
        )]
    };
    let results = run(&elaborated, "geometry", side(1));
    for (rule, expected) in [
        ("diagonal", "1.4142135623730950488016887242"),
        ("rise", "0.8414709848078965066525023216"),
        ("run", "0.5403023058681397174009366074"),
        ("slope", "1.5574077246549022305069748075"),
        ("angle", "0.7853981633974483096156608458"),
        ("growth", "2.7182818284590452353602874714"),
        ("scale", "0"),
        ("wedge", "0.5235987755982988730771072305"),
        ("spread", "1.0471975511965977461542144611"),
        ("cube", "1"),
    ] {
        assert_eq!(outcome(&results, rule), &decimal(expected), "{rule}");
    }
    let negative = run(&elaborated, "geometry", side(-8));
    assert_eq!(outcome(&negative, "cube"), &decimal("-2"));
    for rule in ["scale", "wedge", "spread"] {
        assert!(
            matches!(
                outcome(&negative, rule),
                Outcome::Veto(VetoReason::Computation(_))
            ),
            "{rule} is outside its domain"
        );
    }
    let ratio = elaboration_errors("spec t\nrule r: sqrt 50%\n");
    assert!(!ratio.is_empty());
}
