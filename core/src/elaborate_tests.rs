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
    assert!(ratio.contains("type error: Math(Sqrt) on ratio"), "{ratio}");
}

fn number(numer: i64, denom: i64) -> Outcome {
    Outcome::Val(Value::Number(rational_new(numer, denom)))
}

fn provided_number(numer: i64, denom: i64) -> RequestValue {
    RequestValue::Value(Value::Number(rational_new(numer, denom)))
}

const PRICING: &str = r#"
spec pricing

data usd_rate: number

data money: measure
  -> unit eur: 1
  -> unit usd: usd_rate

data price: money
"#;

#[test]
fn a_literal_in_a_binding_is_sized_by_the_instance_it_binds() {
    let elaborated = load(&format!(
        "{PRICING}\n\nspec shop\n\nuses item: pricing\n  -> with usd_rate: 2\n  -> with price: 10 usd\n\nrule price_eur:\n  item.price as eur as number\n"
    ));
    let results = run(&elaborated, "shop", vec![]);
    assert_eq!(outcome(&results, "price_eur"), &number(20, 1));
}

#[test]
fn a_request_measure_is_sized_by_the_instance_its_type_is_named_through() {
    let elaborated = load(&format!(
        "{PRICING}\n\nspec shop\n\nuses p: pricing\n\ndata cost: p.money\n\nrule cost_eur:\n  cost as eur as number\n"
    ));
    let results = run(
        &elaborated,
        "shop",
        vec![
            ("p.usd_rate", provided_number(3, 1)),
            (
                "cost",
                RequestValue::Measure {
                    magnitude: rational_new(10, 1),
                    unit: 1,
                },
            ),
        ],
    );
    assert_eq!(outcome(&results, "cost_eur"), &number(30, 1));
}

#[test]
fn an_argument_of_another_instance_does_not_fit_a_dynamic_parameter() {
    let errors = elaboration_errors(&format!(
        "{PRICING}\n\nspec shop\n\nuses a: pricing\n\nuses b: pricing\n  -> with price: a.price\n\nrule r:\n  b.price\n"
    ));
    assert!(
        errors.contains("'price' is sized by the scales of one instance"),
        "{errors}"
    );
}

const BASKET: &str = r#"
spec item

data usd_rate: number

data money: measure
  -> unit eur: 1
  -> unit usd: usd_rate

data price: money


spec basket

uses item

data lines: item list
  -> with usd_rate: 2, price: 10 usd
  -> with usd_rate: 4, price: 1 usd
"#;

#[test]
fn rows_size_their_literals_and_a_sum_over_them_is_shown_in_a_literal_unit() {
    let elaborated = load(&format!(
        "{BASKET}\nrule total:\n  lines -> sum price\n\nrule total_eur:\n  (lines -> sum price) as eur as number\n"
    ));
    let results = run(&elaborated, "basket", vec![]);
    assert_eq!(outcome(&results, "total_eur"), &number(24, 1));
    match outcome(&results, "total") {
        Outcome::Val(Value::Measure(total)) => {
            assert_eq!(total.base, rational_new(24, 1));
            assert_eq!(total.unit, 0, "shown in eur, the literal unit");
            assert_eq!(total.owner, None, "a sum over rows has origin several");
        }
        other => panic!("the total is a measure, not {other:?}"),
    }
}

#[test]
fn a_conversion_to_a_dynamic_unit_of_values_from_several_instances_is_an_error() {
    let errors = elaboration_errors(&format!(
        "{BASKET}\nrule total_usd:\n  (lines -> sum price) as usd as number\n"
    ));
    assert!(
        errors.contains("'usd' has a dynamic scale, and this value is not sized by one instance"),
        "{errors}"
    );
}

#[test]
fn values_from_several_instances_need_a_literal_unit() {
    let errors = elaboration_errors(
        "spec item\n\ndata rate: number\n\ndata credit: measure\n  -> unit token: rate\n\ndata price: credit\n\n\nspec basket\n\nuses item\n\ndata lines: item list\n  -> with rate: 2, price: 1 token\n  -> with rate: 3, price: 1 token\n\nrule total:\n  lines -> sum price\n",
    );
    assert!(errors.contains("has no unit to be shown in"), "{errors}");
}

#[test]
fn an_empty_sum_is_zero_in_the_fallback_unit_sized_by_the_folds_origin() {
    let elaborated = load(
        "spec ledger\n\ndata usd_rate: number\n\ndata money: measure\n  -> unit usd: usd_rate\n  -> unit eur: 1\n\ndata amounts: money list\n\ndata token_rate: number\n\ndata credit: measure\n  -> unit token: token_rate\n\ndata credits: credit list\n\nrule total:\n  amounts -> sum\n\nrule total_credit:\n  credits -> sum\n",
    );
    let results = run(&elaborated, "ledger", vec![]);
    match outcome(&results, "total") {
        Outcome::Val(Value::Measure(total)) => {
            assert_eq!(total.base, rational_new(0, 1));
            assert_eq!(total.unit, 1, "eur, the unit with factor 1");
            assert!(total.owner.is_some(), "the fold's origin is the ledger");
        }
        other => panic!("the empty sum is a measure, not {other:?}"),
    }
    assert_eq!(
        outcome(&results, "total_credit"),
        &Outcome::Veto(VetoReason::Missing(["token_rate".to_string()].into())),
        "a dynamic fallback unit whose scale vetoes makes the empty sum veto"
    );
    let results = run(
        &elaborated,
        "ledger",
        vec![("token_rate", provided_number(5, 1))],
    );
    match outcome(&results, "total_credit") {
        Outcome::Val(Value::Measure(total)) => {
            assert_eq!(total.base, rational_new(0, 1));
            assert!(total.owner.is_some());
        }
        other => panic!("the empty sum is a measure, not {other:?}"),
    }
}

#[test]
fn a_conversion_across_dimensions_is_an_error() {
    let errors = elaboration_errors(
        "spec t\n\ndata money: measure\n  -> unit eur: 1\n\ndata weight: measure\n  -> unit gram: 1\n\ndata price: money\n\nrule r:\n  price as gram\n",
    );
    assert!(errors.contains("`(x in eur) * 1 gram`"), "{errors}");
}

#[test]
fn ratio_arithmetic_keeps_the_kind_of_the_operand_it_applies_to() {
    let elaborated = load(
        "spec rates\n\ndata annual_rate: ratio\n\ndata n: number\n\nrule monthly:\n  annual_rate / 12\n\nrule share:\n  20% / 50%\n\nrule times:\n  100 / 50%\n\nrule squared:\n  annual_rate ^ 2\n\nrule scaled:\n  n * annual_rate\n",
    );
    let results = run(
        &elaborated,
        "rates",
        vec![
            (
                "annual_rate",
                RequestValue::Value(Value::Ratio(rational_new(6, 100))),
            ),
            ("n", provided_number(10, 1)),
        ],
    );
    let ratio = |numer, denom| Outcome::Val(Value::Ratio(rational_new(numer, denom)));
    assert_eq!(outcome(&results, "monthly"), &ratio(1, 200));
    assert_eq!(outcome(&results, "share"), &ratio(2, 5));
    assert_eq!(outcome(&results, "times"), &number(200, 1));
    assert_eq!(outcome(&results, "squared"), &ratio(9, 2500));
    assert_eq!(outcome(&results, "scaled"), &number(3, 5));
}

#[test]
fn a_number_plus_a_ratio_and_a_ratio_over_a_measure_are_errors() {
    let errors = elaboration_errors("spec t\n\ndata n: number\n\nrule r:\n  n + 10%\n");
    assert!(errors.contains("is ambiguous"), "{errors}");
    let errors = elaboration_errors(
        "spec t\n\ndata money: measure\n  -> unit eur: 1\n\ndata price: money\n\nrule r:\n  10% / price\n",
    );
    assert!(
        errors.contains("a ratio divided by a measure has no kind"),
        "{errors}"
    );
}

#[test]
fn a_date_in_a_time_range_tests_its_clock() {
    let elaborated = load("spec hours\n\ndata at: date\n\nrule open:\n  at in 09:00...17:00\n");
    let at = |iso: &str| RequestValue::Value(Value::Date(parse_date(iso)));
    let morning = run(&elaborated, "hours", vec![("at", at("2025-03-04T10:30"))]);
    assert_eq!(outcome(&morning, "open"), &Outcome::Val(Value::Bool(true)));
    let day = run(&elaborated, "hours", vec![("at", at("2025-03-04"))]);
    assert_eq!(
        outcome(&day, "open"),
        &Outcome::Val(Value::Bool(false)),
        "a calendar day is 00:00"
    );
}

#[test]
fn an_intermediate_product_is_only_multiplied_divided_or_converted() {
    let elaborated = load(
        "spec box\n\ndata length: measure\n  -> unit meter: 1\n\ndata a: length\n\ndata b: length\n\ndata c: length\n\nrule depth:\n  ((a * b) / c) as meter as number\n\nrule side:\n  ((a ^ 3) / (b * c)) as meter as number\n",
    );
    let meters = |magnitude| RequestValue::Measure {
        magnitude: rational_new(magnitude, 1),
        unit: 0,
    };
    let results = run(
        &elaborated,
        "box",
        vec![("a", meters(6)), ("b", meters(4)), ("c", meters(3))],
    );
    assert_eq!(outcome(&results, "depth"), &number(8, 1));
    assert_eq!(outcome(&results, "side"), &number(18, 1));
    let errors = elaboration_errors(
        "spec box\n\ndata length: measure\n  -> unit meter: 1\n\ndata a: length\n\nrule area:\n  a * a\n",
    );
    assert!(
        errors.contains("can only be multiplied, divided"),
        "{errors}"
    );
    let errors = elaboration_errors(
        "spec box\n\ndata length: measure\n  -> unit meter: 1\n\ndata a: length\n\nrule bigger:\n  a * a > a * a\n",
    );
    assert!(
        errors.contains("can only be multiplied, divided"),
        "{errors}"
    );
}

#[test]
fn a_duration_with_a_dynamic_unit_shifts_dates_and_measures_spans() {
    let elaborated = load(
        "spec rota\n\ndata shift_seconds: number\n\ndata span: measure\n  -> unit second: 1\n  -> unit shift: shift_seconds\n  -> trait duration\n\ndata start: date\n\nrule finish:\n  start + 2 shift\n\nrule shifts:\n  (start...finish) as shift as number\n",
    );
    let results = run(
        &elaborated,
        "rota",
        vec![
            ("shift_seconds", provided_number(3_600, 1)),
            (
                "start",
                RequestValue::Value(Value::Date(parse_date("2025-03-04T08:00"))),
            ),
        ],
    );
    match outcome(&results, "finish") {
        Outcome::Val(Value::Date(finish)) => {
            assert_eq!((finish.hour, finish.minute), (10, 0));
        }
        other => panic!("the finish is a date, not {other:?}"),
    }
    assert_eq!(outcome(&results, "shifts"), &number(2, 1));
}

#[test]
fn a_choice_between_instances_has_no_owner_and_a_literal_unit() {
    let elaborated = load(&format!(
        "{PRICING}\n\nspec shop\n\nuses a: pricing\n  -> with usd_rate: 2\n  -> with price: 10 usd\n\nuses b: pricing\n  -> with usd_rate: 3\n  -> with price: 1 usd\n\ndata flag: boolean\n\nrule pick:\n  a.price\n  unless flag then b.price\n"
    ));
    let flag = |value| RequestValue::Value(Value::Bool(value));
    for (value, base) in [(false, 20), (true, 3)] {
        let results = run(&elaborated, "shop", vec![("flag", flag(value))]);
        match outcome(&results, "pick") {
            Outcome::Val(Value::Measure(pick)) => {
                assert_eq!(pick.base, rational_new(base, 1));
                assert_eq!(pick.unit, 0, "shown in eur, not in either instance's usd");
                assert_eq!(pick.owner, None);
            }
            other => panic!("the pick is a measure, not {other:?}"),
        }
    }
}

#[test]
fn a_sum_of_one_instance_keeps_its_owner_for_a_dynamic_conversion() {
    let elaborated = load(&format!(
        "{PRICING}\n\nspec shop\n\nuses item: pricing\n  -> with usd_rate: 2\n  -> with price: 10 usd\n\nrule total_usd:\n  (item.price + 5 usd) as usd as number\n"
    ));
    let results = run(&elaborated, "shop", vec![]);
    assert_eq!(outcome(&results, "total_usd"), &number(15, 1));
}

#[test]
fn a_power_with_a_ratio_exponent_keeps_the_base_kind() {
    let elaborated = load(
        "spec powers\n\ndata rate: ratio\n\nrule root:\n  2 ^ 50%\n\nrule exact:\n  4 ^ 50%\n\nrule shrink:\n  rate ^ 50%\n\nrule halved:\n  50% ^ 50%\n",
    );
    let results = run(
        &elaborated,
        "powers",
        vec![(
            "rate",
            RequestValue::Value(Value::Ratio(rational_new(1, 4))),
        )],
    );
    let decimal = |text: &str| {
        crate::rational::decimal_to_rational(text.parse().expect("decimal")).expect("rational")
    };
    assert_eq!(
        outcome(&results, "root"),
        &Outcome::Val(Value::Number(decimal("1.4142135623730950488016887242")))
    );
    assert_eq!(outcome(&results, "exact"), &number(2, 1));
    assert_eq!(
        outcome(&results, "shrink"),
        &Outcome::Val(Value::Ratio(rational_new(1, 2)))
    );
    assert_eq!(
        outcome(&results, "halved"),
        &Outcome::Val(Value::Ratio(decimal("0.7071067811865475244008443621")))
    );
}

#[test]
fn a_power_of_a_measure_needs_an_integer_literal_exponent() {
    for exponent in ["50%", "n", "(1 / 2)"] {
        let errors = elaboration_errors(&format!(
            "spec box\n\ndata length: measure\n  -> unit meter: 1\n\ndata a: length\n\ndata n: number\n\nrule root:\n  (a ^ {exponent}) as meter as number\n"
        ));
        assert!(
            errors.contains("a power of a measure needs an integer literal exponent"),
            "{exponent}: {errors}"
        );
    }
}

#[test]
fn a_minimum_or_maximum_over_rows_has_no_owner_and_a_literal_unit() {
    let elaborated = load(&format!(
        "{BASKET}\nrule cheapest:\n  lines -> min price\n\nrule dearest:\n  lines -> max price\n\nrule dearest_eur:\n  (lines -> max price) as eur as number\n"
    ));
    let results = run(&elaborated, "basket", vec![]);
    for (rule, base) in [("cheapest", 4), ("dearest", 20)] {
        match outcome(&results, rule) {
            Outcome::Val(Value::Measure(picked)) => {
                assert_eq!(picked.base, rational_new(base, 1), "{rule}");
                assert_eq!(picked.unit, 0, "{rule} is shown in eur, not in a row's usd");
                assert_eq!(picked.owner, None, "{rule} over rows has origin several");
            }
            other => panic!("{rule} is a measure, not {other:?}"),
        }
    }
    assert_eq!(outcome(&results, "dearest_eur"), &number(20, 1));
}

#[test]
fn a_minimum_or_maximum_over_rows_converts_to_a_dynamic_unit_is_an_error() {
    for fold in ["min", "max"] {
        let errors = elaboration_errors(&format!(
            "{BASKET}\nrule picked_usd:\n  (lines -> {fold} price) as usd as number\n"
        ));
        assert!(
            errors
                .contains("'usd' has a dynamic scale, and this value is not sized by one instance"),
            "{fold}: {errors}"
        );
    }
}

#[test]
fn a_minimum_or_maximum_over_rows_needs_a_literal_unit() {
    for fold in ["min", "max"] {
        let errors = elaboration_errors(&format!(
            "spec item\n\ndata rate: number\n\ndata credit: measure\n  -> unit token: rate\n\ndata price: credit\n\n\nspec basket\n\nuses item\n\ndata lines: item list\n  -> with rate: 2, price: 1 token\n  -> with rate: 3, price: 1 token\n\nrule picked:\n  lines -> {fold} price\n"
        ));
        assert!(
            errors.contains("a measure(token) from several instances has no unit to be shown in: none of its units has a literal scale"),
            "{fold}: {errors}"
        );
    }
}

const WEIGHT: &str = r#"
spec parcel

data weight: measure
  -> unit kilogram: 1
  -> unit gram: 0.001

data parcel: weight
"#;

fn measure_of(outcome: &Outcome) -> &crate::value::Measure {
    match outcome {
        Outcome::Val(Value::Measure(measure)) => measure,
        other => panic!("a measure, not {other:?}"),
    }
}

#[test]
fn a_range_of_measures_orders_its_ends_by_base_magnitude_and_keeps_their_units() {
    let elaborated = load(&format!(
        "{WEIGHT}\nrule low:\n  lower 2 kilogram...500 gram\n\nrule high:\n  upper 2 kilogram...500 gram\n\nrule inside:\n  parcel in 2 kilogram...500 gram\n\nrule width:\n  (2 kilogram...500 gram) as gram as number\n"
    ));
    let grams = |magnitude| RequestValue::Measure {
        magnitude: rational_new(magnitude, 1),
        unit: 1,
    };
    let results = run(&elaborated, "parcel", vec![("parcel", grams(500))]);
    let low = measure_of(outcome(&results, "low"));
    assert_eq!((low.base.clone(), low.unit), (rational_new(1, 2), 1));
    let high = measure_of(outcome(&results, "high"));
    assert_eq!((high.base.clone(), high.unit), (rational_new(2, 1), 0));
    assert_eq!(
        outcome(&results, "inside"),
        &Outcome::Val(Value::Bool(true)),
        "the lower end is in the range"
    );
    assert_eq!(outcome(&results, "width"), &number(1_500, 1));
    let results = run(&elaborated, "parcel", vec![("parcel", grams(2_000))]);
    assert_eq!(
        outcome(&results, "inside"),
        &Outcome::Val(Value::Bool(false)),
        "the upper end is not in the range"
    );
}

#[test]
fn a_bare_measure_range_has_a_family_of_its_own_and_takes_no_unit_rows() {
    let elaborated = load("spec parcel\n\ndata band: measure range\n\nrule low:\n  lower band\n");
    let results = run(&elaborated, "parcel", vec![]);
    assert_eq!(
        outcome(&results, "low"),
        &Outcome::Veto(VetoReason::Missing(["band".to_string()].into()))
    );
    let errors = elaboration_errors(
        "spec parcel\n\ndata band: measure range\n\nrule inside:\n  1 kilogram in band\n",
    );
    assert!(errors.contains("kilogram"), "{errors}");
    let errors =
        elaboration_errors("spec parcel\n\ndata band: measure range\n  -> unit kilogram: 1\n");
    assert!(
        errors.contains("The range 'band' takes no unit rows"),
        "{errors}"
    );
}

const BUDGETS: &str = r#"
spec pricing

data usd_rate: number

data money: measure
  -> unit eur: 1
  -> unit usd: usd_rate

data price: money

data budget: money range
"#;

#[test]
fn a_request_range_is_sized_by_its_origin_and_ordered() {
    let elaborated = load(&format!(
        "{BUDGETS}\n\nspec shop\n\nuses p: pricing\n\ndata budget: p.money range\n\nrule low_eur:\n  lower(budget) as eur as number\n\nrule high_usd:\n  upper(budget) as usd as number\n"
    ));
    let results = run(
        &elaborated,
        "shop",
        vec![
            ("p.usd_rate", provided_number(2, 1)),
            (
                "budget",
                RequestValue::MeasureRange {
                    low: (rational_new(30, 1), 1),
                    high: (rational_new(10, 1), 0),
                },
            ),
        ],
    );
    assert_eq!(outcome(&results, "low_eur"), &number(10, 1));
    assert_eq!(outcome(&results, "high_usd"), &number(30, 1));
}

#[test]
fn a_request_range_of_numbers_in_descending_order_is_swapped() {
    let elaborated =
        load("spec band\n\ndata band: number range\n\nrule low:\n  lower band\n\nrule high:\n  upper band\n");
    let results = run(
        &elaborated,
        "band",
        vec![(
            "band",
            RequestValue::Value(Value::Range(
                Box::new(Value::Number(rational_new(10, 1))),
                Box::new(Value::Number(rational_new(5, 1))),
            )),
        )],
    );
    assert_eq!(outcome(&results, "low"), &number(5, 1));
    assert_eq!(outcome(&results, "high"), &number(10, 1));
}

#[test]
fn a_range_literal_in_a_binding_is_sized_by_the_instance_it_binds() {
    let elaborated = load(&format!(
        "{BUDGETS}\n\nspec shop\n\nuses item: pricing\n  -> with usd_rate: 2\n  -> with budget: 30 usd...10 usd\n\nrule low_eur:\n  lower(item.budget) as eur as number\n\nrule width_usd:\n  item.budget as usd as number\n"
    ));
    let results = run(&elaborated, "shop", vec![]);
    assert_eq!(outcome(&results, "low_eur"), &number(20, 1));
    assert_eq!(outcome(&results, "width_usd"), &number(20, 1));
}

#[test]
fn a_range_literal_in_a_rule_list_row_is_sized_by_the_row_it_binds() {
    let item = "spec item\n\ndata rate: number\n\ndata credit: measure\n  -> unit coin: 1\n  -> unit token: rate\n\ndata band: credit range\n\n\nspec basket\n\nuses item\n";
    for (band, width, low) in [
        ("1 token...3 token", 4, 2),
        ("1 coin...3 coin", 2, 1),
        ("3 token...1 coin", 5, 1),
    ] {
        let elaborated = load(&format!(
            "{item}\nrule lines:\n  item list\n  -> with rate: 2, band: {band}\n\nrule head:\n  lines -> first\n\nrule width:\n  head.band as coin as number\n\nrule low:\n  lower(head.band) as coin as number\n"
        ));
        let results = run(&elaborated, "basket", vec![]);
        assert_eq!(outcome(&results, "width"), &number(width, 1), "{band}");
        assert_eq!(outcome(&results, "low"), &number(low, 1), "{band}");
    }
}

#[test]
fn overlapping_range_literals_of_rule_list_rows_are_an_error() {
    let errors = elaboration_errors(
        "spec item\n\ndata credit: measure\n  -> unit coin: 1\n\ndata band: credit range\n\n\nspec basket\n\nuses item\n\nrule lines:\n  item list\n  -> key band\n  -> with band: 1 coin...3 coin\n  -> with band: 2 coin...5 coin\n",
    );
    assert!(
        errors.contains("The rows 1 and 2 of 'row' have overlapping keys."),
        "{errors}"
    );
}

#[test]
fn a_non_literal_end_in_a_rule_list_row_follows_strict_arguments() {
    let errors = elaboration_errors(
        "spec item\n\ndata rate: number\n\ndata credit: measure\n  -> unit token: rate\n\ndata band: credit range\n\ndata price: credit\n\n\nspec basket\n\nuses item\n  -> with rate: 3\n  -> with price: 1 token\n\nrule lines:\n  item list\n  -> with rate: 2, band: 1 token...item.price\n",
    );
    assert!(
        errors.contains("'band' is sized by the scales of one instance"),
        "{errors}"
    );
}

#[test]
fn a_ratio_range_literal_in_a_rule_list_row_takes_bare_numbers() {
    let elaborated = load(
        "spec row\n\ndata k: ratio range\n\n\nspec catalog\n\nuses row\n\nrule items:\n  row list\n  -> key k\n  -> with k: 0.1...0.5\n\nrule head:\n  items -> first\n\nrule low:\n  lower(head.k)\n",
    );
    let results = run(&elaborated, "catalog", vec![]);
    assert_eq!(
        outcome(&results, "low"),
        &Outcome::Val(Value::Ratio(rational_new(1, 10)))
    );
}

#[test]
fn a_range_of_another_instance_does_not_fit_a_dynamic_parameter() {
    let errors = elaboration_errors(&format!(
        "{BUDGETS}\n\nspec shop\n\nuses a: pricing\n  -> with usd_rate: 2\n\nuses b: pricing\n  -> with budget: a.budget\n\nrule r:\n  lower b.budget\n"
    ));
    assert!(
        errors.contains("'budget' is sized by the scales of one instance"),
        "{errors}"
    );
}

#[test]
fn a_range_of_one_instance_keeps_its_owner_for_a_dynamic_span() {
    let elaborated = load(&format!(
        "{BUDGETS}\n\nspec shop\n\nuses item: pricing\n  -> with usd_rate: 2\n  -> with price: 10 usd\n\nrule width_usd:\n  (item.price...(item.price * 3)) as usd as number\n\nrule low:\n  lower item.price...(item.price * 3)\n"
    ));
    let results = run(&elaborated, "shop", vec![]);
    assert_eq!(outcome(&results, "width_usd"), &number(20, 1));
    let low = measure_of(outcome(&results, "low"));
    assert_eq!(low.unit, 1, "the end keeps its dynamic unit");
    assert!(low.owner.is_some(), "the end keeps its owner");
}

#[test]
fn a_range_over_two_instances_has_ends_and_a_span_without_an_owner() {
    let elaborated = load(&format!(
        "{BASKET}\nrule head:\n  lines -> first\n\nrule tail:\n  lines -> last\n\nrule low:\n  lower head.price...tail.price\n\nrule high:\n  upper head.price...tail.price\n\nrule width:\n  (head.price...tail.price) as eur\n\nrule inside:\n  10 eur in head.price...tail.price\n"
    ));
    let results = run(&elaborated, "basket", vec![]);
    for (rule, base) in [("low", 4), ("high", 20), ("width", 16)] {
        let value = measure_of(outcome(&results, rule));
        assert_eq!(value.base, rational_new(base, 1), "{rule}");
        assert_eq!(value.unit, 0, "{rule} is shown in eur, not in a row's usd");
        assert_eq!(value.owner, None, "{rule} has origin several");
    }
    assert_eq!(
        outcome(&results, "inside"),
        &Outcome::Val(Value::Bool(true))
    );
    let errors = elaboration_errors(&format!(
        "{BASKET}\nrule head:\n  lines -> first\n\nrule tail:\n  lines -> last\n\nrule width:\n  (head.price...tail.price) as usd as number\n"
    ));
    assert!(
        errors.contains("'usd' has a dynamic scale, and this value is not sized by one instance"),
        "{errors}"
    );
}

#[test]
fn an_end_of_a_range_over_two_instances_needs_a_literal_unit() {
    let errors = elaboration_errors(
        "spec item\n\ndata rate: number\n\ndata credit: measure\n  -> unit token: rate\n\ndata price: credit\n\n\nspec basket\n\nuses item\n\ndata lines: item list\n  -> with rate: 2, price: 1 token\n  -> with rate: 3, price: 1 token\n\nrule head:\n  lines -> first\n\nrule tail:\n  lines -> last\n\nrule low:\n  lower head.price...tail.price\n",
    );
    assert!(
        errors.contains("a measure(token) from several instances has no unit to be shown in: none of its units has a literal scale"),
        "{errors}"
    );
}

#[test]
fn a_calendar_with_a_dynamic_unit_measures_date_spans() {
    let elaborated = load(
        "spec lease\n\ndata term_months: number\n\ndata period: measure\n  -> unit month: 1\n  -> unit term: term_months\n  -> trait calendar\n\ndata start: date\n\nrule terms:\n  (start...(start + 2 term)) as term as number\n",
    );
    let results = run(
        &elaborated,
        "lease",
        vec![
            ("term_months", provided_number(6, 1)),
            (
                "start",
                RequestValue::Value(Value::Date(parse_date("2025-01-31"))),
            ),
        ],
    );
    assert_eq!(outcome(&results, "terms"), &number(2, 1));
}

const RATES: &str = r#"
spec rate

data weight: measure
  -> unit kilogram: 1
  -> unit gram: 0.001

data money: measure
  -> unit eur: 1

data band:  weight range
data price: money


spec shipping

uses rate

data parcel_weight: rate.weight
"#;

#[test]
fn a_range_key_matches_by_containment() {
    let elaborated = load(&format!(
        "{RATES}\ndata rates: rate list\n  -> key band\n  -> with band: 0 kilogram...2 kilogram, price: 4 eur\n  -> with band: 2000 gram...10 kilogram, price: 6 eur\n\nrule cost:\n  (rates -> find parcel_weight).price as eur as number\n"
    ));
    let kilograms = |magnitude| RequestValue::Measure {
        magnitude: rational_new(magnitude, 1),
        unit: 0,
    };
    for (weight, cost) in [(1, 4), (2, 6)] {
        let results = run(
            &elaborated,
            "shipping",
            vec![("parcel_weight", kilograms(weight))],
        );
        assert_eq!(outcome(&results, "cost"), &number(cost, 1), "{weight} kg");
    }
    let results = run(
        &elaborated,
        "shipping",
        vec![("parcel_weight", kilograms(10))],
    );
    assert!(
        matches!(
            outcome(&results, "cost"),
            Outcome::Veto(VetoReason::Computation(_))
        ),
        "a weight outside every band vetoes"
    );
}

#[test]
fn overlapping_literal_range_keys_are_an_error() {
    let errors = elaboration_errors(&format!(
        "{RATES}\ndata rates: rate list\n  -> key band\n  -> with band: 0 kilogram...2 kilogram, price: 4 eur\n  -> with band: 1500 gram...10 kilogram, price: 6 eur\n"
    ));
    assert!(
        errors.contains("The rows 1 and 2 of 'rates' have overlapping keys."),
        "{errors}"
    );
}

#[test]
fn duplicate_literal_keys_of_a_rule_list_are_an_error() {
    let errors = elaboration_errors(
        "spec row\n\ndata name: text\ndata score: number\n\n\nspec catalog\n\nuses row\n\nrule items:\n  row list\n  -> key name\n  -> with name: \"Ada\", score: 10\n  -> with name: \"Grace\", score: 11\n  -> with name: \"Ada\", score: 12\n",
    );
    assert!(
        errors.contains("The rows 1 and 3 of 'row' have the same key."),
        "{errors}"
    );
}

#[test]
fn literal_keys_of_another_type_are_a_type_error_not_a_crash() {
    let errors = elaboration_errors(
        "spec row\n\ndata name: number\n\n\nspec catalog\n\nuses row\n\nrule items:\n  row list\n  -> key name\n  -> with name: 1\n  -> with name: \"x\"\n",
    );
    assert!(
        errors.contains("type error: argument 'name' is text, expected number"),
        "{errors}"
    );
    for (row, expected) in [
        (
            "0...5",
            "type error: argument 'band' is number range, expected measure#",
        ),
        ("\"a\"...\"b\"", "type error: RangeOf on text, text"),
    ] {
        let errors = elaboration_errors(&format!(
            "{RATES}\ndata rates: rate list\n  -> key band\n  -> with band: 0 kilogram...2 kilogram, price: 4 eur\n  -> with band: {row}, price: 6 eur\n"
        ));
        assert!(errors.contains(expected), "{row}: {errors}");
    }
    let errors = elaboration_errors(&format!(
        "{RATES}\ndata rates: rate list\n  -> key band\n  -> with band: 0 kilogram...2 kilogram, price: 4 eur\n  -> with band: 5, price: 6 eur\n"
    ));
    assert!(
        errors.contains("type error: argument 'band' is number, expected measure#"),
        "{errors}"
    );
}

#[test]
fn a_range_of_two_families_or_of_an_unordered_type_is_an_error() {
    let errors = elaboration_errors(&format!(
        "{WEIGHT}\ndata money: measure\n  -> unit eur: 1\n\nrule mixed:\n  1 kilogram...2 eur\n"
    ));
    assert!(
        errors.contains("type error: RangeOf on measure#"),
        "{errors}"
    );
    let errors = elaboration_errors(&format!(
        "{WEIGHT}\ndata money: measure\n  -> unit eur: 1\n\nrule inside:\n  1 eur in 1 kilogram...2 kilogram\n"
    ));
    assert!(
        errors.contains("type error: In on measure#") && errors.contains(" range"),
        "{errors}"
    );
    let errors = elaboration_errors("spec flags\n\ndata flags: boolean range\n");
    assert!(
        errors.contains("The range 'flags' is of boolean, which has no order"),
        "{errors}"
    );
}
