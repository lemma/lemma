//! A unit of a list's rows whose scale is data of a row (`lines.money.usd`) has a size
//! only in a row of the list. A use that names no single row is a planning error, and
//! in the argument of a command over the list it takes each row's scale.

use crate::document;
use crate::lists::*;
use lemma_engine::data;

fn source(rule: &str) -> String {
    format!(
        r#"
spec line
data eur_per_usd: number
data money: measure
  -> unit eur: 1
  -> unit usd: eur_per_usd
data price: money

spec parcel
data eur_per_usd: number
data weight: number

spec probe
uses line
uses parcel
data total: line.money
data lines: line list
data parcels: parcel list
data caps: line.money list -> with 5 eur
{rule}
"#
    )
}

/// The source text a planning error points at, and its message.
fn rejected(code: &str) -> (String, String) {
    let error = load_planning_err(code);
    let located = error
        .strip_prefix("source-1.lemma:")
        .unwrap_or_else(|| panic!("no location: {error}"));
    let (span, message) = located.split_once(": ").expect("location and message");
    let (start, end) = span.split_once("..").expect("span");
    let at = |offset: &str| offset.parse::<usize>().expect("offset");
    (code[at(start)..at(end)].into(), message.into())
}

/// Every case is rejected with `message`, at the quoted part of the rule.
fn assert_planning_error(cases: &[(&str, &str)], message: &str) {
    for (rule, place) in cases {
        assert_eq!(
            rejected(&source(rule)),
            (place.to_string(), message.to_string()),
            "{rule}"
        );
    }
}

/// The value of `out` plain and explained, or why there is none.
fn evaluate_out(code: &str, data: Data) -> String {
    let mut engine = Engine::new();
    if let Err(error) = document::plan_all(&mut engine, code) {
        return error.to_string();
    }
    let answer = evaluate(&engine, "probe", data);
    let out = &answer["out"];
    assert_eq!(out.explain().root().expect("root").format(), out.format());
    match out.format() {
        Some(value) => value.to_owned(),
        None => format!("no value: {:?}", out.violations()),
    }
}

fn assert_all(results: Vec<(&str, String, &str)>) {
    let wrong: Vec<_> = results
        .into_iter()
        .filter(|(_, actual, expected)| actual != expected)
        .collect();
    assert!(
        wrong.is_empty(),
        "(rule, actual, expected) of the cases that differ: {wrong:#?}"
    );
}

fn two_rows() -> Data {
    data! {
        "line.eur_per_usd": 3,
        "total": "10 eur",
        "lines": [
            {"price": "10 usd", "eur_per_usd": 2},
            {"price": "10 usd", "eur_per_usd": 4}
        ],
        "parcels": Vec::<Data>::new()
    }
}

fn assert_results(cases: &[(&str, &str)]) {
    assert_all(
        cases
            .iter()
            .map(|(rule, expected)| (*rule, evaluate_out(&source(rule), two_rows()), *expected))
            .collect(),
    );
}

const NO_ROW: &str = "each row of `lines` sizes unit `usd`, and this value has no row: read it from one row, or name the unit through the `uses` of the rows";

#[test]
fn literal_outside_the_rows_is_a_planning_error() {
    assert_planning_error(
        &[
            (
                "rule out:\n  (1 lines.money.usd) as eur",
                "(1 lines.money.usd)",
            ),
            ("rule out:\n  1 lines.money.usd", "1 lines.money.usd"),
            (
                "rule out:\n  total > 1 lines.money.usd",
                "1 lines.money.usd",
            ),
            (
                "rule out:\n  (lines -> first).price + 1 lines.money.usd",
                "1 lines.money.usd",
            ),
            (
                "rule out:\n  total\n  unless total > 1 lines.money.usd then total",
                "1 lines.money.usd",
            ),
            (
                "rule out:\n  1 lines.money.usd...5 lines.money.usd",
                "1 lines.money.usd",
            ),
            (
                "rule out:\n  total in 1 lines.money.usd...5 lines.money.usd",
                "1 lines.money.usd",
            ),
            (
                "rule out:\n  total -> round 1 lines.money.usd",
                "1 lines.money.usd",
            ),
            (
                "rule out:\n  abs (1 lines.money.usd)",
                "(1 lines.money.usd)",
            ),
            (
                "rule out:\n  caps -> where(> 1 lines.money.usd) -> count",
                "1 lines.money.usd",
            ),
            (
                "rule out:\n  caps -> with 1 lines.money.usd -> sum",
                "1 lines.money.usd",
            ),
            (
                "rule out:\n  lines -> with price: 5 lines.money.usd, eur_per_usd: 2 -> count",
                "5 lines.money.usd",
            ),
            (
                "rule out:\n  (lines -> find((1 lines.money.usd) as eur as number)).price",
                "(1 lines.money.usd)",
            ),
            (
                "rule out:\n  parcels -> where((1 lines.money.usd) > total) -> count",
                "(1 lines.money.usd)",
            ),
            (
                "data fee: 5 lines.money.usd\nrule out:\n  fee",
                "data fee: 5 lines.money.usd",
            ),
            (
                "data fee: 5 lines.money.usd\nrule out:\n  total",
                "data fee: 5 lines.money.usd",
            ),
        ],
        NO_ROW,
    );
}

#[test]
fn conversion_of_a_value_that_names_no_row_is_a_planning_error() {
    assert_planning_error(
        &[
            ("rule out:\n  total as lines.money.usd", "total as lines.money.usd"),
            ("rule out:\n  (1 line.money.usd) as lines.money.usd", "(1 line.money.usd) as lines.money.usd"),
            ("rule out:\n  5 as lines.money.usd", "5 as lines.money.usd"),
            ("rule doubled:\n  total * 2\nrule out:\n  doubled as lines.money.usd", "doubled as lines.money.usd"),
            ("rule out:\n  ((lines -> count) * total) as lines.money.usd", "((lines -> count) * total) as lines.money.usd"),
            ("rule out:\n  (lines -> max lines.price) as lines.money.usd", "(lines -> max lines.price) as lines.money.usd"),
            ("rule out:\n  (lines -> sum lines.price) as lines.money.usd", "(lines -> sum lines.price) as lines.money.usd"),
            ("rule out:\n  (lines -> min lines.price) as lines.money.usd", "(lines -> min lines.price) as lines.money.usd"),
            ("rule out:\n  (lines -> avg lines.price) as lines.money.usd", "(lines -> avg lines.price) as lines.money.usd"),
            ("rule highest:\n  lines -> max lines.price\nrule out:\n  highest as lines.money.usd", "highest as lines.money.usd"),
            ("rule out:\n  (lines -> sum lines.price) as lines.money.usd > total", "(lines -> sum lines.price) as lines.money.usd"),
            ("rule out:\n  total\n  unless (lines -> count) > 1 then (lines -> sum lines.price) as lines.money.usd", "(lines -> sum lines.price) as lines.money.usd"),
            ("rule out:\n  (lines -> sum(total)) as lines.money.usd", "(lines -> sum(total)) as lines.money.usd"),
            ("rule out:\n  parcels -> sum(total as lines.money.usd as number)", "total as lines.money.usd"),
        ],
        NO_ROW,
    );
}

/// `as number` counts in the unit of the converted value's type, here the rows'.
#[test]
fn counting_a_value_that_names_no_row_is_a_planning_error() {
    assert_planning_error(
        &[
            ("rule out:\n  ((lines -> first).price + (lines -> last).price) as lines.money.usd as number", "((lines -> first).price + (lines -> last).price) as lines.money.usd"),
            ("rule out:\n  ((lines -> first).price + 1 line.money.eur) as lines.money.usd as number", "((lines -> first).price + 1 line.money.eur) as lines.money.usd"),
            ("rule out:\n  ((lines -> first).price + total) as lines.money.usd as number", "((lines -> first).price + total) as lines.money.usd"),
            ("rule out:\n  abs((lines -> first).price) as lines.money.usd as number", "abs((lines -> first).price) as lines.money.usd"),
            ("rule out:\n  (caps -> first) as lines.money.usd as number", "(caps -> first) as lines.money.usd"),
            ("rule price:\n  (lines -> first).price\n  unless (lines -> count) > 1 then total\nrule out:\n  price as lines.money.usd as number", "price as lines.money.usd"),
            ("rule counted:\n  total as lines.money.usd as number\nrule out:\n  lines -> sum(counted)", "total as lines.money.usd"),
        ],
        NO_ROW,
    );
    assert_planning_error(
        &[(
            "rule out:\n  abs((lines -> first).price as lines.money.usd) as number",
            "abs((lines -> first).price as lines.money.usd) as number",
        )],
        "Cannot use 'as number' on a measure without a unit. Convert to a unit first, then use 'as number'.",
    );
    assert_planning_error(
        &[(
            "rule out:\n  ((lines -> first).price -> round 1 eur) as lines.money.eur as lines.money.usd as number",
            "((lines -> first).price -> round 1 eur) as lines.money.eur as lines.money.usd",
        )],
        NO_ROW,
    );
}

#[test]
fn data_typed_by_the_rows_is_a_planning_error() {
    let accepted: Vec<_> = [
        "data fees: lines.money list\nrule out:\n  fees -> sum",
        "data fee: lines.money\nrule out:\n  fee",
        "data fees: lines.price list\nrule out:\n  fees -> sum",
    ]
    .into_iter()
    .filter(|rule| document::plan_all(&mut Engine::new(), source(rule).as_str()).is_ok())
    .collect();
    assert!(accepted.is_empty(), "planned: {accepted:#?}");
}

#[test]
fn a_rule_list_typed_by_the_rows_holds_the_units_it_writes() {
    assert_results(&[(
        "rule fees: lines.price list\n  -> with 3 line.money.usd\nrule out:\n  fees -> sum",
        "9 eur",
    )]);
}

#[test]
fn forms_naming_a_row_stay_valid() {
    assert_results(&[
        ("rule out:\n  (1 line.money.usd) as eur", "3 eur"),
        (
            "rule out:\n  (lines -> first).price as lines.money.usd",
            "10 usd",
        ),
        (
            "rule out:\n  (lines -> sort lines.price desc -> first).price as lines.money.usd",
            "10 usd",
        ),
        (
            "rule first_price:\n  (lines -> first).price\nrule out:\n  first_price as lines.money.usd as number",
            "10",
        ),
        (
            "rule out:\n  ((lines -> last).price * 2) as lines.money.usd as number",
            "20",
        ),
        (
            "rule out:\n  (50% * (lines -> first).price / 5) as lines.money.usd as number",
            "1",
        ),
        // Both reads are of one row.
        (
            "rule out:\n  ((lines -> first).price + (lines -> first).price) as lines.money.usd as number",
            "20",
        ),
        // Every branch is read from a row.
        (
            "rule price:\n  (lines -> first).price\n  unless (lines -> count) > 1 then (lines -> last).price\nrule out:\n  price as lines.money.usd as number",
            "10",
        ),
        (
            "rule price:\n  (lines -> first).price\n  unless (lines -> count) > 5 then veto \"too many\"\nrule out:\n  price as lines.money.usd as number",
            "10",
        ),
        // 10 usd at each row's rate against 1 usd at the same rate.
        (
            "rule out:\n  lines -> where(price > 9 lines.money.usd) -> count",
            "2",
        ),
        (
            "rule out:\n  lines -> sum(price + 1 lines.money.usd)",
            "66 eur",
        ),
        (
            "rule out:\n  lines -> sum(price as lines.money.usd as number)",
            "20",
        ),
    ]);
}

#[test]
fn a_use_that_reads_no_field_takes_each_rows_scale() {
    assert_results(&[
        ("rule out:\n  lines -> sum((1 lines.money.usd) as eur)", "6 eur"),
        ("rule out:\n  lines -> sum((1 usd) as eur)", "6 eur"),
        ("rule out:\n  lines -> sum(1 lines.money.usd)", "6 eur"),
        (
            "rule out:\n  lines -> sum((2 as lines.money.usd) as eur)",
            "12 eur",
        ),
        (
            "rule out:\n  lines -> where(total > 3 lines.money.usd) -> count",
            "1",
        ),
        (
            "rule out:\n  lines -> sum(total as lines.money.usd as number)",
            "7.5",
        ),
        (
            "rule out:\n  lines -> sum((0 lines.money.usd...2 lines.money.usd) as eur)",
            "12 eur",
        ),
        (
            "rule out:\n  lines -> sum(total -> round 1 lines.money.usd)",
            "22 eur",
        ),
        (
            "rule kept:\n  lines -> where(price > 0 eur)\nrule out:\n  kept -> sum((1 lines.money.usd) as eur)",
            "6 eur",
        ),
        (
            "rule out:\n  lines -> sum(caps -> where(> 1 lines.money.usd) -> count)",
            "2",
        ),
        (
            "rule out:\n  0 eur\n  unless (lines -> count) > 1 then lines -> sum((2 lines.money.usd) as eur)",
            "12 eur",
        ),
    ]);
}

#[test]
fn a_use_that_reads_no_field_forces_a_rows_scale_rule() {
    let code = r#"
spec line
data base: number
data money: measure
  -> unit eur: 1
  -> unit usd: eur_per_usd
rule eur_per_usd:
  base / 10

spec probe
uses line
data lines: line list
data total: line.money
rule literal:
  lines -> sum((1 lines.money.usd) as eur)
rule out:
  lines -> sum(total as lines.money.usd as number)
"#;
    let answer = evaluate(
        &load_ok(code),
        "probe",
        data! {"total": "10 eur", "lines": [{"base": 20}, {"base": 50}]},
    );
    assert_eq!(value(&answer, "literal"), "7 eur");
    assert_eq!(value(&answer, "out"), "7");
}

/// A row spec reached through its own `uses` sizes its unit in each row too.
#[test]
fn a_unit_the_rows_import_takes_each_rows_scale() {
    let spec = |rule: &str| {
        format!(
            r#"
spec exchange
data eur_per_usd: number
data money: measure
  -> unit eur: 1
  -> unit usd: eur_per_usd

spec line
uses exchange
data price: exchange.money

spec probe
uses line
data lines: line list
{rule}
"#
        )
    };
    assert_eq!(
        evaluate_out(
            &spec("rule out:\n  lines -> sum(price + 1 lines.exchange.usd)"),
            data! {"lines": [
                {"price": "10 usd", "exchange.eur_per_usd": 2},
                {"price": "10 usd", "exchange.eur_per_usd": 4}
            ]},
        ),
        "66 eur"
    );
    assert_eq!(
        rejected(&spec(
            "rule out:\n  (1 lines.exchange.usd) as line.exchange.eur"
        )),
        ("(1 lines.exchange.usd)".into(), NO_ROW.into())
    );
}

/// A global's data sizes the unit alike in every row: a conversion into it is not
/// checked, a value written in it still stands in a row.
#[test]
fn a_unit_a_global_sizes() {
    let spec = |rule: &str| {
        format!(
            r#"
global spec rates
data eur_per_usd: number

spec line
uses rates
data money: measure
  -> unit eur: 1
  -> unit usd: rates.eur_per_usd
data price: money

spec probe
uses line
data lines: line list
data total: line.money
{rule}
"#
        )
    };
    let results = [
        (
            "rule out:\n  (lines -> sum lines.price) as lines.money.usd",
            "10 usd",
        ),
        (
            "rule out:\n  lines -> sum((1 lines.money.usd) as line.money.eur)",
            "3 eur",
        ),
        (
            "rule out:\n  lines -> sum(total as lines.money.usd as number)",
            "4",
        ),
    ]
    .into_iter()
    .map(|(rule, expected)| {
        let data = data! {
            "rates.eur_per_usd": 3,
            "total": "12 eur",
            "lines": [{"price": "10 usd"}]
        };
        (rule, evaluate_out(&spec(rule), data), expected)
    })
    .collect();
    assert_all(results);
    assert_eq!(
        rejected(&spec("rule out:\n  (1 lines.money.usd) as line.money.eur")),
        ("(1 lines.money.usd)".into(), NO_ROW.into())
    );
}

/// A unit with one size in every row needs no row.
#[test]
fn a_fixed_unit_of_the_rows_stands_anywhere() {
    let spec = |uses: &str, rule: &str| {
        format!(
            "spec line
data eur_per_usd: number
data money: measure
  -> unit eur: 1
  -> unit cent: 0.01
  -> unit usd: eur_per_usd
data price: money
spec probe
{uses}
data lines: line list
{rule}"
        )
    };
    let lines = || data! {"lines": [{"price": "3 eur"}, {"price": "4 eur"}]};
    for (rule, expected) in [
        (
            "rule out: (lines -> sum price) as lines.money.cent",
            "700 cent",
        ),
        (
            "rule out: 5 lines.money.eur + (lines -> sum price)",
            "12 eur",
        ),
        (
            "data fee: 5 lines.money.cent
rule out: fee",
            "5 cent",
        ),
        (
            "rule out: (lines -> sum price) > 5 lines.money.cent",
            "true",
        ),
    ] {
        assert_eq!(
            evaluate_out(&spec("uses line", rule), lines()),
            expected,
            "{rule}"
        );
    }
    assert_eq!(
        rejected(&spec("", "rule out: 5 lines.money.cent")),
        (
            "5 lines.money.cent".into(),
            "unit `cent` of `lines` needs an instance here: add `uses line` and name the unit through it".into()
        )
    );
}
