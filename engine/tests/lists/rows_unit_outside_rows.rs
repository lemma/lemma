//! A unit of a list's rows whose scale is data of a row (`lines.money.usd`) has a size
//! only in a row of the list. A use that names no single row is a planning error, and
//! in the argument of a command over the list it takes each row's scale.

use lemma::{parse_evaluate_data_object, DateTimeValue, Engine, Response, SourceType};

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

fn planning_errors(rule: &str) -> Vec<String> {
    let mut engine = Engine::new();
    engine
        .load([(SourceType::Volatile, source(rule))])
        .expect_err(rule)
        .errors
        .iter()
        .map(|error| error.message().to_string())
        .collect()
}

fn assert_planning_error(rules: &[&str], expected: &str) {
    for rule in rules {
        let errors = planning_errors(rule);
        assert!(
            errors.iter().any(|error| error == expected),
            "{rule}: {errors:?}"
        );
    }
}

fn evaluate(code: String, json: &str) -> Response {
    let mut engine = Engine::new();
    engine
        .load([(SourceType::Volatile, code.clone())])
        .unwrap_or_else(|errors| panic!("{code}: {:?}", errors.errors));
    let values = parse_evaluate_data_object(Some(
        serde_json::from_str(json).expect("request data is JSON"),
    ))
    .expect("request data");
    let now = DateTimeValue::now();
    let plain = engine
        .evaluate(None, "probe", Some(&now), values.clone(), None, false)
        .expect("evaluation must succeed");
    let explained = engine
        .evaluate(None, "probe", Some(&now), values, None, true)
        .expect("explained evaluation must succeed");
    assert_eq!(
        plain.results["out"].result(),
        explained.results["out"].result()
    );
    plain
}

fn assert_results(cases: &[(&str, &str)]) {
    for (rule, expected) in cases {
        let response = evaluate(source(rule), TWO_ROWS);
        assert_eq!(response.results["out"].result(), Some(*expected), "{rule}");
    }
}

const TWO_ROWS: &str = r#"{"line.eur_per_usd":"3","total":"10 eur","lines":[{"price":"10 usd","eur_per_usd":"2"},{"price":"10 usd","eur_per_usd":"4"}],"parcels":[]}"#;

const NAMES_NO_ROW: &str = "Unit 'lines.money.usd' is the unit of the rows of `lines`, and this names no row of `lines`. Write `line.money.usd` for the unit of an instance. A value in the unit of a row is written in the argument of a command over `lines`, for example `lines -> where(<field> > 1 lines.money.usd)`.";

const FROM_A_ROW: &str = "Write `as line.money.usd` for the unit of an instance. Or convert a value read from one row, for example `(lines -> first).<field> as lines.money.usd`, or convert in the argument of a command over `lines`. A `sum`, `min` or `max` over rows, `abs` or rounding of a value, and a value combined from different rows or with a value of no row name no single row.";

fn converts_no_row_value() -> String {
    format!("Unit 'lines.money.usd' is the unit of the rows of `lines`, and the value converted `as lines.money.usd` names no single row of `lines` to take its size from. {FROM_A_ROW}")
}

fn counts_no_row_value() -> String {
    format!("Unit 'lines.money.usd' is the unit of the rows of `lines`, and `as number` counts in it a value that names no single row of `lines` to take its size from. {FROM_A_ROW}")
}

#[test]
fn literal_outside_the_rows_is_a_planning_error() {
    assert_planning_error(
        &[
            "rule out:\n  (1 lines.money.usd) as eur",
            "rule out:\n  1 lines.money.usd",
            "rule out:\n  total > 1 lines.money.usd",
            "rule out:\n  (lines -> first).price + 1 lines.money.usd",
            "rule out:\n  total\n  unless total > 1 lines.money.usd then total",
            "rule out:\n  1 lines.money.usd...5 lines.money.usd",
            "rule out:\n  total in 1 lines.money.usd...5 lines.money.usd",
            "rule out:\n  total -> round 1 lines.money.usd",
            "rule out:\n  abs (1 lines.money.usd)",
            "rule out:\n  caps -> where(> 1 lines.money.usd) -> count",
            "rule out:\n  caps -> with 1 lines.money.usd -> sum",
            "rule out:\n  lines -> with price: 5 lines.money.usd, eur_per_usd: 2 -> count",
            "rule out:\n  (lines -> find((1 lines.money.usd) as eur as number)).price",
            "rule out:\n  parcels -> where((1 lines.money.usd) > total) -> count",
            "data fee: 5 lines.money.usd\nrule out:\n  fee",
            "data fee: 5 lines.money.usd\nrule out:\n  total",
        ],
        NAMES_NO_ROW,
    );
}

#[test]
fn conversion_of_a_value_that_names_no_row_is_a_planning_error() {
    assert_planning_error(
        &[
            "rule out:\n  total as lines.money.usd",
            "rule out:\n  (1 line.money.usd) as lines.money.usd",
            "rule out:\n  5 as lines.money.usd",
            "rule doubled:\n  total * 2\nrule out:\n  doubled as lines.money.usd",
            "rule out:\n  ((lines -> count) * total) as lines.money.usd",
            "rule out:\n  (lines -> max lines.price) as lines.money.usd",
            "rule out:\n  (lines -> sum lines.price) as lines.money.usd",
            "rule out:\n  (lines -> min lines.price) as lines.money.usd",
            "rule out:\n  (lines -> avg lines.price) as lines.money.usd",
            "rule highest:\n  lines -> max lines.price\nrule out:\n  highest as lines.money.usd",
            "rule out:\n  (lines -> sum lines.price) as lines.money.usd > total",
            "rule out:\n  total\n  unless (lines -> count) > 1 then (lines -> sum lines.price) as lines.money.usd",
            "rule out:\n  (lines -> sum(total)) as lines.money.usd",
            "rule out:\n  parcels -> sum(total as lines.money.usd as number)",
        ],
        &converts_no_row_value(),
    );
}

/// `as number` counts in the unit of the converted value's type, here the rows'.
#[test]
fn counting_a_value_that_names_no_row_is_a_planning_error() {
    assert_planning_error(
        &[
            "rule out:\n  ((lines -> first).price + (lines -> last).price) as lines.money.usd as number",
            "rule out:\n  ((lines -> first).price + 1 line.money.eur) as lines.money.usd as number",
            "rule out:\n  ((lines -> first).price + total) as lines.money.usd as number",
            "rule out:\n  abs((lines -> first).price) as lines.money.usd as number",
            "rule out:\n  abs((lines -> first).price as lines.money.usd) as number",
            "rule out:\n  ((lines -> first).price -> round 1 eur) as lines.money.eur as lines.money.usd as number",
            "rule out:\n  (caps -> first) as lines.money.usd as number",
            "rule price:\n  (lines -> first).price\n  unless (lines -> count) > 1 then total\nrule out:\n  price as lines.money.usd as number",
            "rule counted:\n  total as lines.money.usd as number\nrule out:\n  lines -> sum(counted)",
        ],
        &counts_no_row_value(),
    );
}

#[test]
fn data_typed_by_the_rows_is_a_planning_error() {
    for (rule, name) in [
        (
            "data fees: lines.money list\nrule out:\n  fees -> sum",
            "money",
        ),
        ("data fee: lines.money\nrule out:\n  fee", "money"),
        (
            "data fees: lines.price list\nrule out:\n  fees -> sum",
            "price",
        ),
    ] {
        let expected = format!(
            "'lines' is not a `uses` import alias in this spec: it is a list, and unit 'usd' of `lines.{name}` is the unit of its rows, which a value declared here belongs to none of"
        );
        assert_planning_error(&[rule], &expected);
    }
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
    let response = evaluate(
        code.to_string(),
        r#"{"total":"10 eur","lines":[{"base":"20"},{"base":"50"}]}"#,
    );
    assert_eq!(response.results["literal"].result(), Some("7 eur"));
    assert_eq!(response.results["out"].result(), Some("7"));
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
    let response = evaluate(
        spec("rule out:\n  lines -> sum(price + 1 lines.exchange.usd)"),
        r#"{"lines":[{"price":"10 usd","exchange.eur_per_usd":"2"},{"price":"10 usd","exchange.eur_per_usd":"4"}]}"#,
    );
    assert_eq!(response.results["out"].result(), Some("66 eur"));
    let mut engine = Engine::new();
    let errors = engine
        .load([(
            SourceType::Volatile,
            spec("rule out:\n  (1 lines.exchange.usd) as line.exchange.eur"),
        )])
        .expect_err("a literal outside the rows names no row");
    assert!(
        errors.errors.iter().any(|error| error
            .message()
            .starts_with("Unit 'lines.exchange.usd' is the unit of the rows of `lines`, and this names no row of `lines`.")),
        "{:?}",
        errors.errors
    );
}

/// A global's data sizes the unit alike in every row: a conversion into it is not
/// checked, a value written in it still stands in a row.
#[test]
fn a_unit_a_global_sizes() {
    let spec = |rule: &str| {
        format!(
            r#"
spec rates
data eur_per_usd: number

spec line
uses global rates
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
    let json = r#"{"global.rates.eur_per_usd":"3","total":"12 eur","lines":[{"price":"10 usd"}]}"#;
    for (rule, expected) in [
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
    ] {
        let response = evaluate(spec(rule), json);
        assert_eq!(response.results["out"].result(), Some(expected), "{rule}");
    }
    let mut engine = Engine::new();
    engine
        .load([(
            SourceType::Volatile,
            spec("rule out:\n  (1 lines.money.usd) as line.money.eur"),
        )])
        .expect_err("a literal outside the rows names no row");
}
