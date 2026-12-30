//! Evaluation data patches single rows of a value list with dotted keys (`fares.2`),
//! under the rules of dotted cells of instance lists. No such key is ignored.

use crate::lists::*;
use lemma_engine::data;

const SPEC: &str = r#"
spec stop
data fee: number

spec trip
uses stop
data halts: stop list
  -> add fee: 1
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data name: text
data stops: text list
  -> add "Utrecht", "Gouda"
data prices: money list
  -> add 1 eur, 2 gbp

spec fares_probe
uses trip
uses return_trip: trip
uses sealed_trip: trip
  -> with stops: stops
data stops: text list -> add "Delft"
data fares: number list -> add 10, 20, 30
data small: number
  -> maximum 100
data capped: small list
  -> add 1, 2
data unfilled: number list
data legs: trip list
  -> add name: "first"
  -> add sealed_trip
rule total:
  fares -> sum
rule count_fares:
  fares -> count
rule capped_total:
  capped -> sum
rule unfilled_total:
  unfilled -> sum
rule first_leg:
  (legs -> first).stops
rule last_leg:
  (legs -> last).stops
rule outward:
  trip.stops
rule inward:
  return_trip.stops
rule sealed:
  sealed_trip.stops
rule price_total:
  trip.prices -> sum
"#;

fn answer(data: Data) -> Answer {
    evaluate(&load_ok(SPEC), "fares_probe", data)
}

fn assert_rule(data: Data, rule: &str, expected: &str) {
    assert_eq!(value(&answer(data), rule), expected);
}

fn assert_texts(data: Data, rule: &str, expected: [&str; 2]) {
    let answer = answer(data);
    for (index, text) in expected.into_iter().enumerate() {
        let row = answer
            .get(&format!("{rule}.{}", index + 1))
            .unwrap_or_else(|| panic!("{rule} row {}", index + 1));
        assert_eq!(row.format(), Some(text), "{rule} row {}", index + 1);
    }
    assert!(answer.get(&format!("{rule}.3")).is_none(), "{rule} row 3");
}

fn assert_request_error(data: Data, expected: &str) {
    let error = evaluate_err(&load_ok(SPEC), "fares_probe", data);
    assert_eq!(error.to_string(), expected);
}

fn numbers<const N: usize>(values: [i64; N]) -> InputValue {
    InputValue::from(values)
}

#[test]
fn a_dotted_key_replaces_one_row() {
    assert_rule(data! {"fares.2": 5}, "total", "45");
    assert_rule(data! {"FARES.2": 5}, "total", "45");
    assert_rule(data! {"fares.1": 1, "fares.3": 3}, "total", "24");
    assert_rule(data! {"fares.2": 5}, "count_fares", "3");
    assert_rule(data! {}, "total", "60");
}

#[test]
fn a_dotted_key_replaces_one_row_of_a_list_in_an_instance_or_row() {
    let outward = || data! {"trip.stops.2": "Zeist"};
    assert_texts(outward(), "outward", ["Utrecht", "Zeist"]);
    assert_texts(outward(), "inward", ["Utrecht", "Gouda"]);
    assert_texts(
        data! {"return_trip.stops.1": "Zeist"},
        "inward",
        ["Zeist", "Gouda"],
    );
    assert_texts(
        data! {"legs.1.stops.1": "Zeist"},
        "first_leg",
        ["Zeist", "Gouda"],
    );
    assert_texts(
        data! {"legs": [{"name": "only", "stops.2": "Zeist"}]},
        "last_leg",
        ["Utrecht", "Zeist"],
    );
}

#[test]
fn a_replaced_row_in_a_unit_with_a_rate_takes_the_rate() {
    assert_rule(
        data! {"trip.rate": 3, "trip.prices.1": "5 gbp"},
        "price_total",
        "21 eur",
    );
    let gbp = |amount: i64| InputValue::Amount(amount.into(), "gbp".into());
    assert_rule(
        data! {"trip.rate": 3, "trip.prices": InputValue::List(vec![gbp(5), gbp(2)])},
        "price_total",
        "21 eur",
    );
}

#[test]
fn a_bad_value_vetoes_the_list() {
    for (data, path) in [
        (data! {"fares.2": "many"}, "fares.2"),
        (data! {"fares.1": "many", "fares.2": 5}, "fares.1"),
    ] {
        let answer = answer(data);
        assert_requirement(&answer, "total", Requirement::Shape);
        assert_eq!(answer["total"].violations()[0].path, path);
    }
    let answer = answer(data! {"capped.2": 101});
    assert_requirement(&answer, "capped_total", Requirement::Maximum);
    assert_eq!(answer["capped_total"].violations()[0].path, "capped");
}

#[test]
fn a_key_naming_no_row_is_a_request_error() {
    for key in [
        "fares.0",
        "fares.4",
        "fares.last",
        "fares.2.amount",
        "unfilled.1",
        "trip.stops.3",
    ] {
        assert_request_error(
            data([(key, 5.into())]),
            &format!("Unknown input path '{key}'."),
        );
    }
}

#[test]
fn a_bound_list_takes_no_rows() {
    assert_request_error(
        data! {"sealed_trip.stops.1": "Zeist"},
        "Unknown input path 'sealed_trip.stops.1'.",
    );
}

#[test]
fn the_whole_list_and_a_dotted_key_are_a_request_error() {
    let texts = || InputValue::from(["a"]);
    assert_request_error(
        data! {"fares": numbers([1]), "fares.1": 5},
        "The request could not be processed.",
    );
    assert_request_error(
        data! {"fares.1": 5, "fares": numbers([1])},
        "The request could not be processed.",
    );
    assert_request_error(
        data! {"trip.stops": texts(), "trip.stops.1": "b"},
        "The request could not be processed.",
    );
    assert_request_error(
        data! {"legs": InputValue::Rows(Vec::new()), "legs.1.stops.1": "b"},
        "The request has no row 'legs.1'. Supply the list with all of its rows.",
    );
    assert_request_error(
        data! {"legs": [{"name": "only", "stops": texts(), "stops.1": "b"}]},
        "The request could not be processed.",
    );
    assert_request_error(
        data! {"legs": [{"name": "only", "halts": [{"fee": 2}], "halts.1.fee": 9}]},
        "Duplicate input key at index 4.",
    );
}

#[test]
fn two_keys_for_one_row_are_a_request_error() {
    assert_request_error(
        data! {"fares.1": 5, "fares.01": 6},
        "Duplicate input key at index 1.",
    );
}
