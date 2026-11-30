//! Evaluation data patches single rows of a value list with dotted keys (`fares.2`),
//! under the rules of dotted cells of instance lists. No such key is ignored.

use lemma::{parse_evaluate_data_object, DateTimeValue, Engine, Response, SourceType};
use serde_json::json;

const SPEC: &str = r#"
spec stop
data fee: number

spec trip
uses stop
data halts: stop list
  -> with fee: 1
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data name: text
data stops: text list
  -> with "Utrecht", "Gouda"
data prices: money list
  -> with 1 eur, 2 gbp

spec fares_probe
uses trip
uses return_trip: trip
uses sealed_trip: trip
  -> with stops: stops
data stops: text list -> with "Delft"
data fares: number list -> with 10, 20, 30
data small: number
  -> maximum 100
data capped: small list
  -> with 1, 2
data unfilled: number list
data legs: trip list
  -> with name: "first"
  -> with sealed_trip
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

fn engine() -> Engine {
    let mut engine = Engine::new();
    engine
        .load([(SourceType::Volatile, SPEC.to_string())])
        .unwrap_or_else(|errors| panic!("{:?}", errors.errors));
    engine
}

fn evaluate(data: serde_json::Value) -> Result<Response, lemma::Error> {
    let values = parse_evaluate_data_object(Some(data)).expect("request data");
    engine().evaluate(
        None,
        "fares_probe",
        Some(&DateTimeValue::now()),
        values,
        None,
        false,
    )
}

fn assert_rule(data: serde_json::Value, rule: &str, expected: &str) {
    let response = evaluate(data.clone()).expect("evaluate");
    let result = &response.results[rule];
    assert_eq!(
        result.result().or(result.veto_reason.as_deref()),
        Some(expected),
        "{rule} given {data}"
    );
}

fn assert_request_error(data: serde_json::Value, expected: &str) {
    let error = evaluate(data.clone()).expect_err("request error");
    assert_eq!(error.message(), expected, "given {data}");
}

#[test]
fn a_dotted_key_replaces_one_row() {
    assert_rule(json!({"fares.2": "5"}), "total", "45");
    assert_rule(json!({"FARES.2": "5"}), "total", "45");
    assert_rule(json!({"fares.1": "1", "fares.3": "3"}), "total", "24");
    assert_rule(json!({"fares.2": "5"}), "count_fares", "3");
    assert_rule(json!({"fares.2": null}), "total", "60");
}

#[test]
fn a_dotted_key_replaces_one_row_of_a_list_in_an_instance_or_row() {
    assert_rule(
        json!({"trip.stops.2": "Zeist"}),
        "outward",
        "Utrecht, Zeist",
    );
    assert_rule(json!({"trip.stops.2": "Zeist"}), "inward", "Utrecht, Gouda");
    assert_rule(
        json!({"return_trip.stops.1": "Zeist"}),
        "inward",
        "Zeist, Gouda",
    );
    assert_rule(
        json!({"legs.1.stops.1": "Zeist"}),
        "first_leg",
        "Zeist, Gouda",
    );
    assert_rule(
        json!({"legs": [{"name": "only", "stops.2": "Zeist"}]}),
        "last_leg",
        "Utrecht, Zeist",
    );
}

#[test]
fn a_replaced_row_in_a_unit_with_a_rate_takes_the_rate() {
    assert_rule(
        json!({"trip.rate": "3", "trip.prices.1": "5 gbp"}),
        "price_total",
        "21 eur",
    );
    assert_rule(
        json!({"trip.rate": "3", "trip.prices": ["5 gbp", "2 gbp"]}),
        "price_total",
        "21 eur",
    );
}

#[test]
fn a_bad_value_vetoes_the_list() {
    assert_rule(
        json!({"fares.2": "many"}),
        "total",
        "Data fares.2 [number]: Invalid number: 'many'",
    );
    assert_rule(
        json!({"fares.1": "many", "fares.2": "5"}),
        "total",
        "Data fares.1 [number]: Invalid number: 'many'",
    );
    let response = evaluate(json!({"capped.2": "101"})).expect("evaluate");
    let result = &response.results["capped_total"];
    assert!(result.vetoed, "{:?}", result.result());
    assert!(
        result
            .veto_reason
            .as_deref()
            .is_some_and(|reason| reason.contains("above the maximum")),
        "{:?}",
        result.veto_reason
    );
}

#[test]
fn a_key_naming_no_row_is_a_request_error() {
    for (key, list) in [
        ("fares.0", "fares"),
        ("fares.4", "fares"),
        ("fares.last", "fares"),
        ("fares.2.amount", "fares"),
        ("unfilled.1", "unfilled"),
        ("trip.stops.3", "trip.stops"),
        ("legs.2.stops.2", "legs.2.stops"),
    ] {
        let data = serde_json::Value::Object([(key.to_string(), json!("5"))].into_iter().collect());
        if key == "legs.2.stops.2" {
            // The row copies a bound instance: sealed, like any field a row holds.
            assert_request_error(
                data,
                "data 'legs.2.stops.2' is sealed by `uses -> with` and cannot be supplied at evaluate",
            );
            continue;
        }
        assert_request_error(data, &format!("data '{key}' names no data of '{list}'"));
    }
}

#[test]
fn a_bound_list_takes_no_rows() {
    assert_request_error(
        json!({"sealed_trip.stops.1": "Zeist"}),
        "data 'sealed_trip.stops.1' is sealed by `uses -> with` and cannot be supplied at evaluate",
    );
}

#[test]
fn the_whole_list_and_a_dotted_key_are_a_request_error() {
    assert_request_error(
        json!({"fares": ["1"], "fares.1": "5"}),
        "data 'fares': cannot supply both the whole list and dotted row keys such as 'fares.1'",
    );
    assert_request_error(
        json!({"fares.1": "5", "fares": ["1"]}),
        "data 'fares': cannot supply both the whole list and dotted row keys such as 'fares.1'",
    );
    assert_request_error(
        json!({"trip.stops": ["a"], "trip.stops.1": "b"}),
        "data 'trip.stops': cannot supply both the whole list and dotted row keys such as 'trip.stops.1'",
    );
    assert_request_error(
        json!({"legs": [], "legs.1.stops.1": "b"}),
        "data 'legs': cannot supply both the whole list and dotted row keys such as 'legs.1.stops.1'",
    );
    assert_request_error(
        json!({"legs": [{"name": "only", "stops": ["a"], "stops.1": "b"}]}),
        "data 'stops': cannot supply both the whole list and dotted row keys such as 'stops.1'",
    );
    assert_request_error(
        json!({"legs": [{"name": "only", "halts": [{"fee": "2"}], "halts.1.fee": "9"}]}),
        "data 'halts': cannot supply both the whole list and dotted row keys such as 'halts.1.fee'",
    );
}

#[test]
fn two_keys_for_one_row_are_a_request_error() {
    assert_request_error(
        json!({"fares.1": "5", "fares.01": "6"}),
        "data 'fares.01' supplies a row another key supplies",
    );
}
