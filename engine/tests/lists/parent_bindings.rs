//! A parent dictates what its child reads: the `-> with` of `uses x` holds for the rows
//! of `x list` too, for rows evaluation data supplies as for rows written in the spec.

use crate::document::assert_contains;
use crate::lists::{
    assert_instance, assert_requirement, assert_sealed, evaluate, evaluate_err, load_err, load_ok,
    load_planning_err, value, Data, Engine, Requirement,
};
use lemma_engine::data;
use serde_json::Value as Json;

const LINE: &str = r#"
spec line
data vat_rate: number
data price: number
rule net: price * 2
rule gross: price * vat_rate
"#;

fn with_line(spec: &str) -> Engine {
    load_ok(format!("{LINE}\n{spec}"))
}

fn prices(prices: &[&str]) -> Vec<Data> {
    prices.iter().map(|price| data! {"price": *price}).collect()
}

fn input_schema(engine: &Engine, spec: &str) -> Json {
    engine
        .plan(spec)
        .expect("plan")
        .input_schema("2026-10-05")
        .expect("schema")
}

const ORDER: &str = r#"
spec order
uses line
  -> with vat_rate: vat_rate
data vat_rate: number
data lines: line list
rule total: lines -> sum lines.gross
rule net_total: lines -> sum lines.net
rule line_count: lines -> count
rule first_gross: (lines -> first).gross
rule first_rate: (lines -> first).vat_rate
"#;

#[test]
fn rows_read_data_of_their_parent() {
    let engine = with_line(ORDER);
    let response = evaluate(
        &engine,
        "order",
        data! {"vat_rate": "3", "lines": prices(&["10", "20"])},
    );
    assert_eq!(value(&response, "total"), "90");
    assert_eq!(value(&response, "first_gross"), "30");
    assert_eq!(value(&response, "first_rate"), "3");
}

#[test]
fn rows_read_a_rule_of_their_parent() {
    let engine = with_line(
        r#"
spec order
uses line
  -> with vat_rate: doubled
data rate: number
data lines: line list
rule doubled: rate * 2
rule total: lines -> sum lines.gross
"#,
    );
    let response = evaluate(
        &engine,
        "order",
        data! {"rate": "3", "lines": prices(&["10", "20"])},
    );
    assert_eq!(value(&response, "total"), "180");
}

#[test]
fn rows_read_a_literal_of_their_parent() {
    let engine = with_line(
        r#"
spec order
uses line
  -> with vat_rate: 5
data lines: line list
rule total: lines -> sum lines.gross
"#,
    );
    let response = evaluate(&engine, "order", data! {"lines": prices(&["10", "20"])});
    assert_eq!(value(&response, "total"), "150");
}

#[test]
fn a_row_cannot_supply_what_its_parent_dictates() {
    let engine = with_line(ORDER);
    let error = evaluate_err(
        &engine,
        "order",
        data! {"vat_rate": "3", "lines": [{"price": "10", "vat_rate": "4"}]},
    );
    assert_contains(&error.to_string(), "vat_rate");
    assert_sealed(&error, "lines.1.vat_rate");
}

#[test]
fn the_binding_replaces_a_default_of_the_row_spec() {
    let engine = load_ok(
        r#"
spec line
data vat_rate: 100
data price: number
rule gross: price * vat_rate

spec order
uses line
  -> with vat_rate: 2
data lines: line list
rule total: lines -> sum lines.gross
"#,
    );
    let response = evaluate(&engine, "order", data! {"lines": prices(&["10", "20"])});
    assert_eq!(value(&response, "total"), "60");
}

#[test]
fn the_list_takes_the_bindings_of_the_alias_it_names() {
    let engine = with_line(
        r#"
spec order
uses low: line
  -> with vat_rate: 2
uses high: line
  -> with vat_rate: 10
data cheap: low list
data dear: high list
rule low_total: cheap -> sum cheap.gross
rule high_total: dear -> sum dear.gross
"#,
    );
    let response = evaluate(
        &engine,
        "order",
        data! {"cheap": prices(&["1"]), "dear": prices(&["1"])},
    );
    assert_eq!(value(&response, "low_total"), "2");
    assert_eq!(value(&response, "high_total"), "10");
}

#[test]
fn rows_written_in_the_spec_read_their_parent() {
    let engine = with_line(
        r#"
spec order
uses line
  -> with vat_rate: vat_rate
data vat_rate: number
data lines: line list
  -> with price: 10
  -> with price: 20
rule total: lines -> sum lines.gross
"#,
    );
    let response = evaluate(&engine, "order", data! {"vat_rate": "3"});
    assert_eq!(value(&response, "total"), "90");
    let response = evaluate(
        &engine,
        "order",
        data! {"vat_rate": "3", "lines": prices(&["1"])},
    );
    assert_eq!(value(&response, "total"), "3");
    let error = evaluate_err(
        &engine,
        "order",
        data! {"vat_rate": "3", "lines.1.vat_rate": "4"},
    );
    assert_sealed(&error, "lines.1.vat_rate");
}

#[test]
fn a_written_row_cannot_set_what_its_parent_dictates() {
    let error = load_planning_err(&format!(
        "{LINE}\n{}",
        r#"
spec order
uses line
  -> with vat_rate: 3
data lines: line list
  -> with price: 10, vat_rate: 4
rule total: lines -> sum lines.gross
"#
    ));
    assert_eq!(
        error,
        "source-1.lemma:189..200: expected an open row field vat_rate"
    );
}

#[test]
fn a_key_field_cannot_be_dictated() {
    let error = load_planning_err(&format!(
        "{LINE}\n{}",
        r#"
spec order
uses line
  -> with vat_rate: 3
data lines: line list
  -> key vat_rate
rule total: lines -> sum lines.gross
"#
    ));
    assert_eq!(
        error,
        "source-1.lemma:129..145: a template cannot bind a key field: the rows of a list differ in their key"
    );
}

#[test]
fn only_what_is_read_needs_the_parent() {
    let engine = with_line(ORDER);
    let response = evaluate(&engine, "order", data! {"lines": prices(&["10", "20"])});
    assert_eq!(response["total"].open().paths(), ["vat_rate"]);
    assert_eq!(response["first_gross"].open().paths(), ["vat_rate"]);
    assert_eq!(value(&response, "net_total"), "60");
    assert_eq!(value(&response, "line_count"), "2");
}

#[test]
fn an_empty_list_needs_nothing_of_its_parent() {
    let engine = with_line(ORDER);
    let response = evaluate(&engine, "order", data! {"lines": []});
    assert_eq!(value(&response, "total"), "0");
}

#[test]
fn missing_data_of_a_row_and_of_its_parent() {
    let engine = with_line(
        r#"
spec order
uses line
  -> with vat_rate: vat_rate
data vat_rate: number
data lines: line list
rule total: lines -> sum(lines.vat_rate * lines.price)
"#,
    );
    let response = evaluate(&engine, "order", data! {"lines": [{}]});
    assert_eq!(
        response["total"].open().paths(),
        ["vat_rate", "lines.1.price"]
    );
}

#[test]
fn a_veto_of_the_parent_vetoes_the_rows_that_read_it() {
    let engine = with_line(
        r#"
spec order
uses line
  -> with vat_rate: checked
data rate: number
data lines: line list
rule checked: rate
  unless rate > 10 then veto "rate too high"
rule total: lines -> sum lines.gross
rule net_total: lines -> sum lines.net
"#,
    );
    let response = evaluate(
        &engine,
        "order",
        data! {"rate": "11", "lines": prices(&["10"])},
    );
    let vetoes = response["total"].violations();
    assert_eq!(vetoes.len(), 1, "{vetoes:?}");
    assert_eq!(vetoes[0].message.as_deref(), Some("rate too high"));
    assert_eq!(value(&response, "net_total"), "20");
}

#[test]
fn rows_of_rows() {
    let engine = with_line(&format!(
        "{ORDER}\n{}",
        r#"
spec ledger
uses order
  -> with vat_rate: rate
data rate: number
data orders: order list
rule total: orders -> sum orders.total
rule lines_in_all: orders -> sum(orders.lines -> count)
rule first_line: ((orders -> first).lines -> first).gross
"#
    ));
    let response = evaluate(
        &engine,
        "ledger",
        data! {
            "rate": "3",
            "orders": [{"lines": prices(&["10", "20"])}, {"lines": prices(&["100"])}]
        },
    );
    assert_eq!(value(&response, "total"), "390");
    assert_eq!(value(&response, "lines_in_all"), "3");
    assert_eq!(value(&response, "first_line"), "30");
}

#[test]
fn every_row_dictates_to_its_own_rows() {
    let engine = with_line(
        r#"
spec order
uses line
  -> with vat_rate: raised
data surcharge: number
data lines: line list
rule raised: surcharge + 1
rule total: lines -> sum lines.gross

spec ledger
uses order
data orders: order list
rule total: orders -> sum orders.total
"#,
    );
    let response = evaluate(
        &engine,
        "ledger",
        data! {
            "orders": [{"surcharge": "1", "lines": prices(&["10"])}, {"surcharge": "9", "lines": prices(&["10"])}]
        },
    );
    assert_eq!(value(&response, "total"), "120");
}

#[test]
fn rows_of_a_used_spec() {
    let engine = with_line(&format!(
        "{ORDER}\n{}",
        r#"
spec invoice
uses order
  -> with vat_rate: rate
data rate: number
rule total: order.total
rule first_line: order.first_gross
"#
    ));
    let response = evaluate(
        &engine,
        "invoice",
        data! {"rate": "3", "order.lines": prices(&["10", "20"])},
    );
    assert_eq!(value(&response, "total"), "90");
    assert_eq!(value(&response, "first_line"), "30");
}

#[test]
fn rows_of_a_used_spec_in_a_row() {
    let engine = with_line(&format!(
        "{ORDER}\n{}",
        r#"
spec parcel
uses order
  -> with vat_rate: rate
data rate: number
rule total: order.total

spec shipment
uses parcel
  -> with rate: rate
data rate: number
data parcels: parcel list
rule total: parcels -> sum parcels.total
"#
    ));
    let response = evaluate(
        &engine,
        "shipment",
        data! {
            "rate": "3",
            "parcels": [{"order.lines": prices(&["10", "20"])}, {"order.lines": prices(&["100"])}]
        },
    );
    assert_eq!(value(&response, "total"), "390");
}

#[test]
fn a_binding_through_a_nested_uses() {
    let engine = with_line(
        r#"
spec parcel
uses line
data weight: number
rule cost: line.gross * weight

spec shipment
uses parcel
  -> with line.vat_rate: rate
data rate: number
data parcels: parcel list
rule total: parcels -> sum parcels.cost
"#,
    );
    let parcels = |price: &str, weight: &str| vec![data! {"line.price": price, "weight": weight}];
    let response = evaluate(
        &engine,
        "shipment",
        data! {"rate": "3", "parcels": parcels("10", "2")},
    );
    assert_eq!(value(&response, "total"), "60");
    let error = evaluate_err(
        &engine,
        "shipment",
        data! {"rate": "3", "parcels": [{"line.vat_rate": "4"}]},
    );
    assert_sealed(&error, "parcels.1.line.vat_rate");
}

#[test]
fn a_list_dictated_to_rows() {
    let engine = load_ok(
        r#"
spec rate
data percent: number

spec line
uses rate
data rates: rate list
data price: number
rule gross: price * (rates -> sum rates.percent)

spec order
uses rate
uses line
  -> with rates: rates
data rates: rate list
data lines: line list
rule total: lines -> sum lines.gross
"#,
    );
    let response = evaluate(
        &engine,
        "order",
        data! {"rates": [{"percent": "1"}, {"percent": "2"}], "lines": prices(&["10", "20"])},
    );
    assert_eq!(value(&response, "total"), "90");
}

#[test]
fn rows_wired_to_another_list_keep_their_parent() {
    let engine = with_line(
        r#"
spec basket
uses line
data lines: line list
rule total: lines -> sum lines.gross

spec order
uses line
  -> with vat_rate: 3
data lines: line list
uses basket
  -> with lines: lines
rule total: basket.total
"#,
    );
    let response = evaluate(&engine, "order", data! {"lines": prices(&["10", "20"])});
    assert_eq!(value(&response, "total"), "90");
}

#[test]
fn a_spec_dictates_to_its_own_rows() {
    let engine = load_ok(
        r#"
spec part
uses part
  -> with rate: rate
data rate: number
data cost: number
data parts: part list
rule total: cost * rate + (parts -> sum parts.total)
"#,
    );
    let part = |cost: &str, parts: Vec<Data>| {
        data! {"cost": cost, "parts": parts}
    };
    let response = evaluate(
        &engine,
        "part",
        data! {
            "rate": "2",
            "cost": "1",
            "parts": vec![part("10", vec![part("100", vec![])]), part("1000", vec![])]
        },
    );
    assert_eq!(value(&response, "total"), "2222");
    let error = evaluate_err(
        &engine,
        "part",
        data! {"rate": "2", "cost": "1", "parts": [{"cost": "1", "rate": "3"}]},
    );
    assert_sealed(&error, "parts.1.rate");
    let response = evaluate(
        &engine,
        "part",
        data! {"cost": "1", "parts": vec![part("10", vec![])]},
    );
    assert_eq!(response["total"].open().paths(), ["rate"]);
}

#[test]
fn a_spec_dictates_to_its_own_rows_below_another_spec() {
    let engine = load_ok(
        r#"
spec part
uses part
  -> with rate: rate
data rate: number
data cost: number
data parts: part list
rule total: cost * rate + (parts -> sum parts.total)

spec machine
uses part
  -> with rate: rate
data rate: number
data parts: part list
rule total: (parts -> sum parts.total) + part.total
"#,
    );
    let part = |cost: &str, parts: Vec<Data>| {
        data! {"cost": cost, "parts": parts}
    };
    let response = evaluate(
        &engine,
        "machine",
        data! {
            "rate": "2",
            "parts": vec![part("10", vec![part("100", vec![part("5", vec![])])])],
            "part.cost": "1",
            "part.parts": vec![part("1000", vec![])]
        },
    );
    assert_eq!(value(&response, "total"), "2232");
}

#[test]
fn a_spec_using_itself_is_only_for_its_own_rows() {
    let error = load_planning_err(
        r#"
spec part
uses part
  -> with rate: 2
data rate: number
rule total: part.rate
"#,
    );
    assert_contains(&error, "cannot reference itself");
    let error = load_planning_err(
        r#"
spec part
uses part
data rate: number
rule total: rate
"#,
    );
    assert_contains(&error, "cannot reference itself");
}

#[test]
fn rows_that_feed_what_their_parent_dictates_are_a_cycle() {
    let error = load_planning_err(&format!(
        "{LINE}\n{}",
        r#"
spec order
uses line
  -> with vat_rate: total
data lines: line list
rule total: lines -> sum lines.gross
"#
    ));
    assert_contains(&error, "Circular dependency");
}

#[test]
fn a_rule_that_reads_the_rows_cannot_dictate_to_them() {
    let error = load_planning_err(&format!(
        "{LINE}\n{}",
        r#"
spec order
uses line
  -> with vat_rate: net_total
data lines: line list
rule net_total: lines -> sum lines.net
rule total: lines -> sum lines.gross
"#
    ));
    assert_contains(&error, "Circular dependency (rules: net_total)");
}

#[test]
fn show_asks_the_parent_and_not_the_rows() {
    let engine = with_line(ORDER);
    let document = input_schema(&engine, "order");
    let rows = document["properties"]["lines"]["items"]["$ref"]
        .as_str()
        .expect("rows of `lines` have a schema")
        .trim_start_matches("#/$defs/")
        .to_string();
    let fields: Vec<&String> = document["$defs"][&rows]["properties"]
        .as_object()
        .expect("row fields")
        .keys()
        .collect();
    assert_eq!(fields, ["price"]);
    let needed = |name: &str| -> Vec<String> {
        document["properties"][name]["x-lemma-needed-by-rules"]
            .as_array()
            .expect("needed by rules")
            .iter()
            .map(|rule| rule.as_str().expect("rule name").to_string())
            .collect()
    };
    assert_eq!(needed("vat_rate"), ["first_gross", "first_rate", "total"]);
}

#[test]
fn rows_of_the_same_spec_without_a_parent_binding_keep_their_schema() {
    let engine = with_line(
        r#"
spec order
uses bound: line
  -> with vat_rate: 3
uses free: line
data bound_lines: bound list
data free_lines: free list
rule total: (bound_lines -> sum bound_lines.gross) + (free_lines -> sum free_lines.gross)
"#,
    );
    let document = input_schema(&engine, "order");
    let fields = |name: &str| -> Vec<String> {
        let rows = document["properties"][name]["items"]["$ref"]
            .as_str()
            .expect("rows have a schema")
            .trim_start_matches("#/$defs/")
            .to_string();
        document["$defs"][&rows]["properties"]
            .as_object()
            .expect("row fields")
            .keys()
            .cloned()
            .collect()
    };
    assert_eq!(fields("bound_lines"), ["price"]);
    assert_eq!(fields("free_lines"), ["vat_rate", "price"]);
}

#[test]
fn explanations_read_the_parent() {
    let engine = with_line(ORDER);
    let response = evaluate(
        &engine,
        "order",
        data! {"vat_rate": "3", "lines": prices(&["10", "20"])},
    );
    assert_eq!(value(&response, "total"), "90");
    let text = response["total"].explain().to_string();
    assert!(
        text.lines().any(|line| line.ends_with("vat_rate: 3")),
        "{text}"
    );
}

#[test]
fn own_rows_get_a_rule_of_the_row_above() {
    let engine = load_ok(
        r#"
spec folder
uses folder
  -> with depth: next_depth
data depth: number
data folders: folder list
rule next_depth: depth + 1
rule deepest: depth
  unless folders -> count > 0 then folders -> max folders.deepest
"#,
    );
    let folder = |folders: Vec<Data>| data! {"folders": folders};
    let response = evaluate(
        &engine,
        "folder",
        data! {
            "depth": "1",
            "folders": vec![folder(vec![]), folder(vec![folder(vec![folder(vec![])]), folder(vec![])])]
        },
    );
    assert_eq!(value(&response, "deepest"), "4");
}

#[test]
fn own_rows_that_feed_what_they_are_given_are_a_cycle() {
    let error = load_planning_err(
        r#"
spec folder
uses folder
  -> with quota: used
data quota: number
data folders: folder list
rule used: quota + (folders -> sum folders.used)
"#,
    );
    assert_contains(&error, "Circular dependency");
}

#[test]
fn own_rows_take_data_of_the_spec_and_a_value_of_its_type() {
    let folder = |binding: &str| {
        load_planning_err(&format!(
            r#"
spec folder
uses folder
  -> with {binding}
data quota: number
data name: text
data folders: folder list
rule used: quota + (folders -> sum folders.used)
"#
        ))
    };
    assert_contains(&folder("quota: name"), "quota");
    assert_contains(&folder("quota: \"x\""), "number");
    assert_contains(&folder("absent: 3"), "absent");
    assert_contains(&folder("used: 3"), "used");
}

#[test]
fn own_rows_are_no_instance_to_read() {
    let error = load_planning_err(
        r#"
spec folder
uses folder
  -> with quota: quota
data quota: number
data folders: folder list
rule used: folder.quota + (folders -> sum folders.used)
"#,
    );
    assert_contains(&error, "folder");
}

#[test]
fn own_rows_through_every_level_of_a_deep_tree() {
    let engine = load_ok(
        r#"
spec folder
uses folder
  -> with quota: quota
data quota: number
data folders: folder list
rule used: quota + (folders -> sum folders.used)
"#,
    );
    let mut folders = Vec::new();
    for _ in 0..30 {
        folders = vec![data! {"folders": folders}];
    }
    let response = evaluate(&engine, "folder", data! {"quota": "2", "folders": folders});
    assert_eq!(value(&response, "used"), "62");
}

#[test]
fn every_step_of_a_chain_dictates_to_the_next() {
    let engine = load_ok(
        r#"
spec pupil
data grade_scale: number
data answers: number
rule grade: answers * grade_scale

spec lesson
uses pupil
  -> with grade_scale: grade_scale
uses lesson
  -> with grade_scale: grade_scale
data grade_scale: number
data pupils: pupil list
data lessons: lesson list
rule grades: (pupils -> sum pupils.grade) + (lessons -> sum lessons.grades)

spec school
uses lesson
  -> with grade_scale: grade_scale
data grade_scale: number
rule grades: lesson.grades

spec district
uses school
  -> with grade_scale: grade_scale
data grade_scale: number
data schools: school list
rule grades: schools -> sum schools.grades
"#,
    );
    let pupils = |answers: &str| vec![data! {"answers": answers}];
    let schools = vec![data! {
        "lesson.pupils": pupils("1"),
        "lesson.lessons": [{"pupils": pupils("10"), "lessons": [{"pupils": pupils("100")}]}]
    }];
    let response = evaluate(
        &engine,
        "district",
        data! {"grade_scale": "2", "schools": schools.clone()},
    );
    assert_eq!(value(&response, "grades"), "222");
    let response = evaluate(&engine, "district", data! {"schools": schools});
    assert_eq!(response["grades"].open().paths(), ["grade_scale"]);
}

#[test]
fn list_commands_over_a_dictated_field() {
    let engine = load_ok(
        r#"
spec line
data code: text
data limit: number
data price: number
rule over: price > limit

spec order
uses line
  -> with limit: limit
data limit: number
data wanted: text
data lines: line list
  -> key code
rule over_count: lines -> where over -> count
rule any_over: lines -> any(price > lines.limit * 2)
rule all_over: lines -> all over
rule dearest: (lines -> sort price desc -> first).limit
rule found: (lines -> find wanted).over
rule limits: lines -> sum lines.limit
"#,
    );
    let line = |code: &str, price: &str| data! {"code": code, "price": price};
    let response = evaluate(
        &engine,
        "order",
        data! {
            "limit": "10",
            "wanted": "b",
            "lines": vec![line("a", "5"), line("b", "15"), line("c", "25")]
        },
    );
    assert_eq!(value(&response, "over_count"), "2");
    assert_eq!(value(&response, "any_over"), "true");
    assert_eq!(value(&response, "all_over"), "false");
    assert_eq!(value(&response, "dearest"), "10");
    assert_eq!(value(&response, "found"), "true");
    assert_eq!(value(&response, "limits"), "30");
}

#[test]
fn a_dictated_value_outside_the_field_constraint_vetoes_where_it_is_read() {
    let engine = load_ok(
        r#"
spec line
data limit: number
  -> minimum 0
data price: number
rule over: price > limit
rule net: price

spec order
uses line
  -> with limit: limit
data limit: number
data lines: line list
rule over_count: lines -> where over -> count
rule total: lines -> sum lines.net
"#,
    );
    let response = evaluate(
        &engine,
        "order",
        data! {"limit": "-1", "lines": prices(&["10"])},
    );
    assert_requirement(&response, "over_count", Requirement::Minimum);
    assert_contains(&response["over_count"].violations()[0].path, "limit");
    assert_eq!(value(&response, "total"), "10");
}

#[test]
fn a_dictated_unit_scale() {
    let engine = load_ok(
        r#"
spec lap
data lap_length: number
data distance: measure
  -> unit km: 1
  -> unit lap: lap_length
data run: distance
rule in_km: run as km as number

spec training
uses lap
  -> with lap_length: lap_length
data lap_length: number
data runs: lap list
rule total: runs -> sum runs.in_km
"#,
    );
    let response = evaluate(
        &engine,
        "training",
        data! {"lap_length": "4", "runs": [{"run": "2 lap"}, {"run": "3 km"}]},
    );
    assert_eq!(value(&response, "total"), "11");
}

/// Every `uses` that names the rows writes the factor of the repository input on them:
/// every row reads it, and evaluation data cannot supply it.
#[test]
fn rows_read_the_global_a_spec_writes() {
    let engine = load_ok(
        r#"
global spec scale
data factor: number

spec line
uses scale
data price: number
data extra: number
rule gross: price * scale.factor + extra

spec basket
uses line
  -> with extra: extra
  -> with scale.factor: 3
data extra: number
data lines: line list
rule total: lines -> sum lines.gross

spec order
uses basket
uses line
  -> with scale.factor: 3
data lines: line list
rule total: basket.total
rule own_total: lines -> sum lines.gross
"#,
    );
    let response = evaluate(
        &engine,
        "order",
        data! {
            "basket.extra": "1",
            "basket.lines": prices(&["2"]),
            "lines": [{"price": "2", "extra": "5"}]
        },
    );
    assert_eq!(value(&response, "total"), "7");
    assert_eq!(value(&response, "own_total"), "11");
    let error = evaluate_err(
        &engine,
        "order",
        data! {"scale.factor": "10", "lines": [{"price": "2", "extra": "5"}]},
    );
    assert_sealed(&error, "scale.factor");
}

#[test]
fn rows_of_a_pinned_version() {
    let engine = load_ok(
        r#"
spec line
data vat_rate: number
data price: number
rule gross: price * vat_rate

spec line 2025-01-01
data vat_rate: number
data price: number
rule gross: price * vat_rate + 1

spec order
uses line 2024-06-01
  -> with vat_rate: vat_rate
data vat_rate: number
data lines: line list
rule total: lines -> sum lines.gross
"#,
    );
    let response = evaluate(
        &engine,
        "order",
        data! {"vat_rate": "3", "lines": prices(&["10"])},
    );
    assert_eq!(value(&response, "total"), "30");
}

#[test]
fn rows_result_holds_what_the_parent_dictates() {
    let engine = with_line(
        r#"
spec order
uses line
  -> with vat_rate: vat_rate
data vat_rate: number
data lines: line list
rule dear: lines -> where gross > 20
"#,
    );
    let response = evaluate(
        &engine,
        "order",
        data! {"vat_rate": "3", "lines": prices(&["10", "5"])},
    );
    assert_instance(&response, "dear.1.vat_rate", "line", "lines.1", "3");
    assert_instance(&response, "dear.1.gross", "line", "lines.1", "30");
}

#[test]
fn written_rows_default_is_only_what_the_rows_write() {
    let engine = with_line(
        r#"
spec order
uses line
  -> with vat_rate: 3
data lines: line list
  -> with price: 10
rule total: lines -> sum lines.gross
"#,
    );
    let document = input_schema(&engine, "order");
    assert_eq!(
        document["properties"]["lines"]["default"],
        serde_json::json!([{ "price": "10" }]),
        "{document:#}"
    );
}

#[test]
fn a_row_copied_from_a_uses_keeps_the_bindings_of_that_uses() {
    let engine = with_line(
        r#"
spec order
uses line
  -> with vat_rate: 3
uses special: line
  -> with price: 10
data lines: line list
  -> with special
  -> with price: 1
rule total: lines -> sum lines.gross
"#,
    );
    let response = evaluate(&engine, "order", data! {});
    assert_eq!(value(&response, "total"), "33");
}

#[test]
fn a_row_copied_from_a_uses_cannot_fill_what_its_list_dictates() {
    let error = load_err(format!(
        "{LINE}
spec order
uses line
  -> with vat_rate: 3
uses special: line
  -> with vat_rate: 7, price: 10
data lines: line list
  -> with special
"
    ));
    assert_eq!(
        error,
        "source-1.lemma:221..236: a value is filled once: vat_rate is already bound by the list template"
    );
}

const REGION: &str = r#"
spec line
data rate: number
data price: number
rule gross: price * rate

spec shop
uses line
  -> with rate: raised
data rate: number
data lines: line list
rule raised: rate + 1
rule total: lines -> sum lines.gross

spec region
uses shop
  -> with rate: half
data rate: number
data shops: shop list
rule total: shops -> sum shops.total
rule used_total: shop.total
rule half: rate / 2
"#;

#[test]
fn a_rule_that_writes_rows_reads_what_its_own_parent_dictates() {
    let engine = load_ok(REGION);
    let given = data! {
        "rate": "4",
        "shop.lines": prices(&["20"]),
        "shops": [{"lines": prices(&["10"])}]
    };
    for (rule, expected) in [("total", "30"), ("used_total", "60")] {
        let response = evaluate(&engine, "region", given.clone());
        assert_eq!(value(&response, rule), expected, "{rule}");
    }
}

#[test]
fn missing_data_of_rows_below_a_chain_of_rules_is_only_what_is_missing() {
    let engine = load_ok(REGION);
    let given = data! {"shops": [{"lines": prices(&["10"])}], "shop.lines": prices(&["20"])};
    for rule in ["total", "used_total"] {
        let response = evaluate(&engine, "region", given.clone());
        assert_eq!(response[rule].open().paths(), ["rate"], "{rule}");
    }
    let given = data! {"rate": "4", "shops": [{"lines": [{}]}], "shop.lines": [{}]};
    for (rule, key) in [
        ("total", "shops.1.lines.1.price"),
        ("used_total", "shop.lines.1.price"),
    ] {
        let response = evaluate(&engine, "region", given.clone());
        assert_eq!(response[rule].open().paths(), [key], "{rule}");
    }
}

const FOLDER: &str = r#"
spec page
data scale: number
data words: number
rule weight: words * scale

spec folder
uses page
  -> with scale: raised
uses folder
  -> with scale: raised
data scale: number
data pages: page list
data folders: folder list
rule raised: scale + 1
rule weight: (pages -> sum pages.weight) + (folders -> sum folders.weight)

spec archive
uses folder
  -> with scale: half
data scale: number
data folders: folder list
rule half: scale / 2
rule weight: folders -> sum folders.weight
rule used_weight: folder.weight
"#;

/// One folder in another, `levels` deep, the innermost holding one page.
fn nested_folders(levels: usize, page: Data) -> Data {
    let mut folder = data! {"pages": vec![page]};
    for _ in 1..levels {
        folder = data! {"folders": vec![folder]};
    }
    folder
}

#[test]
fn rules_that_write_rows_chain_through_every_level_of_own_rows() {
    let engine = load_ok(FOLDER);
    for levels in 1..6 {
        let folders = vec![nested_folders(levels, data! {"words": "10"})];
        let given = data! {"scale": "4", "folders": folders.clone(), "folder.folders": folders};
        let response = evaluate(&engine, "archive", given.clone());
        let expected = (10 * (2 + levels)).to_string();
        assert_eq!(value(&response, "weight"), expected, "{levels} levels");
        let response = evaluate(&engine, "archive", given);
        let expected = (10 * (3 + levels)).to_string();
        assert_eq!(value(&response, "used_weight"), expected, "{levels} levels");
    }
}

#[test]
fn missing_data_at_the_bottom_of_own_rows_is_only_what_is_missing() {
    let engine = load_ok(FOLDER);
    for levels in 1..6 {
        let folders = vec![nested_folders(levels, data! {})];
        let given = data! {"scale": "4", "folders": folders.clone(), "folder.folders": folders};
        let path = vec!["folders.1"; levels].join(".");
        for (rule, key) in [
            ("weight", format!("{path}.pages.1.words")),
            ("used_weight", format!("folder.{path}.pages.1.words")),
        ] {
            let response = evaluate(&engine, "archive", given.clone());
            assert_eq!(response[rule].open().paths(), [key], "{levels} levels");
        }
        let folders = vec![nested_folders(levels, data! {"words": "1"})];
        let given = data! {"folders": folders.clone(), "folder.folders": folders};
        for rule in ["weight", "used_weight"] {
            let response = evaluate(&engine, "archive", given.clone());
            assert_eq!(response[rule].open().paths(), ["scale"], "{levels} levels");
        }
    }
}

const RATES: &str = r#"
spec rates
data rate: number
data money: measure
  -> unit eur: 1
  -> unit usd: eur_per_usd
rule eur_per_usd: 1 / rate

spec priced_line
uses rates
  -> with rate: rate
data rate: number
data price: rates.money
rule net: price
"#;

/// Evaluation data that Show lists as needed by a rule of `spec`, and what it requires.
fn show_inputs(source: &str, spec: &str) -> (Vec<String>, Vec<String>) {
    let engine = load_ok(source);
    let document = input_schema(&engine, spec);
    let names = |value: &Json| -> Vec<String> {
        value.as_array().map_or_else(Vec::new, |items| {
            items
                .iter()
                .map(|item| item.as_str().expect("a name").to_string())
                .collect()
        })
    };
    let mut listed: Vec<String> = document["properties"]
        .as_object()
        .expect("properties")
        .iter()
        .filter(|(_, property)| {
            property["x-lemma-needed-by-rules"]
                .as_array()
                .is_some_and(|rules| !rules.is_empty())
        })
        .map(|(name, _)| name.clone())
        .collect();
    listed.sort();
    let mut required = names(&document["required"]);
    required.sort();
    (listed, required)
}

#[test]
fn show_lists_the_scale_of_a_unit_row_data_can_carry() {
    let (listed, required) = show_inputs(
        &format!(
            "{RATES}
spec order
uses priced_line
  -> with rate: rate
data rate: number
data lines: priced_line list
rule total: lines -> sum lines.net
"
        ),
        "order",
    );
    assert_eq!(listed, ["lines", "rate"]);
    assert_eq!(required, ["rate"]);
}

#[test]
fn show_lists_the_scale_of_a_unit_a_row_field_can_carry() {
    let (listed, _) = show_inputs(
        &format!(
            "{RATES}
spec order
uses priced_line
  -> with rate: rate
data rate: number
data lines: priced_line list
rule total: lines -> sum lines.price
"
        ),
        "order",
    );
    assert_eq!(listed, ["lines", "rate"]);
}

#[test]
fn show_lists_the_scale_of_a_unit_rows_of_rows_can_carry() {
    let (listed, _) = show_inputs(
        &format!(
            "{RATES}
spec order
uses priced_line
  -> with rate: rate
data rate: number
data lines: priced_line list
rule total: lines -> sum lines.net

spec ledger
uses order
  -> with rate: rate
data rate: number
data orders: order list
rule total: orders -> sum orders.total
"
        ),
        "ledger",
    );
    assert_eq!(listed, ["orders", "rate"]);
}

#[test]
fn show_lists_the_scale_of_a_unit_own_rows_can_carry() {
    let source = format!(
        "{RATES}
spec bundle
uses rates
  -> with rate: rate
uses bundle
  -> with rate: rate
data rate: number
data price: rates.money
data bundles: bundle list
rule total: price + (bundles -> sum bundles.total)
rule below: bundles -> sum bundles.price

spec order
uses bundle
  -> with rate: rate
data rate: number
data bundles: bundle list
rule total: bundles -> sum bundles.total
"
    );
    assert_eq!(
        show_inputs(&source, "bundle").0,
        ["bundles", "price", "rate"]
    );
    assert_eq!(show_inputs(&source, "order").0, ["bundles", "rate"]);
}

#[test]
fn show_lists_the_scale_of_a_unit_only_own_rows_can_carry() {
    let (listed, _) = show_inputs(
        &format!(
            "{RATES}
spec bundle
uses rates
  -> with rate: rate
uses bundle
  -> with rate: rate
data rate: number
data price: rates.money
data bundles: bundle list
rule below: bundles -> sum bundles.price
"
        ),
        "bundle",
    );
    assert_eq!(listed, ["bundles", "rate"]);
}

#[test]
fn show_lists_the_scale_of_a_unit_a_rule_of_the_row_writes() {
    let (listed, _) = show_inputs(
        &format!(
            "{RATES}
spec fee
uses rates
  -> with rate: rate
data rate: number
data count: number
rule cost: 2 rates.money.usd * count

spec order
uses fee
  -> with rate: rate
data rate: number
data fees: fee list
rule total: fees -> sum fees.cost
"
        )
        .replace("data count", "data pieces")
        .replace("* count", "* pieces"),
        "order",
    );
    assert_eq!(listed, ["fees", "rate"]);
}

#[test]
fn show_lists_a_global_that_sizes_a_unit_row_data_can_carry() {
    let (listed, _) = show_inputs(
        r#"
global spec rates
data rate: number
data money: measure
  -> unit eur: 1
  -> unit usd: eur_per_usd
rule eur_per_usd: 1 / rate

spec line
uses rates
data price: rates.money
rule net: price

spec order
uses line
data lines: line list
rule total: lines -> sum lines.net
"#,
        "order",
    );
    assert_eq!(listed, ["lines", "rates.rate"]);
}

#[test]
fn show_lists_no_scale_nothing_reads() {
    let (listed, _) = show_inputs(
        &format!(
            "{RATES}
spec order
uses priced_line
  -> with rate: rate
data rate: number
data lines: priced_line list
rule lines_count: lines -> count
"
        ),
        "order",
    );
    assert_eq!(listed, ["lines"]);
}

#[test]
fn rows_a_parent_puts_in_read_what_the_list_dictates() {
    let engine = with_line(&format!(
        "{ORDER}\n{}",
        r#"
spec invoice
uses ten: line
  -> with price: 10
uses twenty: line
  -> with price: 20
uses order
  -> with vat_rate: 3
  -> with lines: ten, twenty
rule total: order.total
rule first_rate: order.first_rate
"#
    ));
    let response = evaluate(&engine, "invoice", data! {});
    assert_eq!(value(&response, "total"), "90");
    assert_eq!(value(&response, "first_rate"), "3");
}

#[test]
fn a_row_a_parent_puts_in_cannot_set_what_the_list_dictates() {
    let error = load_planning_err(&format!(
        "{LINE}\n{ORDER}\n{}",
        r#"
spec invoice
uses ten: line
  -> with price: 10
  -> with vat_rate: 4
uses order
  -> with vat_rate: 3
  -> with lines: ten
rule total: order.total
"#
    ));
    assert_eq!(
        error,
        "source-1.lemma:499..514: a value is filled once: duplicate row and template binding"
    );
}

#[test]
fn rows_a_parent_puts_in_through_a_nested_uses() {
    let engine = with_line(&format!(
        "{ORDER}\n{}",
        r#"
spec invoice
uses order
  -> with vat_rate: rate
data rate: number
rule total: order.total

spec archive
uses ten: line
  -> with price: 10
uses invoice
  -> with rate: 3
  -> with order.lines: ten
rule total: invoice.total
"#
    ));
    let response = evaluate(&engine, "archive", data! {});
    assert_eq!(value(&response, "total"), "30");
}

#[test]
fn own_rows_a_parent_puts_in_read_what_the_spec_dictates() {
    let engine = with_line(
        r#"
spec part
uses line
  -> with vat_rate: rate
uses part
  -> with rate: rate
data rate: number
data lines: line list
data parts: part list
rule total: (lines -> sum lines.gross) + (parts -> sum parts.total)

spec assembly
uses ten: line
  -> with price: 10
uses leaf: part
  -> with lines: ten
uses middle: part
  -> with lines: ten
  -> with parts: leaf
uses whole: part
  -> with rate: 3
  -> with parts: middle
rule total: whole.total
"#,
    );
    let response = evaluate(&engine, "assembly", data! {});
    assert_eq!(value(&response, "total"), "60");
}

const PART: &str = r#"
spec part
uses part
  -> with rate: next
data rate: number
data parts: part list
rule next: rate + 1
rule total: rate + (parts -> sum parts.total)
"#;

#[test]
fn named_rows_of_a_recursive_list_read_what_the_row_around_them_dictates() {
    let nested = r#"
uses leaf: part
uses middle: part
  -> with parts: leaf, leaf
uses high: part
  -> with parts: ORDER
"#;
    // The order of the names does not decide which levels the rows have.
    for order in ["middle, leaf", "leaf, middle"] {
        let nested = nested.replace("ORDER", order);
        let engine = load_ok(format!(
            r#"{PART}
spec assembly{nested}
uses whole: part
  -> with rate: 3
  -> with parts: high, middle
rule total: whole.total

spec shop{nested}
uses part
  -> with rate: 3
data every: part list
  -> with leaf, high
rule total: every -> sum every.total
"#
        ));
        // 3, then 4 + (5 + 6 + 6) + 5, then 4 + 5 + 5.
        let response = evaluate(&engine, "assembly", data! {});
        assert_eq!(value(&response, "total"), "43", "{order}");
        // 3, then 3 + (4 + 5 + 5) + 4.
        let response = evaluate(&engine, "shop", data! {});
        assert_eq!(value(&response, "total"), "24", "{order}");
        // Supplied rows replace the named rows: 3 + 4 + (4 + 5).
        let response = evaluate(
            &engine,
            "shop",
            data! {"every": [{"parts": [{}, {"parts": [{}]}]}]},
        );
        assert_eq!(value(&response, "total"), "16", "{order}");
    }
}

#[test]
fn a_rule_that_reads_the_rows_cannot_dictate_to_named_rows() {
    let error = load_err(
        r#"
spec part
uses part
  -> with rate: next
data rate: number
data parts: part list
rule next: rate + (parts -> count)
rule total: rate + (parts -> sum parts.total)

spec assembly
uses leaf: part
uses middle: part
  -> with parts: leaf
uses whole: part
  -> with rate: 3
  -> with parts: middle
rule total: whole.total
"#,
    );
    assert_contains(&error, "Circular dependency");
}

#[test]
fn an_amount_that_a_recursive_spec_dictates_takes_the_unit_of_each_row() {
    let engine = load_ok(
        r#"
spec part
uses part
  -> with load: 2 box
data size: number
data mass: measure
  -> unit kg 1
  -> unit box size
data load: mass
data parts: part list
rule total: load + (parts -> sum parts.total)

spec assembly
uses leaf: part
  -> with size: 1
uses middle: part
  -> with parts: leaf, leaf
  -> with size: 10
uses whole: part
  -> with load: 3 kg
  -> with size: 100
  -> with parts: leaf, middle
rule total: whole.total as kg as number
"#,
    );
    let response = evaluate(&engine, "assembly", data! {});
    assert_eq!(value(&response, "total"), "29");
}

#[test]
fn every_named_row_of_a_list_can_fill_its_own_list() {
    let rows = r#"
uses ten: line
  -> with price: 10
uses one: order
  -> with lines: ten
uses two: order
  -> with lines: ten, ten
"#;
    let engine = with_line(&format!(
        r#"{ORDER}
spec ledger
uses order
  -> with vat_rate: vat_rate
data vat_rate: number
data orders: order list
rule total: orders -> sum orders.total

spec bound{rows}
uses ledger
  -> with vat_rate: 3
  -> with orders: one, two
rule total: ledger.total

spec declared{rows}
uses order
  -> with vat_rate: 3
data orders: order list
  -> with one, two
rule total: orders -> sum orders.total
"#
    ));
    for spec in ["bound", "declared"] {
        let response = evaluate(&engine, spec, data! {});
        assert_eq!(value(&response, "total"), "90", "{spec}");
    }
    let response = evaluate(
        &engine,
        "declared",
        data! {"orders": [{"lines": prices(&["4", "5"])}]},
    );
    assert_eq!(value(&response, "total"), "27");
}

#[test]
fn a_list_of_a_selected_row_is_a_list_of_rows() {
    let engine = with_line(&format!(
        r#"{ORDER}
spec ledger
uses order
data orders: order list
rule second: ((orders -> first).lines -> find 2).price
rule highest: ((orders -> first).lines -> top 1 -> last).price
rule added: ((orders -> first).lines -> with price: 5, vat_rate: 2 -> last).gross
"#
    ));
    let response = evaluate(
        &engine,
        "ledger",
        data! {"orders": [{"vat_rate": "3", "lines": prices(&["10", "20"])}]},
    );
    assert_eq!(value(&response, "second"), "20");
    assert_eq!(value(&response, "highest"), "10");
    assert_eq!(value(&response, "added"), "10");
    let error = load_err(format!(
        r#"{LINE}{ORDER}
spec ledger
uses order
data orders: order list
rule added: ((orders -> first).lines -> with price: 5 -> last).gross
"#
    ));
    assert_contains(&error, "added row 1 leaves vat_rate open");
}
