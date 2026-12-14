//! List declarations: value lists, uses lists, empty defaults, type positions.

use crate::document;

unavailable! { fixtures;
use crate::lists::{
    assert_contains, data, evaluate, list, lit, load_err, load_ok, load_parse_err,
    load_planning_err, value,
};
}
unavailable! { "Formatted rule result strings";
#[test]
fn data_value_list_with_rows() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
  -> with 89 eur, 120 eur, 64 eur
rule total:
  fares -> sum
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "fares_card", data(&[])), "total"),
        "273 eur"
    );
}
}

unavailable! { "Formatted rule result strings";
#[test]
fn derived_measure_list_rows_use_resolved_unit_factors() {
    let engine = load_ok(
        r#"
spec trip
uses lemma std
data velocity: measure
  -> unit mps: meter/second
  -> unit kmh: kilometer/hour
data speeds: velocity list
  -> with 10 mps, 72 kmh
rule fastest:
  (speeds -> max) as mps
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "trip", data(&[])), "fastest"),
        "20 mps"
    );
}
}

unavailable! { "Formatted rule result strings";
#[test]
fn list_type_extending_list_type_keeps_named_element() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
  -> unit cent: 0.01
data fares: money list
data peak_fares: fares
  -> with 89 eur, 1200 cent
rule total:
  (peak_fares -> sum) as eur
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "fares_card", data(&[])), "total"),
        "101 eur"
    );
}
}

#[test]
fn rule_value_list_with_rows() {
    let engine = crate::document::load_ok(
        r#"
spec codes
rule codes:
  text list -> with "A1", "B2"
rule first_code:
  codes -> first
"#,
    );
    assert!(
        matches!(engine.evaluate("codes","2026-10-05",lemma_engine::data!{}).expect("evaluate")["first_code"].value(), Some(lemma_engine::Value::Text(s)) if s == "A1")
    );
}

unavailable! { "Formatted rule result strings";
#[test]
fn rule_range_list_with_rows() {
    let engine = load_ok(
        r#"
spec bands
data money: measure
  -> unit eur: 1.00
rule bands:
  money range list -> with 1 eur...2 eur, 3 eur...5 eur
rule n:
  bands -> count
rule last_band:
  bands -> last
"#,
    );
    let response = evaluate(&engine, "bands", data(&[]));
    assert_eq!(value(&response, "n"), "2");
    assert_eq!(value(&response, "last_band"), "3 eur...5 eur");
}
}

#[test]
fn rule_list_qualified_element_is_the_imported_type() {
    let engine = crate::document::load_ok(
        r#"
spec pricing
data code: text
  -> option "A"
  -> option "B"

spec shop
uses pricing
data code: text
  -> option "X"
  -> option "Y"
rule codes:
  pricing.code list -> with "A", "B"
rule first_code:
  codes -> first
"#,
    );
    assert!(
        matches!(engine.evaluate("shop","2026-10-05",lemma_engine::data!{}).expect("evaluate")["first_code"].value(), Some(lemma_engine::Value::Text(s)) if s == "A")
    );
}

#[test]
fn rule_list_qualified_element_does_not_fall_back_to_local_bare_name() {
    let message = document::load_planning_err(
        r#"
spec other
data unused: text

spec shop
uses other
data code: text
  -> option "local"
rule codes:
  other.code list -> with "local"
"#,
    );
    document::assert_contains(
        &message,
        "Type 'code' is not defined in spec 'other' (via import 'other')",
    );
}

unavailable! { "Formatted rule result strings";
#[test]
fn rule_list_imported_element_needs_alias() {
    let engine = load_ok(
        r#"
spec pricing
data money: measure
  -> unit eur: 1.00

spec shop
uses pricing
rule fares:
  pricing.money list -> with 5 eur, 7 eur
rule total:
  fares -> sum
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "shop", data(&[])), "total"),
        "12 eur"
    );
}
}

#[test]
fn rule_list_unknown_element_is_planning_error() {
    let message = document::load_planning_err(
        r#"
spec shop
rule fares:
  money list -> with 5 eur
"#,
    );
    document::assert_contains(&message, "Unknown parent 'money' for list type in a rule");
}

#[test]
fn rule_list_of_spec_plans_when_row_fields_are_written() {
    let engine = crate::document::load_ok(
        r#"
spec employee
data name: text

spec payroll
uses employee
rule staff:
  employee list -> with name: "Ada"
rule first_name:
  (staff -> first).name
"#,
    );
    assert!(
        matches!(engine.evaluate("payroll","2026-10-05",lemma_engine::data!{}).expect("evaluate")["first_name"].value(), Some(lemma_engine::Value::Text(s)) if s == "Ada")
    );
}

unavailable! { "Formatted rule result strings";
#[test]
fn list_without_rows_is_empty_never_missing() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
rule total:
  fares -> sum
rule n:
  fares -> count
"#,
    );
    let response = evaluate(&engine, "fares_card", data(&[]));
    assert_eq!(value(&response, "total"), "0 eur");
    assert_eq!(value(&response, "n"), "0");
}
}

#[test]
fn uses_instance_list_is_error() {
    let err = document::load_err(
        r#"
spec employee
data name: text
spec payroll
uses staff: employee list
  -> with name: "Ada"
rule n:
  staff -> count
"#,
    );
    document::assert_contains(&err, "uses");
}

#[test]
fn sealed_staff_list_is_a_rule() {
    let engine = document::load_ok(
        r#"
spec employee
data name: text
spec payroll
uses employee
rule staff:
  employee list
    -> with name: "Ada"
rule n:
  staff -> count
"#,
    );
    assert_eq!(
        engine
            .evaluate("payroll", "2026-10-05", lemma_engine::data! {})
            .expect("evaluate")["n"],
        1
    );
}

#[test]
fn data_spec_list_plans() {
    let engine = document::load_ok(
        r#"
spec employee
data name: text
spec payroll
uses employee
data staff: employee list
rule n:
  staff -> count
"#,
    );
    assert_eq!(
        engine
            .evaluate("payroll", "2026-10-05", lemma_engine::data! {})
            .expect("evaluate")["n"],
        0
    );
}

#[test]
fn type_position_through_data_list_alias_plans() {
    let engine = crate::document::load_ok(
        r#"
spec menu_item
data drink: text
  -> options "espresso", "latte"
data price: measure
  -> unit eur: 1.00

spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
  -> with drink: "espresso", price: 2.50 eur
  -> with drink: "latte", price: 3.50 eur
data ordered: menu.drink
rule chosen:
  ordered
"#,
    );
    assert!(
        matches!(engine.evaluate("coffee_order","2026-10-05",lemma_engine::data!{"ordered": "espresso"}).expect("evaluate")["chosen"].value(), Some(lemma_engine::Value::Text(s)) if s == "espresso")
    );
}

#[test]
fn type_position_through_rule_list_alias_is_error() {
    let err = document::load_err(
        r#"
spec menu_item
data drink: text
  -> options "espresso", "latte"
data price: measure
  -> unit eur: 1.00

spec coffee_order
uses menu_item
rule menu:
  menu_item list
    -> key drink
    -> with drink: "espresso", price: 2.50 eur
data ordered: menu.drink
rule chosen:
  ordered
"#,
    );
    document::assert_contains(&err, "menu");
}

#[test]
fn dot_on_list_alias_outside_command_is_error() {
    let err = document::load_planning_err(
        r#"
spec employee
data salary: measure
  -> unit eur: 1.00
spec payroll
uses employee
data staff: employee list
rule all_salaries:
  staff.salary
"#,
    );
    document::assert_contains(&err, "staff");
}

#[test]
fn rule_value_list_is_not_overridable() {
    let engine = crate::document::load_ok(
        r#"
spec codes
rule codes:
  text list -> with "A1", "B2"
rule first_code:
  codes -> first
"#,
    );
    let response = engine
        .evaluate("codes", "2026-10-05", lemma_engine::data! {"codes": ["Z9"]})
        .expect("evaluate");
    assert!(
        matches!(response["first_code"].value(), Some(lemma_engine::Value::Text(s)) if s == "A1")
    );
}

#[test]
fn rule_instance_list_with_rows_plans() {
    let engine = crate::document::load_ok(
        r#"
spec menu_item
data drink: text
spec coffee_order
uses menu_item
rule menu:
  menu_item list
    -> with drink: "espresso"
rule first_drink:
  (menu -> first).drink
"#,
    );
    assert!(
        matches!(engine.evaluate("coffee_order","2026-10-05",lemma_engine::data!{}).expect("evaluate")["first_drink"].value(), Some(lemma_engine::Value::Text(s)) if s == "espresso")
    );
}

#[test]
fn row_type_checked_on_instance_list() {
    let err = document::load_planning_err(
        r#"
spec employee
data name: text
spec payroll
uses employee
data staff: employee list
  -> with Ada
"#,
    );
    document::assert_contains(&err, "employee");
}

#[test]
fn query_command_on_data_is_parse_error() {
    let err = document::load_parse_err(
        r#"
spec payroll
data salaries: number list
  -> min
"#,
    );
    document::assert_contains(&err, "data supplies values");
}

#[test]
fn query_command_on_data_instance_list_is_parse_error() {
    let err = document::load_parse_err(
        r#"
spec employee
data salary: measure
  -> unit eur: 1.00
spec payroll
uses employee
data staff: employee list
  -> min salary
"#,
    );
    document::assert_contains(&err, "data supplies values");
}

#[test]
fn uses_x_list_is_error() {
    let err = document::load_err(
        r#"
spec employee
data salary: measure
  -> unit eur: 1.00
spec payroll
uses staff: employee list
  -> min salary
"#,
    );
    document::assert_contains(&err, "uses");
}

#[test]
fn pin_on_data_list_is_parse_error() {
    let err = document::load_parse_err(
        r#"
spec tax_bracket
data rate: number
spec income_tax
data brackets: tax_bracket 2024 list
"#,
    );
    document::assert_contains(&err, "uses");
}

#[test]
fn repo_on_data_list_is_parse_error() {
    let err = document::load_parse_err(
        r#"
spec income_tax
data rates: @carrier/tariffs rate list
"#,
    );
    document::assert_contains(&err, "uses");
}

#[test]
fn pin_on_rule_list_is_parse_error() {
    let err = document::load_parse_err(
        r#"
spec tax_bracket
data rate: number
spec income_tax
rule brackets:
  tax_bracket 2024 list
"#,
    );
    document::assert_contains(&err, "uses");
}

#[test]
fn repo_on_rule_list_is_parse_error() {
    let err = document::load_parse_err(
        r#"
spec income_tax
rule rates:
  @carrier/tariffs rate list
"#,
    );
    document::assert_contains(&err, "uses");
}

#[test]
fn key_on_value_list_is_parse_error() {
    let err = document::load_planning_err(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
  -> key fare
"#,
    );
    document::assert_contains(&err, "-> key");
}
