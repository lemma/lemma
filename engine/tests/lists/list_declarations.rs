//! List declarations: value lists, uses lists, empty defaults, type positions.

use crate::document;

use crate::lists::*;
#[test]
fn data_value_list_with_rows() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
  -> add 89 eur, 120 eur, 64 eur
rule total:
  fares -> sum
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "fares_card", Data::new()), "total"),
        "273 eur"
    );
}

#[test]
fn derived_measure_list_rows_use_resolved_unit_factors() {
    let engine = load_ok(
        r#"
spec trip
uses lemma units
data velocity: measure
  -> unit mps: meter/second
  -> unit kmh: kilometer/hour
data speeds: velocity list
  -> add 10 mps, 72 kmh
rule fastest:
  (speeds -> max) as mps
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "trip", Data::new()), "fastest"),
        "20 mps"
    );
}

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
  -> add 89 eur, 1200 cent
rule total:
  (peak_fares -> sum) as eur
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "fares_card", Data::new()), "total"),
        "101 eur"
    );
}

#[test]
fn rule_value_list_with_rows() {
    let engine = crate::document::load_ok(
        r#"
spec codes
rule codes:
  text list -> add "A1", "B2"
rule first_code:
  codes -> first
"#,
    );
    assert!(
        matches!(engine.evaluate("codes","2026-10-05","2026-10-05",lemma_engine::data!{}).expect("evaluate")["first_code"].value(), Some(lemma_engine::Value::Text(s)) if s == "A1")
    );
}

#[test]
fn rule_range_list_with_rows() {
    let engine = load_ok(
        r#"
spec bands
data money: measure
  -> unit eur: 1.00
rule bands:
  money range list -> add 1 eur...2 eur, 3 eur...5 eur
rule n:
  bands -> count
rule last_band:
  bands -> last
"#,
    );
    let response = evaluate(&engine, "bands", Data::new());
    assert_eq!(value(&response, "n"), "2");
    assert_eq!(value(&response, "last_band"), "3 eur...5 eur");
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
  pricing.code list -> add "A", "B"
rule first_code:
  codes -> first
"#,
    );
    assert!(
        matches!(engine.evaluate("shop","2026-10-05","2026-10-05",lemma_engine::data!{}).expect("evaluate")["first_code"].value(), Some(lemma_engine::Value::Text(s)) if s == "A")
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
  other.code list -> add "local"
"#,
    );
    assert_eq!(
        &message,
        "source-1.lemma:102..117: Unknown data type 'code'."
    );
}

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
  pricing.money list -> add 5 eur, 7 eur
rule total:
  fares -> sum
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "shop", Data::new()), "total"),
        "12 eur"
    );
}

#[test]
fn rule_list_unknown_element_is_planning_error() {
    let message = document::load_planning_err(
        r#"
spec shop
rule fares:
  money list -> add 5 eur
"#,
    );
    assert_eq!(&message, "source-1.lemma:11..48: Unknown list element money. Declare uses money or use its local import name.");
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
  employee list -> add name: "Ada"
rule first_name:
  (staff -> first).name
"#,
    );
    assert!(
        matches!(engine.evaluate("payroll","2026-10-05","2026-10-05",lemma_engine::data!{}).expect("evaluate")["first_name"].value(), Some(lemma_engine::Value::Text(s)) if s == "Ada")
    );
}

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
    let response = evaluate(&engine, "fares_card", Data::new());
    assert_eq!(value(&response, "total"), "0 eur");
    assert_eq!(value(&response, "n"), "0");
}

#[test]
fn uses_instance_list_is_error() {
    let err = document::load_err(
        r#"
spec employee
data name: text
spec payroll
uses staff: employee list
  -> add name: "Ada"
rule n:
  staff -> count
"#,
    );
    assert_eq!(&err, "source-1.lemma:5:22: `uses staff: employee list` is not valid; `uses` imports one sealed item Write `uses staff: employee` for one item, or `data staff: employee list` for a caller-owned list, or a list-valued rule for a sealed catalog");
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
    -> add name: "Ada"
rule n:
  staff -> count
"#,
    );
    assert_eq!(
        engine
            .evaluate(
                "payroll",
                "2026-10-05",
                "2026-10-05",
                lemma_engine::data! {}
            )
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
            .evaluate(
                "payroll",
                "2026-10-05",
                "2026-10-05",
                lemma_engine::data! {}
            )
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
  -> add drink: "espresso", price: 2.50 eur
  -> add drink: "latte", price: 3.50 eur
data ordered: menu.drink
rule chosen:
  ordered
"#,
    );
    assert!(
        matches!(engine.evaluate("coffee_order","2026-10-05","2026-10-05",lemma_engine::data!{"ordered": "espresso"}).expect("evaluate")["chosen"].value(), Some(lemma_engine::Value::Text(s)) if s == "espresso")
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
    -> add drink: "espresso", price: 2.50 eur
data ordered: menu.drink
rule chosen:
  ordered
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:231..255: 'menu' is not a `uses` import alias"
    );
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
    assert_eq!(
        &err,
        "source-1.lemma:130..142: staff is not a spec instance"
    );
}

#[test]
fn rule_value_list_is_not_overridable() {
    let engine = crate::document::load_ok(
        r#"
spec codes
rule codes:
  text list -> add "A1", "B2"
rule first_code:
  codes -> first
"#,
    );
    let err = engine
        .evaluate(
            "codes",
            "2026-10-05",
            "2026-10-05",
            lemma_engine::data! {"codes": ["Z9"]},
        )
        .err()
        .expect("override rejected");
    assert_eq!(err.to_string(), "The request could not be processed.");
    let response = evaluate(&engine, "codes", Data::new());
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
    -> add drink: "espresso"
rule first_drink:
  (menu -> first).drink
"#,
    );
    assert!(
        matches!(engine.evaluate("coffee_order","2026-10-05","2026-10-05",lemma_engine::data!{}).expect("evaluate")["first_drink"].value(), Some(lemma_engine::Value::Text(s)) if s == "espresso")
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
  -> add Ada
"#,
    );
    assert_eq!(&err, "source-1.lemma:86..96: expected a named use at ada");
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
    assert_eq!(&err, "source-1.lemma:4:3: data supplies values; `-> min` is a query on `salaries`, write it in a rule");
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
    assert_eq!(&err, "source-1.lemma:8:3: data supplies values; `-> min salary` is a query on `staff`, write it in a rule");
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
    assert_eq!(&err, "source-1.lemma:6:22: `uses staff: employee list` is not valid; `uses` imports one sealed item Write `uses staff: employee` for one item, or `data staff: employee list` for a caller-owned list, or a list-valued rule for a sealed catalog");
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
    assert_eq!(&err, "source-1.lemma:5:28: An effective pin is not valid on a data type or list element Write `uses rate 2026`, then `data rates: rate list` or `rule rates: rate list`.");
}

#[test]
fn book_on_data_list_is_parse_error() {
    let err = document::load_parse_err(
        r#"
spec income_tax
data rates: @carrier/tariffs rate list
"#,
    );
    assert_eq!(&err, "source-1.lemma:3:13: A book qualifier is not valid on a data type or list element Write `uses @carrier/tariffs rate`, then `data rates: rate list` or `rule rates: rate list`.");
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
    assert_eq!(&err, "source-1.lemma:6:15: An effective pin is not valid on a data type or list element Write `uses rate 2026`, then `data rates: rate list` or `rule rates: rate list`.");
}

#[test]
fn book_on_rule_list_is_parse_error() {
    let err = document::load_parse_err(
        r#"
spec income_tax
rule rates:
  @carrier/tariffs rate list
"#,
    );
    assert_eq!(&err, "source-1.lemma:4:3: A book qualifier is not valid on a data type or list element Write `uses @carrier/tariffs rate`, then `data rates: rate list` or `rule rates: rate list`.");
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
    assert_eq!(
        &err,
        "source-1.lemma:57..93: expected an unkeyed value list without options"
    );
}
