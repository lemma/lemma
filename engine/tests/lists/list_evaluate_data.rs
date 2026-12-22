//! Request rows, shape violations, per-field inputs and nested lists.

use crate::lists::*;

fn payroll() -> &'static str {
    r#"
spec employee
data name: text
data salary: measure
  -> unit eur: 1.00
spec payroll
uses employee
data staff: employee list
  -> with name: "Ada", salary: 9000 eur
rule n:
  staff -> count
rule first_name:
  (staff -> first).name
"#
}
#[test]
fn whole_list_replace() {
    let engine = crate::document::load_ok(payroll());
    let response = engine.evaluate("payroll","2026-10-05","2026-10-05", lemma_engine::data!{"staff": [{"name": "Grace", "salary": lemma_engine::InputValue::Amount("9500".parse().unwrap(),"eur".into()),}]}).expect("evaluate");
    assert_eq!(response["n"], 1);
    assert!(
        matches!(response["first_name"].value(), Some(lemma_engine::Value::Text(s)) if s == "Grace")
    );
}

#[test]
fn empty_list_replace() {
    let engine = crate::document::load_ok(payroll());
    let response = engine
        .evaluate(
            "payroll",
            "2026-10-05",
            "2026-10-05",
            lemma_engine::data! {"staff": []},
        )
        .expect("evaluate");
    assert_eq!(response["n"], 0);
}

#[test]
fn per_row_input_key_fills_unbound_field() {
    let engine = load_ok(
        r#"
spec employee
data name: text
data salary: measure
  -> unit eur: 1.00
spec payroll
uses employee
data staff: employee list
  -> with name: "Ada"
  -> with name: "Grace"
rule first_salary:
  (staff -> first).salary
rule second_salary:
  (staff -> find 2).salary
"#,
    );
    let response = evaluate(
        &engine,
        "payroll",
        data([(
            "staff.2.salary",
            InputValue::Amount(8000.into(), "eur".into()),
        )]),
    );
    assert_eq!(value(&response, "second_salary"), "8000 eur");
    assert_eq!(
        present_paths(&response, "first_salary"),
        vec!["staff.1.salary".to_string()]
    );
}

#[test]
fn misspelled_row_field_is_an_invalid_path() {
    let engine = crate::document::load_ok(payroll());
    let err = engine
        .evaluate(
            "payroll",
            "2026-10-05",
            "2026-10-05",
            lemma_engine::data! {"staff": [{"nme": "Grace"}]},
        )
        .err()
        .expect("unknown path");
    assert_eq!(
        err.to_string(),
        "unknown input path staff.1.nme. Did you mean `staff.1.name`?"
    );
    assert!(
        matches!(err,lemma_engine::Error::UnknownMember{path,suggestion} if path=="staff.1.nme" && suggestion=="staff.1.name")
    );
}

#[test]
fn sibling_list_name_prefix_is_an_invalid_path() {
    let engine = crate::document::load_ok(
        r#"
spec item
data n: number
spec s
uses item
data line: item list
rule r: 1
"#,
    );
    let err = engine
        .evaluate(
            "s",
            "2026-10-05",
            "2026-10-05",
            lemma_engine::data! {"lineage.1.x": 1},
        )
        .err()
        .expect("unknown path");
    assert_eq!(err.to_string(), "unknown input path lineage.1.x");
}

#[test]
fn literal_on_list_violates_shape() {
    let engine = crate::document::load_ok(payroll());
    let answer = engine
        .evaluate(
            "payroll",
            "2026-10-05",
            "2026-10-05",
            lemma_engine::data! {"staff": "Ada"},
        )
        .unwrap();
    assert_requirement(&answer, "n", Requirement::Shape);
    assert_eq!(answer["n"].violations()[0].path, "staff");
}

#[test]
fn list_on_scalar_violates_shape() {
    let engine = crate::document::load_ok(
        r#"
spec sample
data salary: number
rule r: salary
"#,
    );
    let answer = engine
        .evaluate(
            "sample",
            "2026-10-05",
            "2026-10-05",
            lemma_engine::data! {"salary": [1]},
        )
        .unwrap();
    assert_requirement(&answer, "r", Requirement::Shape);
    assert_eq!(answer["r"].violations()[0].path, "salary");
}

#[test]
fn multi_key_unit_map_is_request_error() {
    let engine = load_ok(
        r#"
spec sample
data money: measure
  -> unit eur: 1.00
  -> unit usd: 1.10
data price: money
rule r: price
"#,
    );
    let err = evaluate_err(
        &engine,
        "sample",
        data([(
            "price",
            InputValue::Rows(vec![data([
                ("eur", InputValue::Integer(84)),
                ("usd", InputValue::Integer(90)),
            ])]),
        )]),
    );
    assert_eq!(&err.to_string(), "unknown input path price.1.eur");
}

#[test]
fn empty_map_on_measure_violates_shape() {
    let engine = load_ok(
        r#"
spec sample
data money: measure
  -> unit eur: 1.00
data price: money
rule r: price
"#,
    );
    let answer = evaluate(
        &engine,
        "sample",
        data([("price", InputValue::Rows(vec![Data::new()]))]),
    );
    assert_requirement(&answer, "r", Requirement::Shape);
    assert_eq!(answer["r"].violations()[0].path, "price");
}

#[test]
fn boolean_on_non_boolean_violates_shape() {
    let engine = crate::document::load_ok(
        r#"
spec sample
data name: text
rule r: name
"#,
    );
    let answer = engine
        .evaluate(
            "sample",
            "2026-10-05",
            "2026-10-05",
            lemma_engine::data! {"name": true},
        )
        .unwrap();
    assert_requirement(&answer, "r", Requirement::Shape);
    assert_eq!(answer["r"].violations()[0].path, "name");
}

#[test]
fn map_as_uses_nesting_level_is_request_error() {
    let engine = load_ok(
        r#"
spec employee
data name: text
spec payroll
uses ada: employee
rule r: ada.name
"#,
    );
    let err = evaluate_err(
        &engine,
        "payroll",
        data([(
            "ada",
            InputValue::Rows(vec![data([("name", InputValue::Text("Ada".into()))])]),
        )]),
    );
    assert_eq!(&err.to_string(), "unknown input path ada.1.name");
}

#[test]
fn unknown_row_field_is_an_invalid_path() {
    let engine = crate::document::load_ok(payroll());
    let err = engine
        .evaluate(
            "payroll",
            "2026-10-05",
            "2026-10-05",
            lemma_engine::data! {"staff": [{"bonus": 1}]},
        )
        .err()
        .expect("unknown path");
    assert_eq!(err.to_string(), "unknown input path staff.1.bonus");
}

#[test]
fn value_list_elements_literal_or_single_unit_map() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
rule total:
  fares -> sum
"#,
    );
    let response = evaluate(
        &engine,
        "fares_card",
        data([(
            "fares",
            InputValue::List(vec![
                InputValue::Amount(84.into(), "eur".into()),
                InputValue::Amount(120.into(), "eur".into()),
            ]),
        )]),
    );
    assert_eq!(value(&response, "total"), "204 eur");
}

#[test]
fn row_keys_are_dotted_paths() {
    let engine = load_ok(
        r#"
spec product_info
data price: measure
  -> unit eur: 1.00
spec line
uses item: product_info
data qty: number
spec order
uses line
data lines: line list
rule first_price:
  (lines -> first).item.price
"#,
    );
    let response = evaluate(
        &engine,
        "order",
        data([(
            "lines",
            InputValue::Rows(vec![data([
                ("item.price", InputValue::Amount(3.into(), "eur".into())),
                ("qty", InputValue::Integer(2)),
            ])]),
        )]),
    );
    assert_eq!(value(&response, "first_price"), "3 eur");
}

#[test]
fn nested_list_row_object_binds_uses_qualified_field() {
    let engine = load_ok(
        r#"
spec product_info
data price: measure
  -> unit eur: 1.00

spec line
uses item: product_info
data qty: number
rule line_price: item.price

spec mid
uses line
data lines: line list
rule first_price: (lines -> first).line_price

spec nest
uses mid
data batches: mid list
rule out: (batches -> first).first_price
"#,
    );
    let response = evaluate(
        &engine,
        "nest",
        data([(
            "batches",
            InputValue::Rows(vec![data([(
                "lines",
                InputValue::Rows(vec![data([
                    ("item.price", InputValue::Amount(3.into(), "eur".into())),
                    ("qty", InputValue::Integer(2)),
                ])]),
            )])]),
        )]),
    );
    assert_eq!(value(&response, "out"), "3 eur");
}

#[test]
fn nested_list_row_object_binds_uses_qualified_scale() {
    let engine = load_ok(
        r#"
spec fx
uses lemma std
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate

spec line
uses fx
data amount: fx.money
rule line_total: amount

spec mid
uses line
data lines: line list
rule subtotal: lines -> sum line_total

spec nest
uses mid
data batches: mid list
rule total: batches -> sum subtotal
"#,
    );
    let response = evaluate(
        &engine,
        "nest",
        data([(
            "batches",
            InputValue::Rows(vec![data([(
                "lines",
                InputValue::Rows(vec![data([
                    ("amount", InputValue::Amount(10.into(), "gbp".into())),
                    ("fx.rate", InputValue::Decimal("0.86".parse().unwrap())),
                ])]),
            )])]),
        )]),
    );
    assert_eq!(value(&response, "total"), "8.6 eur");
}

#[test]
fn row_parse_failure_identifies_invalid_input() {
    let engine = load_ok(payroll());
    let response = evaluate_err(
        &engine,
        "payroll",
        data([(
            "staff",
            InputValue::Rows(vec![data([
                ("name", InputValue::Text("Ada".into())),
                ("salary", InputValue::Text("not-money".into())),
            ])]),
        )]),
    );
    assert_eq!(
        response.to_string(),
        "invalid input at staff.1.salary: invalid measure literal"
    );
}

#[test]
fn bad_fields_violate_independently_when_read() {
    let engine = load_ok(
        r#"
spec item
data weight: number
data price: number
spec order
uses item
data items: item list
rule n:
  items -> count
"#,
    );
    let response = evaluate(
        &engine,
        "order",
        data([(
            "items",
            InputValue::Rows(vec![data([
                ("price", InputValue::Text("cheap".into())),
                ("weight", InputValue::Text("heavy".into())),
            ])]),
        )]),
    );
    assert_eq!(response["n"], 1);
    for field in ["items.1.price", "items.1.weight"] {
        let outcome = response.get(field).unwrap();
        assert_eq!(outcome.violations().len(), 1);
        assert_eq!(outcome.violations()[0].path, field);
        assert_eq!(outcome.violations()[0].requirement, Requirement::Shape);
    }
}

#[test]
fn duplicate_evaluate_data_keys_veto_whole_list() {
    let engine = load_ok(
        r#"
spec menu_item
data drink: text
data price: number
spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
rule n:
  menu -> count
"#,
    );
    let response = evaluate(
        &engine,
        "coffee_order",
        data([(
            "menu",
            InputValue::Rows(vec![
                data([
                    ("drink", InputValue::Text("espresso".into())),
                    ("price", InputValue::Integer(1)),
                ]),
                data([
                    ("drink", InputValue::Text("espresso".into())),
                    ("price", InputValue::Integer(2)),
                ]),
            ]),
        )]),
    );
    assert_requirement(&response, "n", Requirement::Stated);
}

#[test]
fn invalid_option_vetoes_whole_list() {
    let engine = load_ok(
        r#"
spec menu_item
data drink: text
  -> options "espresso", "latte"
data price: number
spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
rule n:
  menu -> count
"#,
    );
    let response = evaluate(
        &engine,
        "coffee_order",
        data([(
            "menu",
            InputValue::Rows(vec![data([
                ("drink", InputValue::Text("mocha".into())),
                ("price", InputValue::Integer(1)),
            ])]),
        )]),
    );
    assert_requirement(&response, "n", Requirement::Options);
}

#[test]
fn range_overlap_vetoes_whole_list() {
    let engine = load_ok(
        r#"
spec rate
data weight: measure
  -> unit kilogram: 1.00
data band: weight range
data price: number
spec parcel
uses rate
data rates: rate list
  -> key band
rule n:
  rates -> count
"#,
    );
    let response = evaluate(
        &engine,
        "parcel",
        data([(
            "rates",
            InputValue::Rows(vec![
                data([
                    (
                        "band",
                        InputValue::from(
                            InputValue::Amount(0.into(), "kilogram".into())
                                ..InputValue::Amount(3.into(), "kilogram".into()),
                        ),
                    ),
                    ("price", InputValue::Integer(1)),
                ]),
                data([
                    (
                        "band",
                        InputValue::from(
                            InputValue::Amount(2.into(), "kilogram".into())
                                ..InputValue::Amount(10.into(), "kilogram".into()),
                        ),
                    ),
                    ("price", InputValue::Integer(2)),
                ]),
            ]),
        )]),
    );
    assert_requirement(&response, "n", Requirement::Stated);
}

#[test]
fn rows_numbered_in_supplied_order() {
    let engine = crate::document::load_ok(payroll());
    let response = engine.evaluate("payroll","2026-10-05","2026-10-05", lemma_engine::data!{"staff": [ {"name": "Grace", "salary": lemma_engine::InputValue::Amount("1".parse().unwrap(),"eur".into())}, {"name": "Ada", "salary": lemma_engine::InputValue::Amount("2".parse().unwrap(),"eur".into())}, ]}).expect("evaluate");
    assert!(
        matches!(response["first_name"].value(), Some(lemma_engine::Value::Text(s)) if s == "Grace")
    );
}

#[test]
fn empty_literal_is_empty_input_empty_list_is_not() {
    let engine = load_ok(
        r#"
spec sample
data age: number
data fares: number list
rule aged: age
rule n: fares -> count
"#,
    );
    let empty_age = evaluate(
        &engine,
        "sample",
        data([("age", InputValue::Text("".into()))]),
    );
    assert_requirement(&empty_age, "aged", Requirement::Shape);
    let empty_list = evaluate(
        &engine,
        "sample",
        data([("fares", InputValue::List(vec![]))]),
    );
    assert_eq!(value(&empty_list, "n"), "0");
}

#[test]
fn missing_nested_components_is_empty_list() {
    let engine = load_ok(
        r#"
spec part
data money: measure
  -> unit eur: 1.00
data components: part list
data quantity: number
data own_cost: money
rule unit_cost:
  own_cost + (components -> sum(components.quantity * components.unit_cost))
spec bike
uses frame: part
rule cost:
  frame.unit_cost
"#,
    );
    let response = evaluate(
        &engine,
        "bike",
        data([
            ("frame.quantity", InputValue::Integer(1)),
            (
                "frame.own_cost",
                InputValue::Amount(40.into(), "eur".into()),
            ),
        ]),
    );
    assert_eq!(value(&response, "cost"), "40 eur");
}

#[test]
fn uses_list_alias_binds_as_input_key() {
    let engine = crate::document::load_ok(payroll());
    let response = engine.evaluate("payroll","2026-10-05","2026-10-05", lemma_engine::data!{"staff": [{"name": "Ada", "salary": lemma_engine::InputValue::Amount("1".parse().unwrap(),"eur".into())}]}).expect("evaluate");
    assert_eq!(response["n"], 1);
}
#[test]
fn all_supplied_rows_are_counted() {
    let engine = load_ok(payroll());
    let answer = evaluate(
        &engine,
        "payroll",
        data([(
            "staff",
            InputValue::Rows(vec![
                data([
                    ("name", InputValue::Text("A".into())),
                    ("salary", InputValue::Amount(1.into(), "eur".into())),
                ]),
                data([
                    ("name", InputValue::Text("B".into())),
                    ("salary", InputValue::Amount(1.into(), "eur".into())),
                ]),
                data([
                    ("name", InputValue::Text("C".into())),
                    ("salary", InputValue::Amount(1.into(), "eur".into())),
                ]),
            ]),
        )]),
    );
    assert_eq!(answer["n"], 3);
}

#[test]
fn all_nested_rows_are_evaluated() {
    let engine = load_ok(
        r#"
spec part
data own_cost: number
  -> with 1
data components: part list
rule unit_cost:
  own_cost + (components -> sum components.unit_cost)
"#,
    );
    let nested = InputValue::Rows(vec![data([(
        "components",
        InputValue::Rows(vec![data([(
            "components",
            InputValue::Rows(vec![data([("own_cost", InputValue::Integer(1))])]),
        )])]),
    )])]);
    let answer = evaluate(&engine, "part", data([("components", nested)]));
    assert_eq!(answer["unit_cost"], 4);
}

#[test]
fn nested_rows_under_mixed_case_keys_are_evaluated() {
    let engine = load_ok(
        r#"
spec part
data own_cost: number
  -> with 1
data components: part list
rule unit_cost:
  own_cost + (components -> sum components.unit_cost)
"#,
    );
    let nested = InputValue::Rows(vec![data([(
        "Components",
        InputValue::Rows(vec![data([(
            "COMPONENTS",
            InputValue::Rows(vec![data([("own_cost", InputValue::Integer(1))])]),
        )])]),
    )])]);
    let answer = evaluate(&engine, "part", data([("components", nested)]));
    assert_eq!(answer["unit_cost"], 4);
}
fn keyed_menu() -> &'static str {
    r#"
spec menu_item
data drink: text
data size: text
data price: number
spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink, size
rule n:
  menu -> count
"#
}
#[test]
fn a_later_row_without_its_key_field_needs_the_key() {
    let engine = load_ok(keyed_menu());
    let answer = evaluate(
        &engine,
        "coffee_order",
        data([(
            "menu",
            InputValue::Rows(vec![
                data([
                    ("drink", InputValue::Text("espresso".into())),
                    ("size", InputValue::Text("small".into())),
                    ("price", InputValue::Integer(1)),
                ]),
                data([
                    ("drink", InputValue::Text("latte".into())),
                    ("price", InputValue::Integer(2)),
                ]),
            ]),
        )]),
    );
    assert_eq!(present_paths(&answer, "n"), ["menu.2.size"]);
}

#[test]
fn a_two_field_key_finds_duplicates_whatever_the_field_order() {
    let engine = load_ok(keyed_menu());
    let response = evaluate(
        &engine,
        "coffee_order",
        data([(
            "menu",
            InputValue::Rows(vec![
                data([
                    ("drink", InputValue::Text("latte".into())),
                    ("size", InputValue::Text("large".into())),
                    ("price", InputValue::Integer(1)),
                ]),
                data([
                    ("price", InputValue::Integer(2)),
                    ("SIZE", InputValue::Text("large".into())),
                    ("Drink", InputValue::Text("latte".into())),
                ]),
                data([
                    ("drink", InputValue::Text("latte".into())),
                    ("size", InputValue::Text("small".into())),
                    ("price", InputValue::Integer(3)),
                ]),
            ]),
        )]),
    );
    assert_requirement(&response, "n", Requirement::Stated);
}

#[test]
fn both_branches_of_supplied_rows_are_evaluated() {
    let engine = load_ok(
        r#"
spec part
data own_cost: number
  -> with 1
data components: part list
rule unit_cost:
  own_cost + (components -> sum components.unit_cost)
"#,
    );
    let wide = InputValue::Rows(vec![
        data([(
            "components",
            InputValue::Rows(vec![data([("own_cost", InputValue::Integer(1))])]),
        )]),
        data([(
            "components",
            InputValue::Rows(vec![data([("own_cost", InputValue::Integer(1))])]),
        )]),
    ]);
    let answer = evaluate(&engine, "part", data([("components", wide)]));
    assert_eq!(answer["unit_cost"], 5);
}

#[test]
fn all_supplied_values_are_counted() {
    let engine = load_ok(
        r#"
spec fares_card
data fares: number list
rule n:
  fares -> count
"#,
    );
    let answer = evaluate(
        &engine,
        "fares_card",
        data([(
            "fares",
            InputValue::List(vec![
                InputValue::Integer(1),
                InputValue::Integer(2),
                InputValue::Integer(3),
            ]),
        )]),
    );
    assert_eq!(answer["n"], 3);
}

#[test]
fn evaluate_takes_typed_evaluate_data_value() {
    let engine = crate::document::load_ok(
        r#"
spec sample
data n: number
rule r: n
"#,
    );
    let mut inputs = lemma_engine::Data::new();
    inputs.insert("n", lemma_engine::InputValue::Integer(7));
    let answer = engine
        .evaluate("sample", "2026-10-05", "2026-10-05", inputs)
        .unwrap();
    assert_eq!(answer["r"], 7);
}

#[test]
fn empty_evaluate_data_row_reports_missing_field() {
    let engine = load_ok(
        r#"
spec employee
data name: text
spec payroll
uses employee
data staff: employee list
rule first_name:
  (staff -> first).name
"#,
    );
    let response = evaluate(
        &engine,
        "payroll",
        data([("staff", InputValue::Rows(vec![Data::new()]))]),
    );
    let first = response.get("first_name").expect("first_name");
    assert!(!first.needed().is_empty(), "{first:?}");
    assert_eq!(present_paths(&response, "first_name"), vec!["staff.1.name"]);
}

#[test]
fn nested_evaluate_data_row_reports_full_path() {
    let engine = load_ok(
        r#"
spec extra
data x: number
spec item
uses extra
data extras: extra list
rule first_x:
  (extras -> first).x
spec order
uses item
data items: item list
rule out:
  (items -> first).first_x
"#,
    );
    let response = evaluate(
        &engine,
        "order",
        data([(
            "items",
            InputValue::Rows(vec![data([(
                "extras",
                InputValue::Rows(vec![Data::new()]),
            )])]),
        )]),
    );
    let out = response.get("out").expect("out");
    assert!(!out.needed().is_empty(), "{out:?}");
    assert_eq!(present_paths(&response, "out"), vec!["items.1.extras.1.x"]);
}

#[test]
fn nested_uses_empty_list_filled_by_dotted_evaluate_data() {
    let engine = crate::document::load_ok(
        r#"
spec cell
data id: text
data qty: number
spec catalog
uses cell
data items: cell list
  -> key id
rule first_qty: (items -> find "a").qty
spec wrapper
uses c: catalog
rule out: c.first_qty
"#,
    );
    let response = engine
        .evaluate(
            "wrapper",
            "2026-10-05",
            "2026-10-05",
            lemma_engine::data! {"c.items": [{"id": "a", "qty": 5}]},
        )
        .expect("evaluate");
    assert_eq!(response["out"], 5);
}
/// A row spec whose `gbp` unit is sized by a rule of the row itself: every row settles
/// `gbp` with its own `rate`.
const LINE_IN_ROW_SCALED_UNIT: &str = r#"
spec line
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: gbp_in_eur
rule gbp_in_eur:
  rate
data amount: money
"#;

/// `order` (`uses line`, `lines: line list`) with rule `out: rule`.
fn order_with_rule(rule: &str) -> String {
    format!(
        "{LINE_IN_ROW_SCALED_UNIT}\nspec order\nuses line\ndata lines: line list\nrule out:\n  {rule}\n"
    )
}

/// `order` with `rule` over `lines`, rows of [`LINE_IN_ROW_SCALED_UNIT`] at 0.86 and 0.5;
/// `import_rate` is the rate of the `uses line` instance, unbound when `None`.
fn evaluate_order_rule_with(rule: &str, import_rate: Option<&str>) -> lemma_engine::Answer {
    use lemma_engine::{data, InputValue};
    use rust_decimal::Decimal;
    let engine = crate::document::load_ok(order_with_rule(rule));
    let mut inputs = data! {
        "lines": [
            {"amount": InputValue::Amount(10.into(), "gbp".into()), "rate": Decimal::new(86,2)},
            {"amount": InputValue::Amount(10.into(), "gbp".into()), "rate": Decimal::new(5,1)}
        ]
    };
    if let Some(rate) = import_rate {
        inputs.insert("line.rate", Decimal::from_str_exact(rate).unwrap());
    }
    engine
        .evaluate("order", "2026-10-05", "2026-10-05", inputs)
        .unwrap()
}

fn evaluate_order_rule(rule: &str) -> lemma_engine::Answer {
    evaluate_order_rule_with(rule, None)
}

#[test]
fn row_field_in_a_unit_sized_by_a_row_rule_sums() {
    let response = evaluate_order_rule("lines -> sum amount");
    assert_eq!(value(&response, "out"), "13.6 eur");
}

#[test]
fn row_field_in_a_unit_sized_by_a_row_rule_takes_the_max() {
    let response = evaluate_order_rule("lines -> max amount");
    assert_eq!(value(&response, "out"), "8.6 eur");
}

#[test]
fn per_row_literal_after_a_row_field_settles_in_its_row() {
    let response = evaluate_order_rule("lines -> sum (amount + 1 gbp)");
    assert_eq!(value(&response, "out"), "14.96 eur");
}

#[test]
fn per_row_literal_before_a_row_field_settles_in_its_row() {
    let response = evaluate_order_rule("lines -> sum (1 gbp + amount)");
    assert_eq!(value(&response, "out"), "14.96 eur");
}

#[test]
fn per_row_literal_in_a_filter_after_a_row_field_settles_in_its_row() {
    let response = evaluate_order_rule("lines -> where amount > 9 gbp -> count");
    assert_eq!(response["out"], 2);
}

#[test]
fn per_row_literal_in_a_filter_before_a_row_field_settles_in_its_row() {
    let response = evaluate_order_rule("lines -> where 11 gbp > amount -> count");
    assert_eq!(response["out"], 2);
}

#[test]
fn per_row_conversion_to_a_unit_sized_by_a_row_rule_settles_in_its_row() {
    let response = evaluate_order_rule("lines -> sum (amount as gbp as number)");
    assert_eq!(response["out"], 20);
}

#[test]
fn per_row_conversion_qualified_by_the_list_settles_in_its_row() {
    let response = evaluate_order_rule("lines -> sum (amount as lines.money.gbp as number)");
    assert_eq!(response["out"], 20);
}

#[test]
fn per_row_literal_qualified_by_the_import_uses_the_import_scale() {
    let response =
        evaluate_order_rule_with("lines -> sum (amount + 1 line.money.gbp)", Some("0.25"));
    assert_eq!(value(&response, "out"), "14.1 eur");
}

#[test]
fn literal_outside_a_list_uses_the_import_unit() {
    let response = evaluate_order_rule_with("1 gbp as eur", Some("0.25"));
    assert_eq!(value(&response, "out"), "0.25 eur");
}

#[test]
fn literal_outside_a_list_qualified_by_the_import_uses_the_import_unit() {
    let response = evaluate_order_rule_with("1 line.money.gbp as eur", Some("0.25"));
    assert_eq!(value(&response, "out"), "0.25 eur");
}

#[test]
fn row_value_converted_outside_a_list_uses_the_source_scale() {
    let response =
        evaluate_order_rule_with("(lines -> first).amount as gbp as number", Some("0.25"));
    assert_eq!(response["out"], 10);
    let imported = evaluate_order_rule_with(
        "(lines -> first).amount as line.money.gbp as number",
        Some("0.25"),
    );
    assert!(imported["out"].value().unwrap() == rust_decimal::Decimal::new(344, 1));
}

#[test]
fn row_value_converted_outside_a_list_qualified_by_the_list_uses_its_row_scale() {
    let response = evaluate_order_rule_with(
        "(lines -> first).amount as lines.money.gbp as number",
        Some("0.25"),
    );
    assert_eq!(response["out"], 10);
}

#[test]
fn row_value_needs_the_import_scale_only_when_qualified() {
    let response = evaluate_order_rule("(lines -> first).amount as gbp as number");
    assert_eq!(response["out"], 10);
    assert!(response["out"].needed().is_empty());
    let imported = evaluate_order_rule("(lines -> first).amount as line.money.gbp as number");
    assert_eq!(present_paths(&imported, "out"), ["line.rate"]);
}
