//! Whole-list evaluation data, shape request Errors, whole-list vetoes, limits.

unavailable! { fixtures;
use crate::lists::{
    assert_contains, boolean, data, evaluate, evaluate_err, list, lit, load_ok,
    load_ok_with_limits, map, missing_data, value, veto_reason,
};
use lemma::ResourceLimits;

}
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
    let response = engine.evaluate("payroll","2026-10-05",lemma_engine::data!{"staff": [{"name": "Grace", "salary": lemma_engine::InputValue::Amount(rust_decimal::Decimal::from_str_exact("9500").unwrap(),"eur".into()),}]}).expect("evaluate");
    assert_eq!(response["n"], 1);
    assert!(
        matches!(response["first_name"].value(), Some(lemma_engine::Value::Text(s)) if s == "Grace")
    );
}

#[test]
fn empty_list_replace() {
    let engine = crate::document::load_ok(payroll());
    let response = engine
        .evaluate("payroll", "2026-10-05", lemma_engine::data! {"staff": []})
        .expect("evaluate");
    assert_eq!(response["n"], 0);
}

unavailable! { "Per-rule missing input enumeration";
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
        data(&[("staff.2.salary", lit("8000 eur"))]),
    );
    assert_eq!(value(&response, "second_salary"), "8000 eur");
    assert_eq!(
        missing_data(&response, "first_salary"),
        vec!["staff.1.salary".to_string()]
    );
}
}

#[test]
fn misspelled_row_field_is_ignored() {
    let engine = crate::document::load_ok(payroll());
    engine
        .evaluate(
            "payroll",
            "2026-10-05",
            lemma_engine::data! {"staff": [{"nme": "Grace"}]},
        )
        .expect("evaluate");
}

#[test]
fn sibling_list_name_prefix_is_not_row_key_error() {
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
    let response = engine
        .evaluate("s", "2026-10-05", lemma_engine::data! {"lineage.1.x": 1})
        .expect("evaluate");
    assert_eq!(response["r"], 1);
}

#[test]
fn literal_on_list_is_request_error() {
    let engine = crate::document::load_ok(payroll());
    let err = engine
        .evaluate(
            "payroll",
            "2026-10-05",
            lemma_engine::data! {"staff": "Ada"},
        )
        .err()
        .expect("expected input error");
    crate::document::assert_contains(&err.to_string(), "staff");
}

#[test]
fn list_on_scalar_is_request_error() {
    let engine = crate::document::load_ok(
        r#"
spec sample
data salary: number
rule r: salary
"#,
    );
    let err = engine
        .evaluate("sample", "2026-10-05", lemma_engine::data! {"salary": [1]})
        .err()
        .expect("expected input error");
    crate::document::assert_contains(&err.to_string(), "salary");
}

unavailable! { "Literal and nested input bindings";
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
        data(&[("price", map(&[("eur", lit("84")), ("usd", lit("90"))]))]),
    );
    assert_contains(&err.to_string(), "price");
}
}

unavailable! { "Literal and nested input bindings";
#[test]
fn empty_map_on_measure_is_request_error() {
    let engine = load_ok(
        r#"
spec sample
data money: measure
  -> unit eur: 1.00
data price: money
rule r: price
"#,
    );
    let err = evaluate_err(&engine, "sample", data(&[("price", map(&[]))]));
    assert_contains(&err.to_string(), "price");
}
}

#[test]
fn boolean_on_non_boolean_is_request_error() {
    let engine = crate::document::load_ok(
        r#"
spec sample
data name: text
rule r: name
"#,
    );
    let err = engine
        .evaluate("sample", "2026-10-05", lemma_engine::data! {"name": true})
        .err()
        .expect("expected input error");
    crate::document::assert_contains(&err.to_string(), "name");
}

unavailable! { "Literal and nested input bindings";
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
        data(&[("ada", map(&[("name", lit("Ada"))]))]),
    );
    assert_contains(&err.to_string(), "ada");
}
}

#[test]
fn unknown_row_field_is_ignored() {
    let engine = crate::document::load_ok(payroll());
    engine
        .evaluate(
            "payroll",
            "2026-10-05",
            lemma_engine::data! {"staff": [{"bonus": 1}]},
        )
        .expect("evaluate");
}

unavailable! { "Literal and nested input bindings";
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
        data(&[(
            "fares",
            list(vec![lit("84 eur"), map(&[("eur", lit("120"))])]),
        )]),
    );
    assert_eq!(value(&response, "total"), "204 eur");
}
}

unavailable! { "Literal and nested input bindings";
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
        data(&[(
            "lines",
            list(vec![map(&[
                ("item.price", lit("3 eur")),
                ("qty", lit("2")),
            ])]),
        )]),
    );
    assert_eq!(value(&response, "first_price"), "3 eur");
}
}

unavailable! { "Literal and nested input bindings";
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
        data(&[(
            "batches",
            list(vec![map(&[(
                "lines",
                list(vec![map(&[
                    ("item.price", lit("3 eur")),
                    ("qty", lit("2")),
                ])]),
            )])]),
        )]),
    );
    assert_eq!(value(&response, "out"), "3 eur");
}
}

unavailable! { "Literal and nested input bindings";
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
        data(&[(
            "batches",
            list(vec![map(&[(
                "lines",
                list(vec![map(&[
                    ("amount", lit("10 gbp")),
                    ("fx.rate", lit("0.86")),
                ])]),
            )])]),
        )]),
    );
    assert_eq!(value(&response, "total"), "8.6 eur");
}
}

unavailable! { "Veto status and formatted veto reasons";
#[test]
fn row_parse_failure_vetoes_whole_list() {
    let engine = load_ok(payroll());
    let response = evaluate(
        &engine,
        "payroll",
        data(&[(
            "staff",
            list(vec![map(&[
                ("name", lit("Ada")),
                ("salary", lit("not-money")),
            ])]),
        )]),
    );
    assert_contains(&veto_reason(&response, "n"), "salary");
}
}

unavailable! { "Veto status and formatted veto reasons";
#[test]
fn a_row_with_two_bad_fields_vetoes_on_the_first_supplied() {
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
        data(&[(
            "items",
            list(vec![map(&[
                ("price", lit("cheap")),
                ("weight", lit("heavy")),
            ])]),
        )]),
    );
    let reason = veto_reason(&response, "n");
    assert_contains(&reason, "price");
    assert!(!reason.contains("weight"), "veto names one field: {reason}");
}
}

unavailable! { "Veto status and formatted veto reasons";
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
        data(&[(
            "menu",
            list(vec![
                map(&[("drink", lit("espresso")), ("price", lit("1"))]),
                map(&[("drink", lit("espresso")), ("price", lit("2"))]),
            ]),
        )]),
    );
    assert_contains(&veto_reason(&response, "n"), "espresso");
}
}

unavailable! { "Veto status and formatted veto reasons";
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
        data(&[(
            "menu",
            list(vec![map(&[("drink", lit("mocha")), ("price", lit("1"))])]),
        )]),
    );
    assert_contains(&veto_reason(&response, "n"), "mocha");
}
}

unavailable! { "Veto status and formatted veto reasons";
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
        data(&[(
            "rates",
            list(vec![
                map(&[
                    ("band", lit("0 kilogram...3 kilogram")),
                    ("price", lit("1")),
                ]),
                map(&[
                    ("band", lit("2 kilogram...10 kilogram")),
                    ("price", lit("2")),
                ]),
            ]),
        )]),
    );
    assert_contains(&veto_reason(&response, "n"), "overlap");
}
}

#[test]
fn rows_numbered_in_supplied_order() {
    let engine = crate::document::load_ok(payroll());
    let response = engine.evaluate("payroll","2026-10-05",lemma_engine::data!{"staff": [ {"name": "Grace", "salary": lemma_engine::InputValue::Amount(rust_decimal::Decimal::from_str_exact("1").unwrap(),"eur".into())}, {"name": "Ada", "salary": lemma_engine::InputValue::Amount(rust_decimal::Decimal::from_str_exact("2").unwrap(),"eur".into())}, ]}).expect("evaluate");
    assert!(
        matches!(response["first_name"].value(), Some(lemma_engine::Value::Text(s)) if s == "Grace")
    );
}

unavailable! { "Veto status and formatted veto reasons";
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
    let empty_age = evaluate(&engine, "sample", data(&[("age", lit(""))]));
    assert_contains(&veto_reason(&empty_age, "aged"), "cannot be empty");
    let empty_list = evaluate(&engine, "sample", data(&[("fares", list(vec![]))]));
    assert_eq!(value(&empty_list, "n"), "0");
}
}

unavailable! { "Literal and nested input bindings";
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
        data(&[
            ("frame.quantity", lit("1")),
            ("frame.own_cost", lit("40 eur")),
        ]),
    );
    assert_eq!(value(&response, "cost"), "40 eur");
}
}

#[test]
fn uses_list_alias_binds_as_input_key() {
    let engine = crate::document::load_ok(payroll());
    let response = engine.evaluate("payroll","2026-10-05",lemma_engine::data!{"staff": [{"name": "Ada", "salary": lemma_engine::InputValue::Amount(rust_decimal::Decimal::from_str_exact("1").unwrap(),"eur".into())}]}).expect("evaluate");
    assert_eq!(response["n"], 1);
}
unavailable! { fixtures;
fn tight_limits() -> ResourceLimits {
    ResourceLimits {
        max_list_rows: 2,
        max_list_depth: 2,
        max_list_nodes: 3,
        ..ResourceLimits::default()
    }
}
}
unavailable! { "Configurable parser and evaluator resource limits";
#[test]
fn max_list_rows_is_request_error() {
    let engine = load_ok_with_limits(payroll(), tight_limits());
    let err = evaluate_err(
        &engine,
        "payroll",
        data(&[(
            "staff",
            list(vec![
                map(&[("name", lit("A")), ("salary", lit("1 eur"))]),
                map(&[("name", lit("B")), ("salary", lit("1 eur"))]),
                map(&[("name", lit("C")), ("salary", lit("1 eur"))]),
            ]),
        )]),
    );
    assert_contains(&err.to_string(), "max_list_rows");
}
}

unavailable! { "Configurable parser and evaluator resource limits";
#[test]
fn max_list_depth_is_request_error() {
    let engine = load_ok_with_limits(
        r#"
spec part
data own_cost: number
  -> with 1
data components: part list
rule unit_cost:
  own_cost + (components -> sum components.unit_cost)
"#,
        tight_limits(),
    );
    let too_deep = list(vec![map(&[(
        "components",
        list(vec![map(&[(
            "components",
            list(vec![map(&[("own_cost", lit("1"))])]),
        )])]),
    )])]);
    let err = evaluate_err(&engine, "part", data(&[("components", too_deep)]));
    assert_contains(&err.to_string(), "max_list_depth");
}
}

unavailable! { "Configurable parser and evaluator resource limits";
#[test]
fn max_list_depth_counts_a_nested_list_under_a_mixed_case_key() {
    let engine = load_ok_with_limits(
        r#"
spec part
data own_cost: number
  -> with 1
data components: part list
rule unit_cost:
  own_cost + (components -> sum components.unit_cost)
"#,
        tight_limits(),
    );
    let too_deep = list(vec![map(&[(
        "Components",
        list(vec![map(&[(
            "COMPONENTS",
            list(vec![map(&[("own_cost", lit("1"))])]),
        )])]),
    )])]);
    let err = evaluate_err(&engine, "part", data(&[("components", too_deep)]));
    assert_contains(&err.to_string(), "max_list_depth");
}
}
unavailable! { fixtures;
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
}
unavailable! { "Literal and nested input bindings";
#[test]
fn a_later_row_without_its_key_field_is_a_request_error_naming_the_row() {
    let engine = load_ok(keyed_menu());
    let err = evaluate_err(
        &engine,
        "coffee_order",
        data(&[(
            "menu",
            list(vec![
                map(&[
                    ("drink", lit("espresso")),
                    ("size", lit("small")),
                    ("price", lit("1")),
                ]),
                map(&[("drink", lit("latte")), ("price", lit("2"))]),
            ]),
        )]),
    );
    assert_contains(&err.to_string(), "row 2 has no value for key field 'size'");
}
}

unavailable! { "Veto status and formatted veto reasons";
#[test]
fn a_two_field_key_finds_duplicates_whatever_the_field_order() {
    let engine = load_ok(keyed_menu());
    let response = evaluate(
        &engine,
        "coffee_order",
        data(&[(
            "menu",
            list(vec![
                map(&[
                    ("drink", lit("latte")),
                    ("size", lit("large")),
                    ("price", lit("1")),
                ]),
                map(&[
                    ("price", lit("2")),
                    ("SIZE", lit("large")),
                    ("Drink", lit("latte")),
                ]),
                map(&[
                    ("drink", lit("latte")),
                    ("size", lit("small")),
                    ("price", lit("3")),
                ]),
            ]),
        )]),
    );
    assert_contains(&veto_reason(&response, "n"), "latte");
}
}

unavailable! { "Configurable parser and evaluator resource limits";
#[test]
fn max_list_nodes_is_request_error() {
    let engine = load_ok_with_limits(
        r#"
spec part
data own_cost: number
  -> with 1
data components: part list
rule unit_cost:
  own_cost + (components -> sum components.unit_cost)
"#,
        tight_limits(),
    );
    let wide = list(vec![
        map(&[("components", list(vec![map(&[("own_cost", lit("1"))])]))]),
        map(&[("components", list(vec![map(&[("own_cost", lit("1"))])]))]),
    ]);
    let err = evaluate_err(&engine, "part", data(&[("components", wide)]));
    assert_contains(&err.to_string(), "max_list_nodes");
}
}

unavailable! { "Configurable parser and evaluator resource limits";
#[test]
fn max_list_rows_on_value_list_is_request_error() {
    let engine = load_ok_with_limits(
        r#"
spec fares_card
data fares: number list
rule n:
  fares -> count
"#,
        tight_limits(),
    );
    let err = evaluate_err(
        &engine,
        "fares_card",
        data(&[("fares", list(vec![lit("1"), lit("2"), lit("3")]))]),
    );
    assert_contains(&err.to_string(), "max_list_rows");
}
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
    let answer=engine.evaluate("sample","2026-10-05",inputs).unwrap();
    assert_eq!(answer["r"], 7);
}

unavailable! { "Per-rule missing input enumeration";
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
    let response = evaluate(&engine, "payroll", data(&[("staff", list(vec![map(&[])]))]));
    let first = response.results.get("first_name").expect("first_name");
    assert!(first.is_missing_data(), "{first:?}");
    assert_eq!(missing_data(&response, "first_name"), vec!["staff.1.name"]);
}
}

unavailable! { "Per-rule missing input enumeration";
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
        data(&[(
            "items",
            list(vec![map(&[("extras", list(vec![map(&[])]))])]),
        )]),
    );
    let out = response.results.get("out").expect("out");
    assert!(out.is_missing_data(), "{out:?}");
    assert_eq!(missing_data(&response, "out"), vec!["items.1.extras.1.x"]);
}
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
    engine.evaluate("order","2026-10-05",inputs).unwrap()
}

fn evaluate_order_rule(rule: &str) -> lemma_engine::Answer {
    evaluate_order_rule_with(rule, None)
}

unavailable! { "Formatted rule result strings";
#[test]
fn row_field_in_a_unit_sized_by_a_row_rule_sums() {
    let response = evaluate_order_rule("lines -> sum amount");
    assert_eq!(value(&response, "out"), "13.6 eur");
}
}

unavailable! { "Formatted rule result strings";
#[test]
fn row_field_in_a_unit_sized_by_a_row_rule_takes_the_max() {
    let response = evaluate_order_rule("lines -> max amount");
    assert_eq!(value(&response, "out"), "8.6 eur");
}
}

unavailable! { "Formatted rule result strings";
#[test]
fn per_row_literal_after_a_row_field_settles_in_its_row() {
    let response = evaluate_order_rule("lines -> sum (amount + 1 gbp)");
    assert_eq!(value(&response, "out"), "14.96 eur");
}
}

unavailable! { "Formatted rule result strings";
#[test]
fn per_row_literal_before_a_row_field_settles_in_its_row() {
    let response = evaluate_order_rule("lines -> sum (1 gbp + amount)");
    assert_eq!(value(&response, "out"), "14.96 eur");
}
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

unavailable! { "Formatted rule result strings";
#[test]
fn per_row_literal_qualified_by_the_import_uses_the_import_scale() {
    let response =
        evaluate_order_rule_with("lines -> sum (amount + 1 line.money.gbp)", Some("0.25"));
    assert_eq!(value(&response, "out"), "14.1 eur");
}
}

unavailable! { "Formatted rule result strings";
#[test]
fn literal_outside_a_list_uses_the_import_unit() {
    let response = evaluate_order_rule_with("1 gbp as eur", Some("0.25"));
    assert_eq!(value(&response, "out"), "0.25 eur");
}
}

unavailable! { "Formatted rule result strings";
#[test]
fn literal_outside_a_list_qualified_by_the_import_uses_the_import_unit() {
    let response = evaluate_order_rule_with("1 line.money.gbp as eur", Some("0.25"));
    assert_eq!(value(&response, "out"), "0.25 eur");
}
}

#[test]
fn row_value_converted_outside_a_list_uses_the_import_scale() {
    let response =
        evaluate_order_rule_with("(lines -> first).amount as gbp as number", Some("0.25"));
    assert!(response["out"].value().unwrap()==rust_decimal::Decimal::new(344,1));
}

#[test]
fn row_value_converted_outside_a_list_qualified_by_the_list_uses_its_row_scale() {
    let response = evaluate_order_rule_with(
        "(lines -> first).amount as lines.money.gbp as number",
        Some("0.25"),
    );
    assert_eq!(response["out"], 10);
}

unavailable! { "Per-rule missing input enumeration";
#[test]
fn row_value_converted_outside_a_list_misses_the_unbound_import_scale() {
    let response = evaluate_order_rule("(lines -> first).amount as gbp as number");
    assert_eq!(
        missing_data(&response, "out"),
        vec!["line.rate".to_string()]
    );
}
}
