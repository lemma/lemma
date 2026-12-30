//! List `-> add` rows: inline, dotted paths, named instances, append, key collision.

use crate::document;

use crate::lists::*;
#[test]
fn inline_row_one_line() {
    let engine = crate::document::load_ok(
        r#"
spec menu_item
data drink: text
data price: measure
  -> unit eur: 1.00
spec coffee_order
uses menu_item
data menu: menu_item list
  -> add drink: "espresso", price: 2.50 eur
rule first_drink:
  (menu -> first).drink
"#,
    );
    assert!(
        matches!(engine.evaluate("coffee_order","2026-10-05","2026-10-05",lemma_engine::data!{}).expect("evaluate")["first_drink"].value(), Some(lemma_engine::Value::Text(s)) if s == "espresso")
    );
}

#[test]
fn added_row_overrides_literal_fill() {
    let engine = document::load_ok(
        r#"
spec xx
data z: 5
spec test
uses xx
data zz: xx list
  -> add z: 22
  -> add z: 24
rule x:
  zz -> sum z
"#,
    );
    assert_eq!(
        engine
            .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
            .expect("evaluate")["x"],
        46
    );
}

#[test]
fn added_row_overrides_typed_default() {
    let engine = document::load_ok(
        r#"
spec xx
data z: number
  -> default 5
spec test
uses xx
data zz: xx list
  -> add z: 22
  -> add z: 24
rule x:
  zz -> sum z
"#,
    );
    assert_eq!(
        engine
            .evaluate("test", "2026-10-05", "2026-10-05", lemma_engine::data! {})
            .expect("evaluate")["x"],
        46
    );
}

#[test]
fn added_row_binds_open_number() {
    let engine = document::load_ok(
        r#"
spec xx
data z: number
spec test
uses xx
data zz: xx list
  -> add z: 22
  -> add z: 24
rule x:
  zz -> sum z
"#,
    );
    for explain in [false, true] {
        let answer = engine
            .evaluate("test", "2026", "2026", lemma_engine::data! {})
            .expect("evaluate");
        let x = &answer["x"];
        if explain {
            let graph = x.explain();
            assert_eq!(graph.root().unwrap().format(), Some("46"));
            assert!(graph.iter().all(|step| step.violations().is_empty()));
        }
        assert!(x.open().is_empty());
        assert_eq!(x.format(), Some("46"));
    }
}

#[test]
fn inline_row_one_field_per_line() {
    let engine = load_ok(
        r#"
spec menu_item
data drink: text
data price: measure
  -> unit eur: 1.00

spec coffee_order
uses menu_item
data menu: menu_item list
  -> add
       drink: "latte",
       price: 3.50 eur
rule first_price:
  (menu -> first).price
"#,
    );
    assert_eq!(
        value(
            &evaluate(&engine, "coffee_order", Data::new()),
            "first_price"
        ),
        "3.5 eur"
    );
}

#[test]
fn dotted_row_path_through_row_spec_uses() {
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
  -> add item.price: 3 eur, qty: 2
rule unit_price:
  (lines -> first).item.price
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "order", Data::new()), "unit_price"),
        "3 eur"
    );
}

#[test]
fn unknown_row_path_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec employee
data name: text
spec payroll
uses employee
data staff: employee list
  -> add bonus: 1
"#,
    );
    assert_eq!(
        &err,
        "source-1.lemma:89..101: expected an open row field bonus"
    );
}

#[test]
fn a_dotted_field_written_on_every_row_binds_each_row() {
    let engine = load_ok(
        r#"
spec product_info
data price: measure
  -> unit eur: 1.00
spec line
uses item: product_info
data qty: number
rule amount:
  item.price * qty
spec order
uses line
data lines: line list
  -> add item.price: 3 eur, qty: 2
  -> add qty: 1, item.price: 5 eur
  -> add item.price: 7 eur, qty: 3
rule total:
  lines -> sum amount
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "order", Data::new()), "total"),
        "32 eur"
    );
}

#[test]
fn an_out_of_range_row_value_is_rejected_once_at_its_binding() {
    let engine = load_ok(
        r#"
spec employee
data salary: number
  -> minimum 0
spec payroll
uses employee
data staff: employee list
  -> add salary: 1
  -> add salary: -5
uses ada: employee
  -> with salary: -7
"#,
    );
    let answer = evaluate(&engine, "payroll", Data::new());
    for path in ["staff.2.salary", "ada.salary"] {
        let sources = answer.get(path).unwrap().violations();
        assert_eq!(sources.len(), 1);
        assert_eq!(sources[0].path, path);
        assert_eq!(sources[0].requirement, Requirement::Minimum);
    }
    assert_eq!(answer.get("staff.1.salary").unwrap(), 1);
}

#[test]
fn a_misspelled_row_field_is_reported_at_every_row_that_writes_it() {
    let code = r#"
spec employee
data name: text
data salary: number
spec payroll
uses employee
data staff: employee list
  -> add name: "Ada", salary: 1
  -> add name: "Bo", salry: 2
  -> add name: "Cy", salary: 3
  -> add name: "Di", salry: 4
"#;
    let mut engine = Engine::new();
    engine.load(code).unwrap();
    let errors = engine.validate().unwrap_err();
    let paths = errors
        .iter()
        .map(|error| {
            let lemma_engine::Error::Source(issue) = error else {
                panic!("{error}")
            };
            let at = issue.source.as_ref().unwrap();
            let message = &issue.message;
            assert_eq!(message, "expected an open row field salry");
            &code[at.start..at.end]
        })
        .collect::<Vec<_>>();
    assert_eq!(paths, ["salry: 2", "salry: 4"]);
}

#[test]
fn same_path_twice_in_one_row_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec employee
data name: text
spec payroll
uses employee
data staff: employee list
  -> add name: "Ada", name: "Grace"
"#,
    );
    assert_eq!(&err, "source-1.lemma:106..119: duplicate row assignment");
}

#[test]
fn dotted_key_field_is_planning_error() {
    let err = document::load_planning_err(
        r#"
spec product_info
data sku: text
spec line
uses item: product_info
spec order
uses line
data lines: line list
  -> key item.sku
"#,
    );
    assert_eq!(&err, "source-1.lemma:113..128: unknown key field sku");
}

#[test]
fn named_instance_rows_follow_their_sources() {
    let engine = load_ok(
        r#"
spec employee
data name: text
data salary: measure
  -> unit eur: 1.00
spec payroll
uses ada: employee
  -> with name: "Ada", salary: 9000 eur
uses grace: employee
  -> with name: "Grace", salary: 9500 eur
uses employee
data staff: employee list
  -> add ada, grace
rule total:
  staff -> sum salary
rule ada_pay:
  ada.salary
"#,
    );
    let response = evaluate(&engine, "payroll", Data::new());
    assert_eq!(value(&response, "total"), "18500 eur");
    assert_eq!(value(&response, "ada_pay"), "9000 eur");
}

#[test]
fn named_instance_field_stays_an_ordinary_input() {
    let engine = load_ok(
        r#"
spec employee
data name: text
data salary: measure
  -> unit eur: 1.00
spec payroll
uses ada: employee
  -> with name: "Ada"
uses employee
data staff: employee list
  -> add ada
rule paid:
  (staff -> first).salary
"#,
    );
    // The row reads `ada.salary`; its own key replaces that value for the row.
    let open = evaluate(&engine, "payroll", Data::new());
    assert_eq!(present_paths(&open, "paid"), vec!["ada.salary".to_string()]);
    let response = evaluate(
        &engine,
        "payroll",
        data([(
            "staff.1.salary",
            InputValue::Amount(9000.into(), "eur".into()),
        )]),
    );
    assert_eq!(value(&response, "paid"), "9000 eur");
}

#[test]
fn rule_head_add_starts_empty() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
  -> add 89 eur
rule extra:
  money list -> add 64 eur
rule extra_total:
  extra -> sum
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "fares_card", Data::new()), "extra_total"),
        "64 eur"
    );
}

#[test]
fn expression_add_appends_to_current_including_evaluate_data() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
  -> add 89 eur
rule extended:
  fares -> add 64 eur
rule total:
  extended -> sum
"#,
    );
    let response = evaluate(
        &engine,
        "fares_card",
        data([(
            "fares",
            InputValue::List(vec![InputValue::Amount(120.into(), "eur".into())]),
        )]),
    );
    assert_eq!(value(&response, "total"), "184 eur");
}

#[test]
fn expression_add_appends_inline_instance_row() {
    let engine = document::load_ok(
        r#"
spec menu_item
data drink: text
data price: measure
  -> unit eur: 1.00
spec coffee_order
uses menu_item
data menu: menu_item list
  -> add drink: "espresso", price: 2.50 eur
rule extended:
  menu -> add drink: "mocha", price: 4.00 eur
rule n:
  extended -> count
"#,
    );
    assert_eq!(
        engine
            .evaluate(
                "coffee_order",
                "2026-10-05",
                "2026-10-05",
                lemma_engine::data! {}
            )
            .expect("evaluate")["n"],
        2
    );
}

#[test]
fn data_copy_uses_declaration_defaults_not_evaluate_data() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
  -> add 89 eur
data extra: fares -> add 64 eur
rule extra_total:
  extra -> sum
"#,
    );
    let response = evaluate(
        &engine,
        "fares_card",
        data([(
            "fares",
            InputValue::List(vec![InputValue::Amount(120.into(), "eur".into())]),
        )]),
    );
    assert_eq!(value(&response, "extra_total"), "153 eur");
}

#[test]
fn numbered_append_continues_at_n_plus_one() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
  -> add 89 eur, 120 eur
rule extended:
  fares -> add 64 eur
rule third:
  extended -> find 3
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "fares_card", Data::new()), "third"),
        "64 eur"
    );
}

#[test]
fn append_key_collision_with_replaceable_fallback_violates_uniqueness() {
    let engine = load_ok(
        r#"
spec menu_item
data drink: text
data price: measure
  -> unit eur: 1.00
spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
  -> add drink: "espresso", price: 2.50 eur
rule extended:
  menu -> add drink: "espresso", price: 3.00 eur
"#,
    );
    assert_requirement(
        &evaluate(&engine, "coffee_order", Data::new()),
        "extended",
        Requirement::Stated,
    );
}

#[test]
fn append_key_collision_on_evaluate_data_vetoes() {
    let engine = load_ok(
        r#"
spec menu_item
data drink: text
data price: measure
  -> unit eur: 1.00
spec coffee_order
uses menu_item
data menu: menu_item list
  -> key drink
rule extended:
  menu -> add drink: "espresso", price: 3.00 eur
rule n:
  extended -> count
"#,
    );
    let response = evaluate(
        &engine,
        "coffee_order",
        data([(
            "menu",
            InputValue::Rows(vec![data([
                ("drink", InputValue::Text("espresso".into())),
                (
                    "price",
                    InputValue::Amount("2.50".parse().unwrap(), "eur".into()),
                ),
            ])]),
        )]),
    );
    assert_requirement(&response, "n", Requirement::Stated);
}

/// Rows of one list may leave a field open, write it, or bind it to different rules.
/// Each row keeps its own bindings, also after an earlier row of the same shape.
#[test]
fn rows_with_different_bindings_in_one_list_each_keep_their_own() {
    let engine = load_ok(
        r#"
spec item
data price: number
data extra: number
rule total: price + extra

spec shop
uses item
data base: number
data items: item list
  -> add price: 10
  -> add price: 20
  -> add price: 30, extra: surcharge
  -> add price: 40, extra: surcharge
  -> add price: 50, extra: discount
  -> add extra: 1
rule surcharge: base * 2
rule discount: base * -1
rule totals: items -> sum items.total
"#,
    );
    let open = evaluate(&engine, "shop", data([("base", 3.into())]));
    assert_eq!(
        present_paths(&open, "totals"),
        ["items.1.extra", "items.2.extra", "items.6.price"]
    );
    let supplied = evaluate(
        &engine,
        "shop",
        data([
            ("base", 3.into()),
            ("items.1.extra", 4.into()),
            ("items.2.extra", 5.into()),
            ("items.6.price", 60.into()),
        ]),
    );
    for (row, total) in [(1, 14), (2, 25), (3, 36), (4, 46), (5, 47), (6, 61)] {
        assert_eq!(
            supplied.get(&format!("items.{row}.total")).expect("row"),
            total,
            "row {row}"
        );
    }
    assert_eq!(value(&supplied, "totals"), "229");
}
