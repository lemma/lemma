//! Access: find, first, last, row dot, unless branch typing.

use crate::document;

use crate::lists::*;
#[test]
fn find_first_last() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
  -> add 89 eur, 120 eur, 64 eur
rule cheapest:
  fares -> last
rule dearest:
  fares -> sort desc -> first
rule second:
  fares -> find 2
"#,
    );
    let response = evaluate(&engine, "fares_card", Data::new());
    assert_eq!(value(&response, "cheapest"), "64 eur");
    assert_eq!(value(&response, "dearest"), "120 eur");
    assert_eq!(value(&response, "second"), "120 eur");
}

#[test]
fn first_last_on_empty_veto() {
    let engine = load_ok(
        r#"
spec fares_card
data money: measure
  -> unit eur: 1.00
data fares: money list
rule start:
  fares -> first
rule end:
  fares -> last
"#,
    );
    let response = evaluate(&engine, "fares_card", Data::new());
    assert_requirement(&response, "start", Requirement::ListNotEmpty);
    assert_requirement(&response, "end", Requirement::ListNotEmpty);
}

#[test]
fn row_dot_reads_field() {
    let engine = load_ok(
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
data ordered: menu_item.drink
rule selected_drink:
  menu -> find ordered
rule total:
  selected_drink.price
"#,
    );
    assert_eq!(
        value(
            &evaluate(
                &engine,
                "coffee_order",
                data([("ordered", InputValue::Text("espresso".into()))])
            ),
            "total"
        ),
        "2.5 eur"
    );
}

#[test]
fn parenthesised_find_then_dot() {
    let engine = load_ok(
        r#"
spec rate
data weight: measure
  -> unit kilogram: 1.00
data money: measure
  -> unit eur: 1.00
data band: weight range
data price: money
spec parcel
uses rate
data rates: rate list
  -> key band
  -> add band: 0 kilogram...2 kilogram, price: 4.95 eur
data parcel_weight: rate.weight
rule shipping:
  (rates -> find parcel_weight).price
"#,
    );
    assert_eq!(
        value(
            &evaluate(
                &engine,
                "parcel",
                data([(
                    "parcel_weight",
                    InputValue::Amount(1.into(), "kilogram".into())
                )])
            ),
            "shipping"
        ),
        "4.95 eur"
    );
}

#[test]
fn row_valued_rule_mixes_fixed_instance_with_find() {
    let engine = load_ok(
        r#"
spec menu_item
data drink: text
data price: measure
  -> unit eur: 1.00

spec coffee_order
uses featured: menu_item
  -> with drink: "mocha", price: 4.00 eur
uses menu_item
data menu: menu_item list
  -> key drink
  -> add drink: "espresso", price: 2.50 eur
data ordered: text
data special: boolean
rule selected:
  menu -> find ordered
  unless special then featured
rule price:
  selected.price
"#,
    );
    let response = evaluate(
        &engine,
        "coffee_order",
        data([
            ("ordered", InputValue::Text("espresso".into())),
            ("special", InputValue::Boolean(true)),
        ]),
    );
    assert_eq!(value(&response, "price"), "4 eur");
}

#[test]
fn a_rule_can_return_a_row_or_an_instance_of_another_spec() {
    let engine = load_ok(
        r#"
spec menu_item
data drink: text
rule label: drink
spec employee
data badge: number
data name: text
rule label: name
spec coffee_order
uses featured: employee
  -> with name: "Ada"
uses menu_item
data menu: menu_item list
  -> add drink: "espresso"
data special: boolean
rule selected:
  menu -> find 1
  unless special then featured
rule label: selected.label
"#,
    );
    for (special, label) in [(false, "espresso"), (true, "Ada")] {
        let response = evaluate(
            &engine,
            "coffee_order",
            lemma_engine::data! {"special": special},
        );
        assert_eq!(value(&response, "label"), label);
    }
}

#[test]
fn list_valued_rule_requires_same_key() {
    let code = r#"
spec rate
data band: text
data price: number
spec parcel
uses rate
data standard_rates: rate list
  -> key band
  -> add band: "light", price: 1
uses rate
data express_rates: rate list
  -> add band: "light", price: 2
data express: boolean
rule rates:
  standard_rates
  unless express then express_rates
"#;
    let err = document::load_planning_err(code);
    assert_eq!(err,"source-1.lemma:146..155: Property 'rate' is already declared. Rename the import to 'uses rate_spec: rate'.\nsource-1.lemma:58..67: First declaration");
    let single = code.replace("uses rate\ndata express_rates", "data express_rates");
    assert_eq!(
        document::load_planning_err(&single),
        "source-1.lemma:282..295: The branch returns a different data type from the rule."
    );
}

#[test]
fn vetoed_row_rule_vetoes_only_where_read() {
    let engine = load_ok(
        r#"
spec employee
data name: text
data salary: measure
  -> unit eur: 1.00
rule bonus:
  salary * 10%
  unless salary < 0 eur then veto "negative salary"
spec payroll
uses employee
data staff: employee list
  -> add name: "Ada", salary: 9000 eur
  -> add name: "Neg", salary: -1 eur
rule names:
  staff -> count
rule first_bonus:
  (staff -> first).bonus
rule last_bonus:
  (staff -> last).bonus
"#,
    );
    let response = evaluate(&engine, "payroll", Data::new());
    assert_eq!(value(&response, "names"), "2");
    assert_eq!(value(&response, "first_bonus"), "900 eur");
    assert_requirement(&response, "last_bonus", Requirement::Stated);
    assert_eq!(
        response["last_bonus"].violations()[0].message.as_deref(),
        Some("negative salary")
    );
}
