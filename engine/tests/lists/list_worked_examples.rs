//! Worked examples from cli/documentation/mcp/design/lists.md, verbatim.

use crate::document;

use crate::lists::*;

const COFFEE_ORDER: &str = r#"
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
  -> with drink: "latte",    price: 3.50 eur

data ordered: menu_item.drink
data quantity: number


rule selected_drink:
  menu -> find ordered

rule total:
  selected_drink.price * quantity

rule cheapest:
  menu -> min price
"#;

const PARCEL: &str = r#"
spec rate

data weight: measure
  -> unit kilogram: 1.00

data money: measure
  -> unit eur: 1.00
data band:  weight range
data price: money


spec parcel_shipping

uses rate
data standard_rates: rate list
  -> key band
  -> with band: 0 kilogram...2 kilogram,     price: 4.95 eur
  -> with band: 2 kilogram...10 kilogram,    price: 6.95 eur
  -> with band: 10 kilogram...23 kilogram,   price: 13.95 eur
data express_rates: rate list
  -> key band
  -> with band: 0 kilogram...2 kilogram,     price: 9.95 eur
  -> with band: 2 kilogram...10 kilogram,    price: 12.95 eur
  -> with band: 10 kilogram...23 kilogram,   price: 19.95 eur

data parcel_weight: rate.weight
data express:       boolean


rule rates:
  standard_rates
  unless express then express_rates

rule shipping_cost:
  (rates -> find parcel_weight).price
"#;

const FREIGHT: &str = r#"
spec freight_rate

data weight: measure
  -> unit kilogram: 1.00

data volume: measure
  -> unit liter: 1.00

data money: measure
  -> unit eur: 1.00
data band:        weight range
data volume_band: volume range
data price:       money


spec freight

uses freight_rate
data rates: freight_rate list
  -> key band, volume_band
  -> with band: 0 kilogram...5 kilogram,    volume_band: 0 liter...2 liter,    price: 6.95 eur
  -> with band: 0 kilogram...5 kilogram,    volume_band: 2 liter...20 liter,   price: 9.95 eur
  -> with band: 5 kilogram...20 kilogram,   volume_band: 0 liter...20 liter,   price: 14.95 eur

data parcel_weight: freight_rate.weight
data parcel_volume: freight_rate.volume


rule shipping_cost:
  (rates -> find parcel_weight, parcel_volume).price
"#;

const PAYROLL: &str = r#"
spec employee

data name: text
data salary: measure
  -> unit eur: 1.00

rule bonus:
  salary * 10%


spec payroll

uses employee
data staff: employee list
  -> with name: "Ada",   salary: 9000 eur
  -> with name: "Grace", salary: 9500 eur


rule total_bonus:
  staff -> sum bonus

rule top_bonus:
  (staff -> sort salary desc -> first).bonus
"#;

const INCOME_TAX: &str = r#"
spec tax_bracket

uses finance

data income: finance.money
data band:   finance.money range
data rate:   ratio


rule taxable:
  band as eur
  unless income < upper band  then income - lower band
  unless income <= lower band then 0 eur

rule tax:
  taxable * rate


spec income_tax

uses finance

data income: finance.money

uses tax_bracket
data brackets: tax_bracket list
  -> with band: 0 eur...38000 eur,       rate: 36%,  income: income
  -> with band: 38000 eur...76000 eur,   rate: 37%,  income: income


rule tax:
  brackets -> sum tax
"#;

const FINANCE: &str = r#"
spec finance
data money: measure
  -> unit eur: 1.00
"#;
#[test]
fn coffee_order() {
    let engine = load_ok(COFFEE_ORDER);
    let response = evaluate(
        &engine,
        "coffee_order",
        data([
            ("ordered", InputValue::Text("espresso".into())),
            ("quantity", InputValue::Integer(2)),
        ]),
    );
    assert_eq!(value(&response, "total"), "5 eur");
    assert_eq!(value(&response, "cheapest"), "2.5 eur");
}

#[test]
fn parcel_shipping() {
    let engine = load_ok(PARCEL);
    let standard = evaluate(
        &engine,
        "parcel_shipping",
        data([
            (
                "parcel_weight",
                InputValue::Amount(1.into(), "kilogram".into()),
            ),
            ("express", InputValue::Boolean(false)),
        ]),
    );
    assert_eq!(value(&standard, "shipping_cost"), "4.95 eur");
    let express = evaluate(
        &engine,
        "parcel_shipping",
        data([
            (
                "parcel_weight",
                InputValue::Amount(1.into(), "kilogram".into()),
            ),
            ("express", InputValue::Boolean(true)),
        ]),
    );
    assert_eq!(value(&express, "shipping_cost"), "9.95 eur");
}

#[test]
fn dropping_key_from_express_rates_is_planning_error() {
    let code = r#"
spec rate
data band: text
data price: number
spec parcel_shipping
uses rate
data standard_rates: rate list
  -> key band
  -> with band: "light", price: 1
uses rate
data express_rates: rate list
  -> with band: "light", price: 2
data express: boolean
rule rates:
  standard_rates
  unless express then express_rates
"#;
    let err = document::load_planning_err(code);
    assert_eq!(err,"source-1.lemma:156..165: duplicate member rate. Rename the import to 'uses rate_spec: rate'.");
    let single = code.replace("uses rate\ndata express_rates", "data express_rates");
    assert_eq!(
        document::load_planning_err(&single),
        "source-1.lemma:293..306: branch result differs from the rule type"
    );
}

#[test]
fn freight_rejects_a_second_range_key() {
    let code = FREIGHT;
    let mut engine = Engine::new();
    engine.load(code).expect("comma-separated key");
    let err = engine
        .evaluate(
            "freight",
            "2026",
            "2026",
            data([
                (
                    "parcel_weight",
                    InputValue::Amount(4.into(), "kilogram".into()),
                ),
                (
                    "parcel_volume",
                    InputValue::Amount(1.into(), "liter".into()),
                ),
            ]),
        )
        .err()
        .expect("two range fields");
    let lemma_engine::Error::Source { at, message } = err else {
        panic!("{err}")
    };
    assert_eq!(message, "second range key volume_band");
    assert_eq!(&code[at.start..at.end], "-> key band, volume_band");
}

#[test]
fn payroll() {
    let engine = load_ok(PAYROLL);
    let response = evaluate(&engine, "payroll", Data::new());
    assert_eq!(value(&response, "total_bonus"), "1850 eur");
    assert_eq!(value(&response, "top_bonus"), "950 eur");
}

#[test]
fn income_tax() {
    let engine = crate::lists::load_files(&[("finance.lemma", FINANCE), ("tax.lemma", INCOME_TAX)]);
    let response = evaluate(
        &engine,
        "income_tax",
        data([("income", InputValue::Amount(40000.into(), "eur".into()))]),
    );
    assert_eq!(value(&response, "tax"), "14420 finance.money.eur");
}
