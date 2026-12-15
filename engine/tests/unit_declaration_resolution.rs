#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn extension_with_no_new_units_uses_the_imported_parent_table() {
    let source = "spec exchange
data money: measure -> unit eur: 1 -> unit cent: 0.01

spec payroll
uses market: exchange
data salary: market.money -> minimum 0 market.eur
data wage: salary -> minimum 1 market.cent
rule payment: 125 wage.cent as salary.eur as number";
    assert_eq!(document::formatted(source, "payroll", "payment"), "1.25");
}

#[test]
fn reordered_factors_share_a_signature_after_qualification() {
    let message = document::load_planning_err(
        "spec shipping
data length: measure -> unit meter: 1
data mass: measure -> unit kilogram: 1
data moment: measure -> unit load_moment: meter * kilogram
data torque_mass: measure -> unit counterweight_moment: mass.kilogram * length.meter",
    );
    assert!(message.contains("ambiguous unit signature"), "{message}");
    assert!(message.contains("load_moment"), "{message}");
    assert!(message.contains("counterweight_moment"), "{message}");
}

#[test]
fn unknown_factor_names_its_compound_and_the_full_reference() {
    let message = document::load_planning_err(
        "spec rates
data money: measure -> unit eur: 1
data price: measure -> unit eur_per_tonne: eur / money.tonne",
    );
    assert!(message.contains("Unknown unit 'money.tonne'"), "{message}");
    assert!(message.contains("eur_per_tonne"), "{message}");
}

#[test]
fn range_suggestion_checks_both_unit_names_before_reporting_an_unnamed_type() {
    let message = document::load_planning_err(
        "spec freight
data mass: measure -> unit kilogram: 1
data band: measure range -> suggest 1 kilogram...3 tonne",
    );
    assert!(message.contains("Unknown unit 'tonne'"), "{message}");
}
