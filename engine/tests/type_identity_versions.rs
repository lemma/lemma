#![cfg(feature = "compiler")]

//! Pinned measures share a family through a common unit with the same scale.
//! An unpinned reference must also have a compatible interface across selections.

#[path = "support/document.rs"]
pub mod document;

use document::load_ok;
use lemma_engine::{data, InputValue};
fn assert_unit_type_error(code: &str) {
    let error = document::plan_all(&mut lemma_engine::Engine::new(), code)
        .expect_err("incompatible pinned units");
    let lemma_engine::Error::Source(issue) = error else {
        panic!("expected a source error, got {error}")
    };
    let at = issue.source.unwrap();
    let message = issue.message;
    assert_eq!(at.file, "source-1.lemma");
    match &code[at.start..at.end] {
        "x as usd" => assert!(
            message.starts_with(
                "Cannot convert 'x as usd': units belong to different measure families"
            ),
            "{message}"
        ),
        "x > y" => assert_eq!(message, "Cannot compare unrelated measures x and y."),
        expr => panic!("error at unexpected expression {expr}"),
    }
}

#[test]
fn pinned_versions_different_base_units_cannot_add() {
    let msg = document::load_err(
        r#"
spec pricing 2024-01-01
data money: measure
  -> unit eur: 1

spec pricing 2025-01-01
data money: measure
  -> unit usd: 1

spec report
uses a: pricing 2024
uses b: pricing 2025
data x: a.money
data y: b.money
rule total: x + y
"#,
    );
    assert_eq!(
        msg,
        "source-1.lemma:223..228: Cannot add unrelated measures: x and y."
    );
}

#[test]
fn pinned_versions_different_base_units_cannot_compare() {
    assert_unit_type_error(
        r#"
spec pricing 2024-01-01
data money: measure
  -> unit eur: 1

spec pricing 2025-01-01
data money: measure
  -> unit usd: 1

spec report
uses a: pricing 2024
uses b: pricing 2025
data x: a.money
data y: b.money
rule bigger: x > y
"#,
    );
}

#[test]
fn pinned_versions_cannot_convert_across_families() {
    assert_unit_type_error(
        r#"
spec pricing 2024-01-01
data money: measure
  -> unit eur: 1

spec pricing 2025-01-01
data money: measure
  -> unit usd: 1

spec report
uses a: pricing 2024
uses b: pricing 2025
data x: a.money
rule in_usd: x as usd
"#,
    );
}

// Two pins that land on the same version share one family.
#[test]
fn same_version_via_two_pins_shares_family() {
    let engine = load_ok(
        r#"
spec pricing 2024-01-01
data money: measure
  -> unit eur: 1

spec report
uses a: pricing 2024-03-01
uses b: pricing 2024-06-01
data x: a.money
data y: b.money
rule total: x + y
"#,
    );
    document::assert_amount(&engine.evaluate("report","2024-07-01","2024-07-01", data!{"x":InputValue::Amount(10.into(),"eur".into()), "y":InputValue::Amount(5.into(),"eur".into())}).unwrap()["total"],"eur",15,1);
}

#[test]
fn unpinned_identical_versions_no_false_drift() {
    let engine = load_ok(
        r#"
spec pricing 2024-01-01
data money: measure
  -> unit eur: 1

spec pricing 2025-01-01
data money: measure
  -> unit eur: 1

spec report 2024-01-01
uses p: pricing
data x: p.money
rule doubled: x * 2
"#,
    );
    document::assert_amount(
        &engine
            .evaluate(
                "report",
                "2024-06-01",
                "2024-06-01",
                data! {"x":InputValue::Amount(10.into(),"eur".into())},
            )
            .unwrap()["doubled"],
        "eur",
        20,
        1,
    );
    document::assert_amount(
        &engine
            .evaluate(
                "report",
                "2025-06-01",
                "2025-06-01",
                data! {"x":InputValue::Amount(10.into(),"eur".into())},
            )
            .unwrap()["doubled"],
        "eur",
        20,
        1,
    );
}

// Unpinned consumer spanning versions that change a unit: interface drift Error.
#[test]
fn unpinned_changed_unit_is_rejected() {
    let error = document::load_planning_err(
        r#"
spec pricing 2024-01-01
data money: measure
  -> unit eur: 1

spec pricing 2025-01-01
data money: measure
  -> unit usd: 1

spec report 2024-01-01
uses p: pricing
data x: p.money
rule doubled: x * 2
"#,
    );
    assert!(error.contains("common constraints on money"), "{error}");
}

// Local mass must not steal units from an imported type named mass.
#[test]
fn local_mass_extension_does_not_claim_imported_kilogram() {
    let engine = load_ok(
        r#"
spec std
data mass: measure
  -> unit kilogram: 1
  -> unit gram: 0.001

spec bag
uses s: std
data mass: measure
  -> unit kg: 1
data bag_weight: mass
data std_weight: s.mass
rule bag_total: bag_weight + 1 kg
rule std_total: std_weight + 1 kilogram
"#,
    );
    document::assert_amount(&engine.evaluate("bag","2024-01-01","2024-01-01", data!{"bag_weight":InputValue::Amount(2.into(),"kg".into()), "std_weight":InputValue::Amount(3.into(),"kilogram".into())}).unwrap()["bag_total"],"kg",3,1);
    document::assert_amount(&engine.evaluate("bag","2024-01-01","2024-01-01", data!{"bag_weight":InputValue::Amount(2.into(),"kg".into()), "std_weight":InputValue::Amount(3.into(),"kilogram".into())}).unwrap()["std_total"],"kilogram",4,1);
}

#[test]
fn independent_root_declarations_can_replace_their_measure_tables() {
    let mut engine = lemma_engine::Engine::new();
    engine.load("spec pricing 2024\ndata money: measure\n  -> unit eur: 1\nspec pricing 2025\ndata money: measure\n  -> unit usd: 1").unwrap();
    let plan = engine.plan("pricing").unwrap();
    assert_eq!(plan.show("2024").unwrap().declaration.name, "pricing");
}

#[test]
fn shared_scales_connect_pinned_tables_through_a_third_version() {
    let source = "spec pricing 2024
data money: measure -> unit eur: 1
spec pricing 2025
data money: measure -> unit eur: 1 -> unit cent: 0.01
spec pricing 2026
data money: measure -> unit cent: 0.01
spec report
uses original: pricing 2024
uses current: pricing 2026
uses transition: pricing 2025
rule total: (1 original.eur + 25 current.cent) as transition.money.cent";
    assert_eq!(
        document::formatted(source, "report", "total"),
        "125 transition.money.cent"
    );
}
