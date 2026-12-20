#![cfg(feature = "compiler")]

//! Type identity must include the declaring spec version.
//!
//! Two pins to different versions of a measure type are different families.
//! Mixing their values is a planning Error. Same version via two pins shares
//! one family. Unpinned interface drift ignores version in the family key.

#[path = "support/document.rs"]
pub mod document;

use document::load_ok;
use lemma_engine::{data, InputValue};
fn assert_unit_type_error(code: &str) {
    let error = document::plan_all(&mut lemma_engine::Engine::new(), code)
        .expect_err("incompatible pinned units");
    let lemma_engine::Error::Admission(lemma_engine::runtime::LoadError::Rejected(reports)) = error
    else {
        panic!("expected a unit type error, got {error}")
    };
    let [report] = reports.as_slice() else {
        panic!("expected one type error")
    };
    assert!(matches!(
        report.report.rejection,
        lemma_engine::core::plan::reports::Rejection::Typing
    ));
    assert_eq!(report.span.file, "source-1.lemma");
    assert_eq!(
        &code[report.span.start..report.span.end],
        "data money: measure\n  -> unit eur: 1"
    );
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
    assert_eq!(msg,"source-1.lemma:223..228: anonymous intermediate at rule boundary: choose a unit from a.money or b.money");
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
    document::assert_amount(&engine.evaluate("report","2024-07-01",data!{"x":InputValue::Amount(10.into(),"eur".into()), "y":InputValue::Amount(5.into(),"eur".into())}).unwrap()["total"],"eur",15,1);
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
    document::assert_amount(&engine.evaluate("bag","2024-01-01",data!{"bag_weight":InputValue::Amount(2.into(),"kg".into()), "std_weight":InputValue::Amount(3.into(),"kilogram".into())}).unwrap()["bag_total"],"kg",3,1);
    document::assert_amount(&engine.evaluate("bag","2024-01-01",data!{"bag_weight":InputValue::Amount(2.into(),"kg".into()), "std_weight":InputValue::Amount(3.into(),"kilogram".into())}).unwrap()["std_total"],"kilogram",4,1);
}

#[test]
fn independent_root_declarations_can_replace_their_measure_tables() {
    let mut engine = lemma_engine::Engine::new();
    engine.load("spec pricing 2024\ndata money: measure\n  -> unit eur: 1\nspec pricing 2025\ndata money: measure\n  -> unit usd: 1").unwrap();
    let plan = engine.plan("pricing", "2024").unwrap();
    assert_eq!(plan.show().declaration.name, "pricing");
}
