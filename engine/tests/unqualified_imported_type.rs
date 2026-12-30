#![cfg(feature = "compiler")]

//! Imported types need the alias: `data age: units.calendar`.
//! A bare name that an import declares is a planning Error naming that alias.

#[path = "support/document.rs"]
pub mod document;

use document::load_ok;
use lemma_engine::{data, Engine, InputValue};
#[test]
fn bare_imported_type_errors_naming_alias() {
    let joined = document::load_err(
        r#"spec test
uses lemma units
data age: calendar
rule value: age as year"#,
    );
    assert_eq!(
        joined,
        "source-1.lemma:27..45: Unknown data type 'calendar'."
    );
}

#[test]
fn bare_imported_type_error_reported_once_when_spec_is_imported() {
    let mut engine = Engine::new();
    engine
        .load((
            "production.lemma",
            r#"spec production
uses lemma units
data material_weight: mass
rule heavy: material_weight > 0 kilogram

spec manufacturing
uses production
rule ok: production.heavy"#,
        ))
        .unwrap();
    let error = engine
        .plan("manufacturing")
        .err()
        .expect("bare imported type");
    assert_eq!(
        error.to_string(),
        "production.lemma:33..59: Unknown data type 'mass'."
    );
}

#[test]
fn imported_type_with_constraints_needs_alias() {
    let code = r#"spec test
uses lemma units
data age: units.calendar -> minimum 1 year
rule value: age as year"#;
    let engine = load_ok(code);
    let data = data! {"age":InputValue::Amount("36".parse().unwrap(),"month".into())};
    let result = engine.evaluate("test", "2026", "2026", data).unwrap()["value"]
        .format()
        .unwrap()
        .to_owned();
    assert_eq!(result, "3 year");
}

#[test]
fn imported_type_range_needs_alias() {
    let code = r#"spec test
uses lemma units
data span: units.calendar range
rule value: span"#;
    document::load_ok(code);
}

#[test]
fn bare_imported_type_from_two_imports_lists_both_aliases() {
    let lib_a = r#"spec lib_a
data duration: measure
  -> unit second: 1
  -> unit minute: 60"#;
    let lib_b = r#"spec lib_b
data duration: measure
  -> unit tick: 1"#;
    let consumer = r#"spec consumer
uses lib_a
uses lib_b
data elapsed: duration
rule value: elapsed"#;

    let mut engine = Engine::new();
    engine.load(("lib_a.lemma", lib_a)).unwrap();
    engine.load(("lib_b.lemma", lib_b)).unwrap();
    engine.load(("consumer.lemma", consumer)).unwrap();
    let error = engine.plan("consumer").err().expect("bare imported type");
    assert_eq!(
        error.to_string(),
        "consumer.lemma:36..58: Unknown data type 'duration'."
    );
}

// ---------------------------------------------------------------------------
// 5. Local typedef shadows imported type (existing behavior)
// ---------------------------------------------------------------------------
#[test]
fn unqualified_type_shadowed_by_local_typedef() {
    let code = r#"spec test
uses lemma units
data length: measure
  -> unit span: 1
  -> unit rod: 16.5
data height: length
rule value: height as rod"#;
    let engine = load_ok(code);
    let data = data! {"height":InputValue::Amount("33".parse().unwrap(),"span".into())};
    let result = engine.evaluate("test", "2026", "2026", data).unwrap()["value"]
        .format()
        .unwrap()
        .to_owned();
    assert_eq!(result, "2 rod");
}

// ---------------------------------------------------------------------------
// 6. Import alias name still errors (regression guard)
// ---------------------------------------------------------------------------
#[test]
fn unqualified_type_import_alias_still_errors() {
    let code = r#"spec test
uses lemma units
data x: units
rule r: x"#;
    let joined = document::load_err(code);
    assert_eq!(
        joined,
        "source-1.lemma:27..40: 'units' does not declare data."
    );
}

// ---------------------------------------------------------------------------
// 7. Unknown name still errors (regression guard)
// ---------------------------------------------------------------------------
#[test]
fn unqualified_type_still_errors_when_no_import_has_it() {
    let code = r#"spec test
uses lemma units
data x: nonexistent
rule r: x"#;
    let joined = document::load_err(code);
    assert_eq!(
        joined,
        "source-1.lemma:27..46: Unknown data type 'nonexistent'."
    );
}

// ---------------------------------------------------------------------------
// 8. Qualified form still works (regression guard)
// ---------------------------------------------------------------------------
#[test]
fn qualified_form_still_works() {
    let code = r#"spec test
uses lemma units
data age: units.calendar
rule value: age as year"#;
    let engine = load_ok(code);
    let data = data! {"age":InputValue::Amount("36".parse().unwrap(),"month".into())};
    let result = engine.evaluate("test", "2026", "2026", data).unwrap()["value"]
        .format()
        .unwrap()
        .to_owned();
    assert_eq!(result, "3 year");
}

// ---------------------------------------------------------------------------
// Local type with the same name as an imported type
// ---------------------------------------------------------------------------

const PRICING_AND_SHOP: &str = r#"
spec pricing
data money: measure
  -> unit eur: 1.00

spec shop
uses pricing
data money: measure
  -> unit usd: 1.00
  -> unit cent: 0.01
"#;

#[test]
fn imported_unit_stays_in_scope_beside_same_named_local_type() {
    let engine = load_ok(format!("{PRICING_AND_SHOP}rule fee: 5 eur\n"));
    assert_eq!(
        engine.evaluate("shop", "2026", "2026", data! {}).unwrap()["fee"]
            .format()
            .unwrap()
            .to_owned(),
        "5 eur"
    );
}

#[test]
fn qualified_imported_type_beside_same_named_local_type_binds_its_units() {
    let engine = load_ok(format!(
        "{PRICING_AND_SHOP}data fee: pricing.money\n  -> default 5 eur\nrule out: fee\n"
    ));
    assert_eq!(
        engine.evaluate("shop", "2026", "2026", data! {}).unwrap()["out"]
            .format()
            .unwrap()
            .to_owned(),
        "5 eur"
    );
}

#[test]
fn same_named_local_and_imported_types_are_distinct_families() {
    let joined = document::load_err(format!(
        "{PRICING_AND_SHOP}data a: pricing.money\n  -> default 5 eur\ndata b: money\n  -> default 3 usd\nrule s: a + b\n"
    ));
    assert_eq!(
        joined,
        "source-1.lemma:221..226: Cannot add unrelated measures: a and b."
    );
}

#[test]
fn local_unit_conversion_ignores_same_named_imported_family() {
    let engine = load_ok(format!("{PRICING_AND_SHOP}rule c: 250 cent as usd\n"));
    assert_eq!(
        engine.evaluate("shop", "2026", "2026", data! {}).unwrap()["c"]
            .format()
            .unwrap()
            .to_owned(),
        "2.5 usd"
    );
}

// ---------------------------------------------------------------------------
// Bug: qualified parent first segment must be a uses alias (not bare spec name)
// ---------------------------------------------------------------------------

#[test]
fn qualified_parent_without_uses_is_error() {
    let joined = document::load_err(
        r#"
spec a
data x: number

spec c
data zz: a.x
rule z: zz
"#,
    );
    assert_eq!(
        joined,
        "source-1.lemma:31..43: Unknown spec or row list 'a'."
    );
}

#[test]
fn qualified_parent_with_matching_uses_alias_ok() {
    let engine = load_ok(
        r#"
spec a
data x: number
  -> minimum 4

spec c
uses a
data zz: a.x
rule z: zz
"#,
    );
    let data = data! {"zz":5};
    assert_eq!(
        engine.evaluate("c", "2026", "2026", data).unwrap()["z"]
            .format()
            .unwrap()
            .to_owned(),
        "5"
    );
}

#[test]
fn qualified_parent_with_explicit_uses_alias_ok() {
    let engine = load_ok(
        r#"
spec a
data x: number

spec c
uses foo: a
data zz: foo.x
rule z: zz
"#,
    );
    let data = data! {"zz":5};
    assert_eq!(
        engine.evaluate("c", "2026", "2026", data).unwrap()["z"]
            .format()
            .unwrap()
            .to_owned(),
        "5"
    );
}

#[test]
fn qualified_parent_target_name_instead_of_uses_alias_is_error() {
    let joined = document::load_err(
        r#"
spec a
data x: number

spec c
uses foo: a
data zz: a.x
rule z: zz
"#,
    );
    assert_eq!(
        joined,
        "source-1.lemma:43..55: Unknown spec or row list 'a'."
    );
}
