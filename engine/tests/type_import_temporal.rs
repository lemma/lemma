#![cfg(feature = "compiler")]

//! Type-only imports inherit the selected instant unless the import pins a version.
#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{data, Engine, Error, InputValue};
#[test]
fn qualified_data_import_pins_to_referenced_version() {
    let mut engine = Engine::new();

    engine
        .load((
            "finance.lemma",
            r#"
spec finance
data money: measure
 -> unit eur: 1.00
data base_price: 50.00 eur

spec finance 2025-07-01
data money: measure
 -> unit eur: 1.00
 -> unit usd: 0.91
data base_price: 75.00 eur
"#,
        ))
        .unwrap();

    engine
        .load((
            "shop.lemma",
            r#"
spec shop 2025-01-01
uses f: finance 2025-02-01
data money: f.money
data price: money
rule doubled: price * 2
"#,
        ))
        .unwrap();

    // Pin resolves finance v1 (eur only), works at any eval datetime.
    document::assert_amount(
        &engine
            .evaluate(
                "shop",
                "2025-03-01",
                data! {"price":InputValue::Amount("10.00".parse().unwrap(),"eur".into())},
            )
            .unwrap()["doubled"],
        "eur",
        20,
        1,
    );

    // Even after the boundary, the pin keeps us on v1 — still eur only.
    document::assert_amount(
        &engine
            .evaluate(
                "shop",
                "2025-09-01",
                data! {"price":InputValue::Amount("10.00".parse().unwrap(),"eur".into())},
            )
            .unwrap()["doubled"],
        "eur",
        20,
        1,
    );
}

// A pin freezes availability of units even when the caller selects a later date.
#[test]
fn qualified_data_import_rejects_unit_from_later_version() {
    let mut engine = Engine::new();

    engine
        .load((
            "finance.lemma",
            r#"
spec finance
data money: measure
 -> unit eur: 1.00
spec finance 2025-07-01
data money: measure
 -> unit eur: 1.00
 -> unit usd: 0.91"#,
        ))
        .unwrap();

    engine
        .load((
            "shop.lemma",
            r#"
spec shop 2025-01-01
uses f: finance 2025-02-01
data money: f.money
data price: money
rule doubled: price * 2
"#,
        ))
        .unwrap();

    // eur works: finance v1 has eur
    document::assert_amount(
        &engine
            .evaluate(
                "shop",
                "2025-03-01",
                data! {"price":InputValue::Amount("10.00".parse().unwrap(),"eur".into())},
            )
            .unwrap()["doubled"],
        "eur",
        20,
        1,
    );

    let error = engine
        .evaluate(
            "shop",
            "2025-09-01",
            data! {"price":InputValue::Amount("10.00".parse().unwrap(),"usd".into())},
        )
        .err()
        .expect("pinned unit unavailable");
    assert_eq!(
        error.to_string(),
        "invalid input at price: unknown or ambiguous unit"
    );
}

// Type-only uses inherit the caller selection even on an unranged spec.
#[test]
fn unranged_spec_with_type_only_dep_tracks_changed_interface() {
    let mut engine = Engine::new();

    engine
        .load((
            "units.lemma",
            r#"
spec units
data weight: measure
 -> unit kg: 1.00
spec units 2025-06-01
data weight: measure
 -> unit kg: 1.00
 -> unit lb: 2.205"#,
        ))
        .unwrap();

    engine
        .load((
            "warehouse.lemma",
            r#"
spec warehouse
uses units
data weight: units.weight
data item_weight: weight
rule heavy: item_weight > 100.0 kg
"#,
        ))
        .unwrap();
    engine.validate().unwrap();
    let input = || data! {"item_weight":InputValue::Amount(10.into(),"lb".into())};
    assert!(
        matches!(engine.evaluate("warehouse","2025-01-01",input()),Err(Error::InvalidValue{path,..}) if path=="item_weight")
    );
    let later = engine.evaluate("warehouse", "2025-06-01", input()).unwrap();
    assert_eq!(later["item_weight"].format(), Some("10 lb"));
}

// A type import and a value import select the same dependency version.
#[test]
fn mixed_spec_ref_and_data_import_to_same_dep() {
    let mut engine = Engine::new();

    engine
        .load((
            "finance.lemma",
            r#"
spec finance
data money: measure
 -> unit eur: 1.00
data base_price: 50.00 eur

spec finance 2025-07-01
data money: measure
 -> unit eur: 1.00
 -> unit usd: 0.91
data base_price: 75.00 eur
"#,
        ))
        .unwrap();

    engine
        .load((
            "shop.lemma",
            r#"
spec shop 2025-01-01
uses finance
uses ref: finance
data money: finance.money
data price: money
rule total: ref.base_price + price

spec shop 2025-07-01
uses finance
uses ref: finance
data money: finance.money
data price: money
rule total: ref.base_price + price
"#,
        ))
        .unwrap();

    // Before boundary: finance v1, base_price=50, only eur
    document::assert_amount(
        &engine
            .evaluate(
                "shop",
                "2025-03-01",
                data! {"price":InputValue::Amount("10.00".parse().unwrap(),"eur".into())},
            )
            .unwrap()["total"],
        "eur",
        60,
        1,
    );

    // After boundary: finance v2, base_price=75, eur+usd available
    document::assert_amount(
        &engine
            .evaluate(
                "shop",
                "2025-09-01",
                data! {"price":InputValue::Amount("10.00".parse().unwrap(),"eur".into())},
            )
            .unwrap()["total"],
        "eur",
        85,
        1,
    );

    // After boundary: usd must be available from the qualified `f.money` type.
    // unit usd 0.91: 1 USD = 0.91 EUR; 10 USD => 9.10 EUR.
    // 75 + 9.1 = 84.1 eur.
    document::assert_amount(
        &engine
            .evaluate(
                "shop",
                "2025-09-01",
                data! {"price":InputValue::Amount("10.00".parse().unwrap(),"usd".into())},
            )
            .unwrap()["total"],
        "eur",
        841,
        10,
    );
}

// Inline imports follow the selected finance version.
#[test]
fn inline_data_import_tracks_changed_unpinned_dep() {
    let mut engine = Engine::new();

    engine
        .load((
            "finance.lemma",
            r#"
spec finance
data money: measure
 -> unit eur: 1.00
data base_price: 50.00 eur

spec finance 2025-07-01
data money: measure
 -> unit eur: 1.00
 -> unit usd: 0.91
data base_price: 75.00 eur
"#,
        ))
        .unwrap();

    engine
        .load((
            "shop.lemma",
            r#"
spec shop 2025-01-01
uses finance
data price: finance.money
rule doubled: price * 2
"#,
        ))
        .unwrap();
    engine.validate().unwrap();
    let input = || data! {"price":InputValue::Amount(10.into(),"usd".into())};
    assert!(
        matches!(engine.evaluate("shop","2025-01-01",input()),Err(Error::InvalidValue{path,..}) if path=="price")
    );
    let later = engine.evaluate("shop", "2025-07-01", input()).unwrap();
    assert_eq!(later["price"].format(), Some("10 usd"));
}

// Qualified `uses` with explicit effective datetime pins resolution to that version.
#[test]
fn data_import_with_effective_datetime_pins_version() {
    let mut engine = Engine::new();

    engine
        .load((
            "finance.lemma",
            r#"
spec finance
data money: measure
 -> unit eur: 1.00
data base_price: 50.00 eur

spec finance 2025-07-01
data money: measure
 -> unit eur: 1.00
 -> unit usd: 0.91
data base_price: 75.00 eur
"#,
        ))
        .unwrap();

    // Pin `uses f: finance` to a date before the v2 boundary; even when evaluated
    // after 2025-07-01, only eur should be available.
    engine
        .load((
            "shop.lemma",
            r#"
spec shop 2025-01-01
uses f: finance 2025-03-01
data money: f.money
data price: money
rule doubled: price * 2
"#,
        ))
        .unwrap();

    // Evaluate after the finance boundary — but `uses f: finance 2025-03-01`
    // resolves finance v1 (eur only).
    document::assert_amount(
        &engine
            .evaluate(
                "shop",
                "2025-09-01",
                data! {"price":InputValue::Amount("10.00".parse().unwrap(),"eur".into())},
            )
            .unwrap()["doubled"],
        "eur",
        20,
        1,
    );
}

// Regression: qualified pin to early dep version must NOT silently bind to a
// later body. Two finance versions with incompatible types (v1=eur only,
// v2=eur+usd). Consumer pins to v1 via `uses f: finance 2025-02-01`.

#[test]
fn qualified_pin_must_not_leak_later_version_types() {
    let mut engine = Engine::new();

    engine
        .load((
            "finance.lemma",
            r#"
spec finance
data money: measure
 -> unit eur: 1.00
spec finance 2025-07-01
data money: measure
 -> unit eur: 1.00
 -> unit usd: 0.91"#,
        ))
        .unwrap();

    engine
        .load((
            "shop.lemma",
            r#"
spec shop 2025-01-01
uses f: finance 2025-02-01
data money: f.money
data price: money
rule doubled: price * 2
"#,
        ))
        .unwrap();

    let error = engine
        .evaluate(
            "shop",
            "2025-09-01",
            data! {"price":InputValue::Amount("10.00".parse().unwrap(),"usd".into())},
        )
        .err()
        .expect("pinned unit unavailable");
    assert_eq!(
        error.to_string(),
        "invalid input at price: unknown or ambiguous unit"
    );
}
