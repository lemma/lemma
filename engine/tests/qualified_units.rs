//! Qualify units: bare when unique in scope; local Type.unit; alias.unit /
//! alias.Type.unit (and nested import paths). Imported Type.unit alone is rejected.
//! A unit name may have several independent declarers; a bare use of it must be qualified.

#[path = "support/document.rs"]
pub mod document;

#[test]
fn import_alias_unit_resolves() {
    let code = r#"spec t
uses lemma std
rule r: 5 std.kilogram"#;
    assert_eq!(document::formatted(code, "t", "r"), "5 kilogram");
}

#[test]
fn as_import_alias_unit_converts() {
    let code = r#"spec t
uses lemma std
data x: 10 kilogram
rule r: x as std.gram"#;
    assert_eq!(document::formatted(code, "t", "r"), "10000 gram");
}

#[test]
fn compound_factor_import_alias_unit_binds() {
    let code = r#"spec t
uses lemma std
data money: measure
  -> unit eur: 1
data rate: measure
  -> unit eur_per_kg: eur/std.kilogram
rule cost: 2 eur_per_kg * 3 std.kilogram"#;
    assert_eq!(document::formatted(code, "t", "cost"), "6 eur");
}

#[test]
fn imported_type_unit_without_alias_rejected() {
    let msg = document::load_err(
        r#"spec t
uses lemma std
rule r: 5 mass.kilogram"#,
    );
    assert!(
        msg.contains("Unknown unit 'mass.kilogram'")
            || msg.contains("std.mass.kilogram")
            || msg.contains("std.kilogram"),
        "got: {msg}"
    );
}

#[test]
fn bare_unique_still_ok() {
    let code = r#"spec t
uses lemma std
rule a: 5 kilogram"#;
    assert_eq!(document::formatted(code, "t", "a"), "5 kilogram");
}

#[test]
fn three_segment_import_ok() {
    let code = r#"spec t
uses lemma std
rule c: 5 std.mass.kilogram"#;
    assert_eq!(document::formatted(code, "t", "c"), "5 kilogram");
}

#[test]
fn local_type_unit_ok() {
    let code = r#"spec t
data money: measure -> unit eur: 1
rule r: 5 money.eur"#;
    assert_eq!(document::formatted(code, "t", "r"), "5 eur");
}
const BAG_BESIDE_STDLIB: &str = r#"spec t
uses lemma std
data bag: measure -> unit kilogram: 999
data load: bag
data standard_mass: std.mass
rule load_total: load + 1 bag.kilogram
rule std_total: standard_mass + 2 std.mass.kilogram
rule gram_as_kilogram: 2000 gram as std.mass.kilogram
"#;
#[test]
fn typed_input_resolves_unit_against_its_own_type() {
    let data = lemma_engine::data! {
    "load":lemma_engine::InputValue::Amount(3.into(),"kilogram".into()),
    "standard_mass":lemma_engine::InputValue::Amount(1.into(),"kilogram".into())};
    let answer = document::load_ok(BAG_BESIDE_STDLIB)
        .evaluate("t", "2026-03-07", data)
        .expect("evaluate");
    assert_eq!(answer["load_total"].format(), Some("4 kilogram"));
    assert_eq!(answer["std_total"].format(), Some("3 kilogram"));
}

#[test]
fn qualified_as_target_converts_within_its_family() {
    let data = lemma_engine::data! {
    "load":lemma_engine::InputValue::Amount(3.into(),"kilogram".into()),
    "standard_mass":lemma_engine::InputValue::Amount(1.into(),"kilogram".into())};
    let answer = document::load_ok(BAG_BESIDE_STDLIB)
        .evaluate("t", "2026-03-07", data)
        .expect("evaluate");
    assert_eq!(answer["gram_as_kilogram"].format(), Some("2 kilogram"));
}

#[test]
fn bare_as_target_with_two_declarers_must_be_qualified() {
    let msg = document::load_err(
        r#"spec t
uses lemma std
data bag: measure -> unit kilogram: 999
rule r: 2000 gram as kilogram"#,
    );
    assert!(
        msg.contains("bag.kilogram") && msg.contains("std.mass.kilogram"),
        "got: {msg}"
    );
}

#[test]
fn adding_same_named_units_of_different_families_is_rejected() {
    let msg = document::load_err(
        r#"spec t
uses lemma std
data bag: measure -> unit kilogram: 999
rule r: 1 bag.kilogram + 1 std.mass.kilogram"#,
    );
    assert!(
        !msg.contains("BUG"),
        "cross-family add must be a planning Error, got: {msg}"
    );
}

#[test]
fn compound_unit_with_qualified_factor_binds_that_family() {
    let code = r#"spec t
uses lemma std
data money: measure -> unit eur: 1
data bag: measure -> unit kilogram: 999
data bag_price: measure -> unit eur_per_bag_kilogram: eur/bag.kilogram
data mass_price: measure -> unit eur_per_kilogram: eur/std.mass.kilogram
rule bag_cost: 2 eur_per_bag_kilogram * 3 bag.kilogram
rule mass_cost: 2 eur_per_kilogram * 3 std.mass.kilogram"#;
    let plan = document::load_ok(code)
        .plan("t", "2026-03-07")
        .expect("plan");
    assert_eq!(document::formatted(code, "t", "bag_cost"), "6 eur");
    assert_eq!(document::formatted(code, "t", "mass_cost"), "6 eur");
    assert_eq!(plan.measure_name("bag_cost"), Some("money"));
}

#[test]
fn qualified_hour_spelling_matches_bare_hour_signature() {
    let message = document::load_err(
        r#"spec t
uses lemma std
data money: measure
  -> unit eur: 1
data rate_a: measure
  -> unit eur_per_hour: eur/hour
data rate_b: measure
  -> unit pay: eur/std.duration.hour
"#,
    );
    assert!(message.contains("ambiguous unit signature"), "{message}");
    assert!(message.contains("eur_per_hour"), "{message}");
    assert!(message.contains("pay"), "{message}");
}

#[test]
fn same_qualified_kilogram_declared_twice_is_one_signature() {
    let message = document::load_err(
        r#"spec t
uses lemma std
data money: measure
  -> unit eur: 1
data bag: measure
  -> unit kilogram: 999
data price_a: measure
  -> unit per_a: eur/bag.kilogram
data price_b: measure
  -> unit per_b: eur/bag.kilogram
"#,
    );
    assert!(message.contains("ambiguous unit signature"), "{message}");
    assert!(message.contains("per_a"), "{message}");
    assert!(message.contains("per_b"), "{message}");
    assert!(!message.contains("std.mass.kilogram"), "{message}");
}

#[test]
fn compound_unit_with_ambiguous_bare_factor_must_be_qualified() {
    let msg = document::load_err(
        r#"spec t
uses lemma std
data money: measure -> unit eur: 1
data bag: measure -> unit kilogram: 999
data price: measure -> unit eur_per_kilogram: eur/kilogram"#,
    );
    assert!(
        msg.contains("bag.kilogram") && msg.contains("std.mass.kilogram"),
        "got: {msg}"
    );
}
const SQUARED_MASS: &str = r#"spec area_mass
uses lemma std
data squared_mass: measure -> unit kilogram_squared: kilogram^2
"#;
#[test]
fn cross_family_product_is_not_promoted_by_shared_bare_signature() {
    let same = format!(
        "{SQUARED_MASS}
spec t
uses lemma std
uses area_mass
data bag: measure -> unit kilogram: 999
rule same: 1 std.mass.kilogram * 1 std.mass.kilogram"
    );
    let plan = document::load_ok(&same)
        .plan("t", "2026-03-07")
        .expect("plan");
    assert_eq!(plan.measure_name("same"), Some("squared_mass"));

    for rule in [
        "rule mixed: 1 bag.kilogram * 1 std.mass.kilogram",
        "rule mixed: (1 bag.kilogram * 1 std.mass.kilogram) as kilogram_squared",
    ] {
        document::load_planning_err(&format!(
            "{SQUARED_MASS}
spec t
uses lemma std
uses area_mass
data bag: measure -> unit kilogram: 999
{rule}"
        ));
    }
}

#[test]
fn import_alias_unit_still_ok_beside_local_clash() {
    let code = r#"spec t
uses lemma std
data bag: measure -> unit kilogram: 999
rule sugar: 1 std.kilogram
rule local: 1 bag.kilogram"#;
    let plan = document::load_ok(code)
        .plan("t", "2026-03-07")
        .expect("plan");
    assert_eq!(plan.measure_name("sugar"), Some("mass"));
    assert_eq!(plan.measure_name("local"), Some("bag"));
}

#[test]
fn as_extension_unit() {
    let code = r#"spec t
data money_a: measure -> unit eur: 1
data money_b: money_a -> minimum 0 eur
data x: 10 eur
rule r: x as money_b.eur"#;
    let display = document::formatted(code, "t", "r");
    assert_eq!(display, "10 eur");
}

#[test]
fn local_second_beside_stdlib_duration_qualifies_at_use() {
    let code = r#"spec t
uses lemma std
data tick: measure -> unit second: 1
rule local: 5 tick.second
rule stdlib: 5 std.duration.second
rule alias_unit: 5 std.second"#;
    let plan = document::load_ok(code)
        .plan("t", "2026-03-07")
        .expect("plan");
    assert_eq!(plan.measure_name("local"), Some("tick"));
    assert_eq!(plan.measure_name("stdlib"), Some("duration"));
    assert_eq!(plan.measure_name("alias_unit"), Some("duration"));
    let error = document::plan_all(
        &mut lemma_engine::Engine::new(),
        r#"spec t
uses lemma std
data tick: measure -> unit second: 1
rule r: 5 second"#,
    )
    .expect_err("ambiguous second");
    let lemma_engine::Error::Source { message, .. } = error else {
        panic!("expected a unit ambiguity, got {error:?}")
    };
    assert_eq!(
        message,
        "ambiguous unit second, use tick.second or std.duration.second"
    );
}

#[test]
fn dep_later_slice_second_kilogram_declarer_qualifies_at_use() {
    let mut engine = lemma_engine::Engine::new();
    engine
        .load((
            "b.lemma",
            r#"
spec B 2025-01-01
data mass: measure
  -> unit kilogram: 1

spec B 2025-07-01
data mass: measure
  -> unit kilogram: 1
data bag: measure
  -> unit kilogram: 999
rule packed: 5 bag.kilogram
"#,
        ))
        .expect("load");
    let plan = engine.plan("B", "2025-08-01").expect("plan");
    assert_eq!(plan.measure_name("packed"), Some("bag"));
    let answer = plan.evaluate(lemma_engine::data! {}).expect("evaluate");
    assert_eq!(answer["packed"].format(), Some("5 kilogram"));
}
