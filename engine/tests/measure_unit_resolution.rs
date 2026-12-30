#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn bare_eur_binds_money_not_price() {
    let plan = document::load_ok(
        r#"spec test
data money: measure -> unit eur: 1
data price: money -> minimum 1 eur
rule bare: 5 eur
rule qualified: 5 price.eur
"#,
    )
    .plan("test")
    .unwrap();
    assert_eq!(plan.measure_name("2026", "bare"), Some("money"));
    assert_eq!(plan.measure_name("2026", "qualified"), Some("price"));
    assert_eq!(
        plan.bounds("2026", "price").unwrap()[0].to_string(),
        "minimum: 1 eur"
    );
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(a["qualified"].format(), Some("5 eur"));
}

#[test]
fn cast_as_price_eur_binds_price() {
    let plan = document::load_ok(
        r#"spec test
data money: measure -> unit eur: 1
data price: money -> minimum 1 eur
data x: 10 eur
rule r: x as price.eur
"#,
    )
    .plan("test")
    .unwrap();
    assert_eq!(plan.measure_name("2026", "r"), Some("price"));
    assert_eq!(
        plan.bounds("2026", "price").unwrap()[0].to_string(),
        "minimum: 1 eur"
    );
}

#[test]
fn bare_eur_cast_as_extension() {
    let plan = document::load_ok(
        r#"spec test
data money_a: measure -> unit eur: 1
data money_b: money_a -> minimum 1 eur
rule r: 5 eur as money_b.eur
"#,
    )
    .plan("test")
    .unwrap();
    assert_eq!(plan.measure_name("2026", "r"), Some("money_b"));
    assert_eq!(
        plan.bounds("2026", "money_b").unwrap()[0].to_string(),
        "minimum: 1 eur"
    );
}

#[test]
fn bare_kilogram_binds_stdlib_mass() {
    let plan = document::load_ok(
        r#"spec test
uses lemma units
data weight: units.mass -> minimum 1 kilogram
rule bare: 5 kilogram
rule qualified: 5 weight.kilogram
"#,
    )
    .plan("test")
    .unwrap();
    assert_eq!(plan.measure_name("2026", "bare"), Some("mass"));
    assert_eq!(plan.measure_name("2026", "qualified"), Some("weight"));
    assert_eq!(
        plan.bounds("2026", "weight").unwrap()[0].to_string(),
        "minimum: 1 kilogram"
    );
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(a["qualified"].format(), Some("5 kilogram"));
}

#[test]
fn new_kg_binds_weight_inherited_kilogram_binds_mass() {
    let plan = document::load_ok(
        r#"spec test
uses lemma units
data weight: units.mass -> unit kg: 1
rule new_unit: 5 kg
rule inherited_bare: 5 kilogram
rule inherited_qualified: 5 weight.kilogram
"#,
    )
    .plan("test")
    .unwrap();
    assert_eq!(plan.measure_name("2026", "new_unit"), Some("weight"));
    assert_eq!(plan.measure_name("2026", "inherited_bare"), Some("mass"));
    assert_eq!(
        plan.measure_name("2026", "inherited_qualified"),
        Some("weight")
    );
}

#[test]
fn units_mass_kilogram_binds_stdlib_mass() {
    let plan = document::load_ok(
        r#"spec test
uses lemma units
data weight: units.mass -> minimum 1 kilogram
rule r: 5 units.mass.kilogram
"#,
    )
    .plan("test")
    .unwrap();
    assert_eq!(plan.measure_name("2026", "r"), Some("mass"));
}

#[test]
fn two_local_eur_declarers_qualify_at_use() {
    let plan = document::load_ok(
        r#"spec test
data money_a: measure -> unit eur: 1
data money_b: measure -> unit eur: 2
rule a: 5 money_a.eur
rule b: 5 money_b.eur
"#,
    )
    .plan("test")
    .unwrap();
    assert_eq!(plan.measure_name("2026", "a"), Some("money_a"));
    assert_eq!(plan.measure_name("2026", "b"), Some("money_b"));
}

#[test]
fn bare_eur_with_two_local_declarers_must_be_qualified() {
    assert_eq!(
        document::load_err(
            r#"spec test
data money_a: measure -> unit eur: 1
data money_b: measure -> unit eur: 2
rule r: 5 eur
"#
        ),
        "source-1.lemma:92..97: ambiguous unit eur, use money_a.eur or money_b.eur"
    );
}

#[test]
fn local_kilogram_beside_stdlib_qualifies_at_use() {
    let plan = document::load_ok(
        r#"spec test
uses lemma units
data bag: measure -> unit kilogram: 999
rule local: 5 bag.kilogram
rule stdlib: 5 units.kilogram
rule stdlib_alias: 5 units.mass.kilogram
"#,
    )
    .plan("test")
    .unwrap();
    assert_eq!(plan.measure_name("2026", "local"), Some("bag"));
    assert_eq!(plan.measure_name("2026", "stdlib"), Some("mass"));
    assert_eq!(plan.measure_name("2026", "stdlib_alias"), Some("mass"));
}

#[test]
fn bare_kilogram_beside_stdlib_must_be_qualified() {
    assert_eq!(
        document::load_err(
            r#"spec test
uses lemma units
data bag: measure -> unit kilogram: 999
rule r: 5 kilogram
"#
        ),
        "source-1.lemma:75..85: ambiguous unit kilogram, use bag.kilogram or units.mass.kilogram"
    );
}

#[test]
fn extension_new_unit_beside_independent_inherited_name_declarer() {
    let plan = document::load_ok(
        r#"spec test
uses lemma units
data weight: units.mass -> unit kg: 1
data other: measure -> unit kilogram: 1
rule new_unit: 5 kg
rule inherited: 5 weight.kilogram
rule independent: 5 other.kilogram
"#,
    )
    .plan("test")
    .unwrap();
    assert_eq!(plan.measure_name("2026", "new_unit"), Some("weight"));
    assert_eq!(plan.measure_name("2026", "inherited"), Some("weight"));
    assert_eq!(plan.measure_name("2026", "independent"), Some("other"));
    assert_eq!(
        document::load_err(
            r#"spec test
uses lemma units
data weight: units.mass -> unit kg: 1
data other: measure -> unit kilogram: 1
rule r: 5 kilogram
"#
        ),
        "source-1.lemma:113..123: ambiguous unit kilogram, use other.kilogram or weight.kilogram"
    );
}

#[test]
fn two_deps_both_declaring_kilogram_qualify_at_use() {
    let mut engine = document::load_ok(
        r#"spec left
data mass: measure -> unit kilogram: 1

spec right
data bag: measure -> unit kilogram: 999
"#,
    );
    engine
        .load((
            "consumer.lemma",
            r#"spec consumer
uses left
uses right
rule from_left: 5 left.mass.kilogram
rule from_right: 5 right.bag.kilogram
"#,
        ))
        .unwrap();
    let plan = engine.plan("consumer").unwrap();
    assert_eq!(plan.measure_name("2026", "from_left"), Some("mass"));
    assert_eq!(plan.measure_name("2026", "from_right"), Some("bag"));
    engine
        .load((
            "bare.lemma",
            r#"spec bare_consumer
uses left
uses right
rule r: 5 kilogram
"#,
        ))
        .unwrap();
    let Err(err) = engine.plan("bare_consumer") else {
        panic!("expected ambiguous unit")
    };
    assert_eq!(
        err.to_string(),
        "bare.lemma:48..58: ambiguous unit kilogram, use left.mass.kilogram or right.bag.kilogram"
    );
}
