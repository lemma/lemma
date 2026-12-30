#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn lu_alone_allows_bare_and_path_forms() {
    let a = document::load_ok(
        r#"
spec t
uses lu: lemma units
rule bare: 5 kilogram
rule alias_unit: 5 lu.kilogram
rule alias_type: 5 lu.mass.kilogram
"#,
    )
    .evaluate("t", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(a["bare"].format(), Some("5 kilogram"));
    assert_eq!(a["alias_unit"].format(), Some("5 kilogram"));
    assert_eq!(a["alias_type"].format(), Some("5 kilogram"));
}

#[test]
fn local_extension_of_imported_mass_owns_bare_kilogram() {
    let a = document::load_ok(
        r#"
spec t
uses lu: lemma units
data weight: lu.mass
rule bare: 5 kilogram
rule typed: 5 weight.kilogram
"#,
    )
    .evaluate("t", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(a["bare"].format(), Some("5 kilogram"));
    assert_eq!(a["typed"].format(), Some("5 kilogram"));
}

#[test]
fn imported_type_unit_without_alias_rejected() {
    let msg = document::load_err(
        r#"
spec t
uses lu: lemma units
rule r: 5 mass.kilogram
"#,
    );
    assert_eq!(
        msg,
        "source-1.lemma:37..52: Unknown unit 'mass.kilogram', unknown qualifier 'mass'"
    );
}

#[test]
fn two_different_factor_kilograms_make_bare_ambiguous() {
    let msg = document::load_err(
        r#"
spec t
uses lu: lemma units
data bag: measure -> unit kilogram: 999
rule r: 5 kilogram
"#,
    );
    assert_eq!(
        msg,
        "source-1.lemma:77..87: ambiguous unit kilogram, use bag.kilogram or lu.mass.kilogram"
    );
}

#[test]
fn show_types_lists_local_weight_units() {
    let plan = document::load_ok(
        r#"
spec line_item
uses lu: lemma units
data weight: lu.mass
data qty: number
rule mass: weight
"#,
    )
    .plan("line_item")
    .unwrap();
    use lemma_engine::parsing::PrimitiveKind;
    assert_eq!(
        plan.primitive("2026", "weight"),
        Some(PrimitiveKind::Measure)
    );
    assert_eq!(plan.primitive("2026", "qty"), Some(PrimitiveKind::Number));
    assert_eq!(plan.needed_by("2026", "weight"), Some(vec!["mass"]));
    assert_eq!(plan.needed_by("2026", "qty"), Some(vec![]));
}
