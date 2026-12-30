#![cfg(feature = "compiler")]

//! Binding aliases sharing a measure family must not block decomposition promotion.

#[path = "support/document.rs"]
pub mod document;

#[test]
fn division_promotes_despite_binding_aliases() {
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(
        &mut engine,
        (
            "decomposition_binding_alias_collision.lemma",
            r#"spec units
uses lemma units
data money: measure
  -> unit eur: 1
data mass: measure
  -> unit kg: 1
data price_per_weight: measure
  -> unit eur_per_kg: eur/kg

spec purchase_cost
uses u: units
data total_eur: 100 eur
data weight: 10 kg
data starch_levy_per_kg: u.price_per_weight
  -> suggest 0.1 eur_per_kg
data amortization_per_kg: u.price_per_weight
  -> suggest 0.2 eur_per_kg
rule base_cost_per_kg: total_eur / weight
"#,
        ),
    )
    .unwrap();
    let answer = engine
        .evaluate("purchase_cost", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(answer["base_cost_per_kg"].format(), Some("10 eur_per_kg"));
}
