#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn delivery_cost_converts_unit_without_rounding() {
    let a=document::load_ok(r#"
spec delivery 2026-01-01

data distance: measure
  -> unit meter: 1
  -> unit kilometer: 1000

data money: measure
  -> unit eur: 1.00
  -> unit usd: 0.84

data rate: measure
  -> unit eur_per_km: eur/kilometer

rule delivery_cost: 0.26 eur_per_km * distance
"#).evaluate("delivery","2026-01-01","2026-01-01", lemma_engine::data!{"distance":lemma_engine::InputValue::Amount(12.into(),"kilometer".into())}).unwrap();
    for (unit, n, d) in [("eur", 78, 25), ("usd", 26, 7)] {
        let v = a["delivery_cost"].amount_in(unit).unwrap();
        assert!(!v.is_negative());
        assert_eq!(v.numerator().limbs, [n]);
        assert_eq!(v.denominator().limbs, [d]);
    }
}
