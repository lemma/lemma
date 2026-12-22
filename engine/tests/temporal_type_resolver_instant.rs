#![cfg(feature = "compiler")]

//! Adversarial: qualified parent types under `uses` must resolve the dependency
//! spec at the same instant as the rest of that parent's body (not only the root slice).

use lemma_engine::Engine;
/// `child` gains `usd` only from 2025-07. `dep` uses `1.00 usd` which requires that unit.
/// Consumer pins `dep` at 2025-07-01; `data money: child.money` must use child@2025-07 (usd),
/// not child@2025-01 (eur-only) at the consumer's slice instant.

#[test]
fn qualified_parent_data_import_resolves_child_at_qualifier_not_root_slice() {
    let mut engine = Engine::new();
    engine
        .load((
            "t.lemma",
            r#"
spec child 2025-01-01
data money: measure
 -> unit eur: 1.00

spec child 2025-07-01
data money: measure
 -> unit eur: 1.00
 -> unit usd: 0.91

spec dep 2025-07-01
uses child
data money: child.money
data price: money
rule val: 1.00 usd

spec app 2025-01-01
uses d: dep 2025-07-01
rule out: d.val
"#,
        ))
        .expect("planning must resolve money type with usd when dep is pinned to 2025-07");

    let answer = engine
        .evaluate("app", "2025-03-01", "2025-03-01", lemma_engine::data! {})
        .unwrap();
    assert_eq!(answer["out"].format(), Some("1 usd"));
}
