//! One spec version reached at two instants in one plan: through a pin and unpinned.
//! Planning resolves a spec version's types once per plan, at the instant of the route it
//! visits first. That is sound only because an unpinned import must keep its interface
//! across the importer's whole range: a version whose unpinned import changes types
//! inside that range is rejected, so both instants resolve the same types.

use lemma_engine::{Engine, Error};
fn load(code: &str) -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(("same_version_two_dates.lemma", code))?;
    engine.plan("app", "2026-06-01")?;
    Ok(())
}

#[test]
fn version_reached_at_two_instants_with_drifting_unpinned_import_is_rejected() {
    for routes in [
        "uses early: mid 2025-03-01\nuses late: mid",
        "uses late: mid\nuses early: mid 2025-03-01",
    ] {
        let code = format!(
            r#"
spec leaf 2025-01-01
data amount: measure
  -> unit eur: 1

spec leaf 2026-01-01
data amount: measure
  -> unit eur: 1
  -> unit usd: 2

spec mid 2025-01-01
uses j: leaf
data price: j.amount

spec app 2026-06-01
{routes}
rule r: late.price
"#
        );
        let err = load(&code).expect_err("`mid` reads `leaf.amount`, which drifts unpinned");
        let message = err.to_string();
        assert!(
            message.contains(
                "'mid' depends on 'leaf' without pinning an effective date, but type 'amount' changed"
            ),
            "routes {routes:?}: expected the interface drift error, got: {message:?}"
        );
    }
}
