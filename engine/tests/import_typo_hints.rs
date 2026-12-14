//! Misspelled keys under an import alias produce a "did you mean" hint in the imported body.

use lemma_engine::{data, Engine};
fn load(engine: &mut Engine, code: &str) {
    engine.load(("t.lemma", code)).expect("load");
}

#[test]
fn misspelled_key_under_import_alias_suggests_in_body() {
    let mut engine = Engine::new();
    load(
        &mut engine,
        r#"
spec inner
data amount: number
rule doubled: amount * 2

spec outer
uses p: inner
rule total: p.doubled
"#,
    );
    let response = engine
        .evaluate("outer", "2026", data! {"p.amountt":5})
        .expect("ignored typo key; run completes");
    let violations = response["total"].violations();
    let reason = violations[0].message.as_deref().expect("veto reason");
    assert!(
        reason.contains("Required data 'p.amount'") && reason.contains("Did you mean 'p.amountt'"),
        "got: {reason}"
    );
}
