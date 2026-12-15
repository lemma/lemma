#![cfg(feature = "compiler")]

//! A cycle that runs through a row read whose end is a data slot referencing a rule
//! of the row's template must be a planning error, not an evaluation panic.

use lemma_engine::{data, Engine};
fn load_errors(code: &str) -> Result<(), String> {
    let mut engine = Engine::new();
    match engine
        .load(code)
        .and_then(|()| engine.plan("outer", "2026"))
    {
        Ok(_) => Err("expected cycle in outer".into()),
        Err(error) if error.to_string().contains("Circular dependency") => Ok(()),
        Err(error) => Err(format!("expected a cycle error, got {error}")),
    }
}

/// `outer.r` reads `i.k.z`; in `inner`, `k.z` references rule `t`; `t` reads `y`;
/// `outer` binds `y` to `r`. Cycle: r -> i.k.z -> i.t -> i.y -> r.
#[test]
fn cycle_through_nested_slot_referencing_template_rule() {
    let code = r#"
spec base
data z: number
rule out: z

spec inner
data y: number
rule t: y + 1
uses k: base
  -> with z: t

spec outer
rule r: i.k.z
uses i: inner
  -> with y: r
"#;
    if let Err(message) = load_errors(code) {
        panic!("{message}");
    }
}

/// The same through a list row: `outer.r` reads the first row's `k.z`.
#[test]
fn cycle_through_list_row_slot_referencing_template_rule() {
    let code = r#"
spec base
data z: number
rule out: z

spec inner
data y: number
rule t: y + 1
uses k: base
  -> with z: t

spec outer
uses inner
data lines: inner list
  -> with y: r
rule r: (lines -> first).k.z
"#;
    if let Err(message) = load_errors(code) {
        panic!("{message}");
    }
}

/// Acyclic control: the read through the slot referencing `t` evaluates to `t`.
#[test]
fn acyclic_read_through_slot_referencing_template_rule() {
    let code = r#"
spec base
data z: number
rule out: z

spec inner
data y: number
rule t: y + 1
uses k: base
  -> with z: t

spec outer
data seed: 4
rule s: seed * 2
rule r: i.k.z
uses i: inner
  -> with y: s
"#;
    let mut engine = Engine::new();
    engine.load(code).expect("acyclic spec must load");

    let response = engine
        .evaluate("outer", "2026", data! {})
        .expect("evaluate");
    let r = response.get("r").expect("rule r");
    assert_eq!(r, 9);
}
