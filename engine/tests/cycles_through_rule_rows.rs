#![cfg(feature = "compiler")]

//! A rule that yields stored rows (`items -> find wanted`) reads those rows' fields when
//! another rule reads a member of it. A field bound to that reader is a cycle: planning
//! must reject it, and a field bound elsewhere must evaluate.

use lemma_engine::{data, Engine, Plan};
fn load(code: &str) -> Result<Plan, String> {
    let mut engine = Engine::new();
    engine
        .load(code)
        .and_then(|()| engine.plan("shop"))
        .map_err(|e| e.to_string())
}

#[test]
fn member_of_a_found_row_bound_to_its_reader_is_a_cycle() {
    let msg = load(
        r#"
spec item
data code: text
data price: number

spec shop
uses item
data items: item list
  -> key code
  -> with code: "a", price: total
data wanted: text
rule selected: items -> find wanted
rule total: selected.price
"#,
    )
    .err()
    .expect("a cycle through a found row must fail planning");
    assert!(
        msg.contains("Circular dependency (rules: total)"),
        "got: {msg}"
    );
}

#[test]
fn member_of_a_found_row_bound_to_another_rule_evaluates() {
    let engine = load(
        r#"
spec item
data code: text
data price: number

spec shop
uses item
data items: item list
  -> key code
  -> with code: "a", price: base
data wanted: text
rule base: 4
rule selected: items -> find wanted
rule total: selected.price
"#,
    )
    .unwrap_or_else(|msg| panic!("planning rejected a valid spec: {msg}"));
    let response = engine
        .evaluate("2026", "2026", data! {"wanted":"a"})
        .expect("evaluate");
    assert!(response["total"].violations().is_empty());
    assert_eq!(response["total"], 4);
}
