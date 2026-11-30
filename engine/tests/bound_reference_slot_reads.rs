//! A row binding on a slot the row spec leaves open (`uses open: source`), next to
//! one it binds to one of its own rules (`uses s: source -> with base: doubled_rate`).
//! The value read for a slot does not depend on which row fields were read before it,
//! and a row cannot bind the slot the row spec binds.

use indexmap::IndexMap;
use lemma::{DateTimeValue, Engine, SourceType};

const TEMPLATE: &str = r#"
spec source
data base: number
rule out: base * 2

spec item
data rate: number
rule doubled_rate: rate * 2
uses s: source
  -> with base: doubled_rate
uses open: source
rule shown: s.out
rule open_shown: open.out
"#;

fn load(consumer: &str) -> Engine {
    let code = format!("{TEMPLATE}\n{consumer}");
    let mut engine = Engine::new();
    engine
        .load([(SourceType::Volatile, code)])
        .unwrap_or_else(|errors| {
            panic!(
                "load failed: {}",
                errors
                    .iter()
                    .map(|e| e.to_string())
                    .collect::<Vec<_>>()
                    .join("\n")
            )
        });
    engine
}

fn rule_value(engine: &Engine, spec: &str, rule: &str) -> String {
    let response = engine
        .evaluate(
            None,
            spec,
            Some(&DateTimeValue::now()),
            IndexMap::new(),
            None,
            false,
        )
        .expect("evaluates");
    let result = response
        .results
        .get(rule)
        .unwrap_or_else(|| panic!("rule '{rule}' not found"));
    if result.vetoed {
        return format!(
            "VETO({})",
            result.veto_reason.as_deref().unwrap_or("Vetoed")
        );
    }
    result.result().expect("result").to_string()
}

const LITERAL_ROW: &str = "uses item\ndata items: item list\n  -> with rate: 3, open.base: 5\n";

#[test]
fn literal_bound_slot_read_first() {
    let engine = load(&format!(
        "spec order\n{LITERAL_ROW}rule x_only: (items -> first).open.base\n"
    ));
    assert_eq!(rule_value(&engine, "order", "x_only"), "5");
}

#[test]
fn literal_bound_slot_read_after_rate() {
    let engine = load(&format!(
        "spec order\n{LITERAL_ROW}rule rate_then_x: (items -> first).rate + (items -> first).open.base\n"
    ));
    assert_eq!(rule_value(&engine, "order", "rate_then_x"), "8");
}

#[test]
fn literal_bound_slot_read_after_rule_of_row() {
    let engine = load(&format!(
        "spec order\n{LITERAL_ROW}rule shown_then_x: (items -> first).open_shown + (items -> first).open.base\n"
    ));
    assert_eq!(rule_value(&engine, "order", "shown_then_x"), "15");
}

#[test]
fn literal_bound_slot_both_orders_in_one_spec() {
    let engine = load(&format!(
        "spec order\n{LITERAL_ROW}rule rate_then_x: (items -> first).rate + (items -> first).open.base\nrule x_only: (items -> first).open.base\nrule shown: (items -> first).open_shown\n"
    ));
    assert_eq!(rule_value(&engine, "order", "x_only"), "5");
    assert_eq!(rule_value(&engine, "order", "rate_then_x"), "8");
    assert_eq!(rule_value(&engine, "order", "shown"), "10");
}

const DEFERRED_ROW: &str =
    "uses item\ndata seed: 7\nrule given: seed\ndata items: item list\n  -> with rate: 3, open.base: given\n";

#[test]
fn deferred_bound_slot_read_first() {
    let engine = load(&format!(
        "spec order\n{DEFERRED_ROW}rule x_only: (items -> first).open.base\n"
    ));
    assert_eq!(rule_value(&engine, "order", "x_only"), "7");
}

#[test]
fn deferred_bound_slot_read_after_rate() {
    let engine = load(&format!(
        "spec order\n{DEFERRED_ROW}rule rate_then_x: (items -> first).rate + (items -> first).open.base\n"
    ));
    assert_eq!(rule_value(&engine, "order", "rate_then_x"), "10");
}

#[test]
fn deferred_bound_slot_read_after_rule_of_row() {
    let engine = load(&format!(
        "spec order\n{DEFERRED_ROW}rule shown_then_x: (items -> first).open_shown + (items -> first).open.base\n"
    ));
    assert_eq!(rule_value(&engine, "order", "shown_then_x"), "21");
}

#[test]
fn unbound_row_slot_reads_the_template_rule() {
    let engine = load(
        "spec order\nuses item\ndata items: item list\n  -> with rate: 3\nrule rate_then_x: (items -> first).rate + (items -> first).s.base\nrule x_only: (items -> first).s.base\n",
    );
    assert_eq!(rule_value(&engine, "order", "x_only"), "6");
    assert_eq!(rule_value(&engine, "order", "rate_then_x"), "9");
}

const ALIAS_ROW: &str =
    "uses item\nuses a: item\n  -> with rate: 3, open.base: 5\ndata items: item list\n  -> with a\n";

#[test]
fn alias_copy_bound_slot_read_first() {
    let engine = load(&format!(
        "spec order\n{ALIAS_ROW}rule x_only: (items -> first).open.base\n"
    ));
    assert_eq!(rule_value(&engine, "order", "x_only"), "5");
}

#[test]
fn alias_copy_bound_slot_read_after_rule_of_row() {
    let engine = load(&format!(
        "spec order\n{ALIAS_ROW}rule shown_then_x: (items -> first).open_shown + (items -> first).open.base\n"
    ));
    assert_eq!(rule_value(&engine, "order", "shown_then_x"), "15");
}

#[test]
fn a_row_cannot_bind_the_slot_its_row_spec_binds() {
    for rows in [
        "data items: item list\n  -> with rate: 3, s.base: 5\n",
        "data seed: 7\ndata items: item list\n  -> with rate: 3, s.base: seed\n",
        "uses a: item\n  -> with rate: 3, s.base: 5\ndata items: item list\n  -> with a\n",
    ] {
        let mut engine = Engine::new();
        let code = format!("{TEMPLATE}\nspec order\nuses item\n{rows}");
        let errors = engine
            .load([(SourceType::Volatile, code)])
            .expect_err("a filled slot cannot be bound again");
        let joined = errors
            .iter()
            .map(|e| e.to_string())
            .collect::<Vec<_>>()
            .join("\n");
        assert!(joined.contains("s.base' is already filled"), "{joined}");
    }
}
