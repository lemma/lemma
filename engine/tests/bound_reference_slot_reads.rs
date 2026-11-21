//! A row binding on a template slot that the template binds to one of its own rules
//! (`uses s: source -> with base: doubled_rate`). The row's binding wins, and the
//! value read for the slot does not depend on which row fields were read before it.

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
rule shown: s.out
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

const LITERAL_ROW: &str = "uses item\ndata items: item list\n  -> with rate: 3, s.base: 5\n";

#[test]
fn literal_bound_slot_read_first() {
    let engine = load(&format!(
        "spec order\n{LITERAL_ROW}rule x_only: (items -> first).s.base\n"
    ));
    assert_eq!(rule_value(&engine, "order", "x_only"), "5");
}

#[test]
fn literal_bound_slot_read_after_rate() {
    let engine = load(&format!(
        "spec order\n{LITERAL_ROW}rule rate_then_x: (items -> first).rate + (items -> first).s.base\n"
    ));
    assert_eq!(rule_value(&engine, "order", "rate_then_x"), "8");
}

#[test]
fn literal_bound_slot_read_after_rule_of_row() {
    let engine = load(&format!(
        "spec order\n{LITERAL_ROW}rule shown_then_x: (items -> first).shown + (items -> first).s.base\n"
    ));
    assert_eq!(rule_value(&engine, "order", "shown_then_x"), "15");
}

#[test]
fn literal_bound_slot_both_orders_in_one_spec() {
    let engine = load(&format!(
        "spec order\n{LITERAL_ROW}rule rate_then_x: (items -> first).rate + (items -> first).s.base\nrule x_only: (items -> first).s.base\nrule shown: (items -> first).shown\n"
    ));
    assert_eq!(rule_value(&engine, "order", "x_only"), "5");
    assert_eq!(rule_value(&engine, "order", "rate_then_x"), "8");
    assert_eq!(rule_value(&engine, "order", "shown"), "10");
}

const DEFERRED_ROW: &str =
    "uses item\ndata seed: 7\nrule given: seed\ndata items: item list\n  -> with rate: 3, s.base: given\n";

#[test]
fn deferred_bound_slot_read_first() {
    let engine = load(&format!(
        "spec order\n{DEFERRED_ROW}rule x_only: (items -> first).s.base\n"
    ));
    assert_eq!(rule_value(&engine, "order", "x_only"), "7");
}

#[test]
fn deferred_bound_slot_read_after_rate() {
    let engine = load(&format!(
        "spec order\n{DEFERRED_ROW}rule rate_then_x: (items -> first).rate + (items -> first).s.base\n"
    ));
    assert_eq!(rule_value(&engine, "order", "rate_then_x"), "10");
}

#[test]
fn deferred_bound_slot_read_after_rule_of_row() {
    let engine = load(&format!(
        "spec order\n{DEFERRED_ROW}rule shown_then_x: (items -> first).shown + (items -> first).s.base\n"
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
    "uses item\nuses a: item\n  -> with rate: 3, s.base: 5\ndata items: item list\n  -> with a\n";

#[test]
fn alias_copy_bound_slot_read_first() {
    let engine = load(&format!(
        "spec order\n{ALIAS_ROW}rule x_only: (items -> first).s.base\n"
    ));
    assert_eq!(rule_value(&engine, "order", "x_only"), "5");
}

#[test]
fn alias_copy_bound_slot_read_after_rule_of_row() {
    let engine = load(&format!(
        "spec order\n{ALIAS_ROW}rule shown_then_x: (items -> first).shown + (items -> first).s.base\n"
    ));
    assert_eq!(rule_value(&engine, "order", "shown_then_x"), "15");
}

/// A slot bound to a rule of a sibling import (`-> with slot: src.computed`) whose own
/// data is missing reports that data as missing. The missing-data walk reads the target
/// as a member cell of the owner plan, where `uses` hops live.
const SIBLING_RULE: &str = r#"
spec source_spec
data x: number
rule computed: x * 2

spec inner
data slot: number

spec outer
uses src: source_spec
uses i: inner
  -> with slot: src.computed
rule r: i.slot
"#;

fn evaluate_outer(data: IndexMap<String, lemma::EvaluateDataValue>) -> lemma::Response {
    let mut engine = Engine::new();
    engine
        .load([(SourceType::Volatile, SIBLING_RULE.to_string())])
        .expect("loads");
    engine
        .evaluate(
            None,
            "outer",
            Some(&DateTimeValue::now()),
            data,
            None,
            false,
        )
        .expect("evaluates")
}

#[test]
fn slot_bound_to_sibling_rule_reports_its_missing_data() {
    let response = evaluate_outer(IndexMap::new());
    let result = response.results.get("r").expect("rule 'r'");
    assert!(result.vetoed, "r must veto without src.x");
    let reason = result.veto_reason.as_deref().expect("a veto reason");
    assert!(reason.contains("src.x"), "{reason}");
}

#[test]
fn slot_bound_to_sibling_rule_evaluates_with_its_data() {
    let mut data = IndexMap::new();
    data.insert("src.x".to_string(), lemma::EvaluateDataValue::from("5"));
    let response = evaluate_outer(data);
    let result = response.results.get("r").expect("rule 'r'");
    assert!(!result.vetoed);
    assert_eq!(result.result().expect("result").to_string(), "10");
}
