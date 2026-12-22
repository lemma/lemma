#![cfg(feature = "compiler")]

//! Branch selection, nested calculations and propagated violations.
#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{data, Answer, Requirement};
const PRICING_SPEC: &str = r#"
spec pricing
data quantity: number
data price: 10
rule total: quantity * price
rule discount: 0
  unless quantity >= 10 then 5
  unless quantity >= 50 then 15
"#;

const CALC_SPEC: &str = r#"
spec calc

data money: measure
  -> unit eur: 1

data hourly_rate: 85.00 eur
data hours_worked: 37.5
data is_rush: boolean
data is_super_rush: boolean

rule labor: hourly_rate * hours_worked
rule rush_surcharge: 0 eur
  unless is_rush then labor * 25%
  unless is_super_rush then labor * 50%
rule subtotal: labor + rush_surcharge
rule vat: subtotal * 21%
rule total: subtotal + vat
"#;

fn pricing(quantity: i64) -> Answer {
    document::load_ok(PRICING_SPEC)
        .evaluate("pricing", "2026", "2026", data! {"quantity":quantity})
        .unwrap()
}

fn calculate(rush: bool) -> Answer {
    document::load_ok(CALC_SPEC)
        .evaluate(
            "calc",
            "2026",
            "2026",
            data! {"is_rush":rush,"is_super_rush":false},
        )
        .unwrap()
}

#[test]
fn discount_unless_measure_below_ten() {
    let answer = pricing(5);
    assert_eq!(answer["discount"], 0);
    assert_eq!(answer["total"], 50);
}

#[test]
fn discount_unless_measure_ten() {
    let answer = pricing(10);
    assert_eq!(answer["discount"], 5);
}

#[test]
fn discount_unless_measure_fifty() {
    let answer = pricing(50);
    assert_eq!(answer["discount"], 15);
}

#[test]
fn discount_unless_measure_between_tiers() {
    let answer = pricing(25);
    assert_eq!(answer["discount"], 5);
}

#[test]
fn nested_rule_reference_in_arithmetic() {
    let answer = document::load_ok(
        r#"
spec chain
data x: number
rule base: x * 2
rule offset: 1
  unless x >= 5 then 10
rule total: base + offset
"#,
    )
    .evaluate("chain", "2026", "2026", data! {"x":3})
    .unwrap();
    assert_eq!(answer["total"], 7);
}

#[test]
fn inlined_piecewise_subexpression_does_not_return_early_from_parent_rule() {
    let answer = calculate(true);
    assert_eq!(answer["total"].format(), Some("4821.09375 eur"));
    assert_eq!(answer["rush_surcharge"].format(), Some("796.875 eur"));
    assert_ne!(answer["total"].format(), answer["rush_surcharge"].format());
}

#[test]
fn is_veto_detects_transitive_veto() {
    let code = r#"
spec deep_veto
data input: number
rule step1: input
  unless input < 0 then veto "bad input"
rule step2: step1 * 2
rule step3: step2 + 1
rule check_step3: step3 is veto
"#;
    document::assert_uncatchable(code, "step3 is veto", "step3");
    let engine = document::load_ok(code.split_once("rule check_step3").unwrap().0);
    let bad = engine
        .evaluate("deep_veto", "2026", "2026", data! {"input":-1})
        .unwrap();
    let failures = bad["step3"].violations();
    assert_eq!(failures.len(), 1);
    assert_eq!(failures[0].path, "step1");
    assert_eq!(failures[0].requirement, Requirement::Stated);
    assert_eq!(failures[0].message.as_deref(), Some("bad input"));
    let good = engine
        .evaluate("deep_veto", "2026", "2026", data! {"input":5})
        .unwrap();
    assert_eq!(good["step3"], 11);
}

#[test]
fn unless_is_veto_arm_last_wins_when_validated_vetoes() {
    let code = r#"
spec unless_veto_cond
data input: number
rule validated: input
  unless input > 1000 then veto "too large"
rule result: 0
  unless validated > 50 then 100
  unless validated is veto then 0
"#;
    document::assert_uncatchable(code, "validated is veto", "validated");
    let guarded = code.replace("validated is veto", "input > 1000");
    let engine = document::load_ok(guarded);
    let large = engine
        .evaluate("unless_veto_cond", "2026", "2026", data! {"input":2000})
        .unwrap();
    assert_eq!(large["result"], 0);
    let ok = engine
        .evaluate("unless_veto_cond", "2026", "2026", data! {"input":100})
        .unwrap();
    assert_eq!(ok["result"], 100);
}

#[test]
fn unless_compare_arm_last_propagates_veto_from_validated() {
    let code = r#"
spec unless_veto_prop
data input: number
rule validated: input
  unless input > 1000 then veto "too large"
rule result: 0
  unless validated is veto then 0
  unless validated > 50 then 100
"#;
    document::assert_uncatchable(code, "validated is veto", "validated");
    let guarded = code.replace("validated is veto", "input > 1000");
    let engine = document::load_ok(guarded);
    let large = engine
        .evaluate("unless_veto_prop", "2026", "2026", data! {"input":2000})
        .unwrap();
    let failures = large["result"].violations();
    assert_eq!(failures.len(), 1);
    assert_eq!(failures[0].path, "validated");
    assert_eq!(failures[0].requirement, Requirement::Stated);
    assert_eq!(failures[0].message.as_deref(), Some("too large"));
}

#[test]
fn calc_total_without_rush_is_not_zero_surcharge_path() {
    let answer = calculate(false);
    assert_eq!(answer["total"].format(), Some("3856.875 eur"));
    assert_eq!(answer["rush_surcharge"].format(), Some("0 eur"));
    assert_ne!(answer["total"].format(), answer["rush_surcharge"].format());
}
