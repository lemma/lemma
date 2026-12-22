#![cfg(feature = "compiler")]

//! Declared measure bounds have the range of calculations: a numerator and a denominator of at most
//! 32,768 bits.
//!
//! IN: a literal in `.lemma` outside the range is rejected at parse.
//! OUT: show converts per-unit magnitudes to rounded decimal strings.

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::parsing::TypeConstraintCommand as Command;
const COMMITTABLE_BOUND: &str = "10000000000000000000000000000";
const COMMITTABLE_EUR_MINIMUM_FOR_MILLI: &str = "1000000000000000000000000";
/// 10^9864 has 32,768 bits.
const LARGEST_POWER: usize = 9864;
const OVERSIZE: &str = "Invalid number: the number is outside the range of calculations (a numerator and a denominator of at most 32768 bits)";

fn power_of_ten(zeros: usize) -> String {
    format!("1{}", "0".repeat(zeros))
}

#[test]
fn bounds_and_suggestions_at_the_range_load() {
    let largest = power_of_ten(LARGEST_POWER);
    for command in ["minimum", "maximum"] {
        let plan = document::load_ok(measure_spec(&format!("{command} {largest} eur")))
            .plan("t")
            .unwrap();
        let bound = &plan.bounds("2026", "money").unwrap()[0];
        assert_eq!(
            plan.constraint_magnitude("2026", "money", &bound.value, Some("eur")),
            Some(largest.clone())
        );
    }
    let plan = document::load_ok(measure_spec(&format!("suggest {largest} eur")))
        .plan("t")
        .unwrap();
    assert_eq!(
        plan.constraint_magnitude(
            "2026",
            "money",
            plan.suggestion("2026", "money").unwrap(),
            Some("eur")
        ),
        Some(largest)
    );
}

fn measure_spec(constraint: &str) -> String {
    format!(
        r#"
spec t
data money: measure
  -> unit eur: 1
  -> {constraint}
rule r: money
"#
    )
}
fn measure_spec_with_milli(constraint: &str) -> String {
    format!(
        r#"
spec t
data money: measure
  -> unit eur: 1
  -> unit milli: 0.001
  -> {constraint}
rule r: money
"#
    )
}
#[test]
fn committable_minimum_at_10_pow_28_loads() {
    let plan = document::load_ok(measure_spec(&format!("minimum {COMMITTABLE_BOUND} eur")))
        .plan("t")
        .unwrap();
    let bound = &plan.bounds("2026", "money").unwrap()[0];
    assert_eq!(bound.command, Command::Minimum);
    let value = &bound.value;
    assert_eq!(
        plan.constraint_magnitude("2026", "money", value, Some("eur"))
            .as_deref(),
        Some(COMMITTABLE_BOUND)
    );
    let shown = plan
        .constraint_magnitude("2026", "money", value, Some("eur"))
        .unwrap();
    assert_eq!(serde_json::to_value(shown).unwrap(), COMMITTABLE_BOUND);
}

#[test]
fn oversize_minimum_literal_rejected_at_parse() {
    let literal = power_of_ten(LARGEST_POWER + 1);
    let joined = document::load_parse_err(&measure_spec(&format!("minimum {literal} eur")));
    assert_eq!(joined, format!("source-1.lemma:5:14: {OVERSIZE}"));
}

#[test]
fn minimum_with_milli_unit_loads_and_show_converts() {
    let plan = document::load_ok(measure_spec_with_milli(&format!(
        "minimum {COMMITTABLE_EUR_MINIMUM_FOR_MILLI} eur"
    )))
    .plan("t")
    .unwrap();
    let bound = &plan.bounds("2026", "money").unwrap()[0];
    assert_eq!(bound.command, Command::Minimum);
    let value = &bound.value;
    assert_eq!(
        plan.constraint_magnitude("2026", "money", value, Some("eur"))
            .as_deref(),
        Some(COMMITTABLE_EUR_MINIMUM_FOR_MILLI)
    );
    let shown = plan
        .constraint_magnitude("2026", "money", value, Some("milli"))
        .unwrap();
    assert_eq!(
        serde_json::to_value(shown).unwrap(),
        format!("{COMMITTABLE_EUR_MINIMUM_FOR_MILLI}000")
    );
}

#[test]
fn maximum_with_milli_unit_loads_and_show_converts() {
    let plan = document::load_ok(measure_spec_with_milli(&format!(
        "maximum {COMMITTABLE_EUR_MINIMUM_FOR_MILLI} eur"
    )))
    .plan("t")
    .unwrap();
    let bound = &plan.bounds("2026", "money").unwrap()[0];
    assert_eq!(bound.command, Command::Maximum);
    let value = &bound.value;
    assert_eq!(
        plan.constraint_magnitude("2026", "money", value, Some("eur"))
            .as_deref(),
        Some(COMMITTABLE_EUR_MINIMUM_FOR_MILLI)
    );
    let shown = plan
        .constraint_magnitude("2026", "money", value, Some("milli"))
        .unwrap();
    assert_eq!(
        serde_json::to_value(shown).unwrap(),
        format!("{COMMITTABLE_EUR_MINIMUM_FOR_MILLI}000")
    );
}

#[test]
fn suggest_with_milli_unit_loads_and_show_converts() {
    let plan = document::load_ok(measure_spec_with_milli(&format!(
        "suggest {COMMITTABLE_EUR_MINIMUM_FOR_MILLI} eur"
    )))
    .plan("t")
    .unwrap();
    let value = plan.suggestion("2026", "money").unwrap();
    assert_eq!(
        plan.constraint_magnitude("2026", "money", value, Some("eur"))
            .as_deref(),
        Some(COMMITTABLE_EUR_MINIMUM_FOR_MILLI)
    );
    let shown = plan
        .constraint_magnitude("2026", "money", value, Some("milli"))
        .unwrap();
    assert_eq!(
        serde_json::to_value(shown).unwrap(),
        format!("{COMMITTABLE_EUR_MINIMUM_FOR_MILLI}000")
    );
}

#[test]
fn committable_maximum_at_10_pow_28_loads() {
    let plan = document::load_ok(measure_spec(&format!("maximum {COMMITTABLE_BOUND} eur")))
        .plan("t")
        .unwrap();
    let bound = &plan.bounds("2026", "money").unwrap()[0];
    assert_eq!(bound.command, Command::Maximum);
    let value = &bound.value;
    assert_eq!(
        plan.constraint_magnitude("2026", "money", value, Some("eur"))
            .as_deref(),
        Some(COMMITTABLE_BOUND)
    );
    let shown = plan
        .constraint_magnitude("2026", "money", value, Some("eur"))
        .unwrap();
    assert_eq!(serde_json::to_value(shown).unwrap(), COMMITTABLE_BOUND);
}

#[test]
fn oversize_maximum_literal_rejected_at_parse() {
    let literal = power_of_ten(LARGEST_POWER + 1);
    let joined = document::load_parse_err(&measure_spec(&format!("maximum {literal} eur")));
    assert_eq!(joined, format!("source-1.lemma:5:14: {OVERSIZE}"));
}

#[test]
fn committable_suggest_at_10_pow_28_loads() {
    let plan = document::load_ok(measure_spec(&format!("suggest {COMMITTABLE_BOUND} eur")))
        .plan("t")
        .unwrap();
    let value = plan.suggestion("2026", "money").unwrap();
    assert_eq!(
        plan.constraint_magnitude("2026", "money", value, Some("eur"))
            .as_deref(),
        Some(COMMITTABLE_BOUND)
    );
    let shown = plan
        .constraint_magnitude("2026", "money", value, Some("eur"))
        .unwrap();
    assert_eq!(serde_json::to_value(shown).unwrap(), COMMITTABLE_BOUND);
}

#[test]
fn oversize_suggest_literal_rejected_at_parse() {
    let literal = power_of_ten(LARGEST_POWER + 1);
    let joined = document::load_parse_err(&measure_spec(&format!("suggest {literal} eur")));
    assert_eq!(joined, format!("source-1.lemma:5:14: {OVERSIZE}"));
}
