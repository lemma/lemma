#![cfg(feature = "compiler")]

//! Declared measure bounds: input parse enforces `Decimal::MAX_SCALE`; planning accepts valid ℚ bounds.
//!
//! IN: literals in `.lemma` must parse as `Decimal`. Oversize literals are rejected at parse.
//! OUT: show converts per-unit magnitudes to rounded decimal strings.

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::parsing::TypeConstraintCommand as Command;
const COMMITTABLE_BOUND: &str = "10000000000000000000000000000";
const COMMITTABLE_EUR_MINIMUM_FOR_MILLI: &str = "1000000000000000000000000";
const OVERSIZE_LITERAL: &str = "100000000000000000000000000000";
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
        .plan("t", "2026")
        .unwrap();
    let bound = &plan.bounds("money").unwrap()[0];
    assert_eq!(bound.command, Command::Minimum);
    let value = &bound.value;
    assert_eq!(
        plan.constraint_magnitude("money", value, Some("eur"))
            .as_deref(),
        Some(COMMITTABLE_BOUND)
    );
    let shown = plan
        .constraint_magnitude("money", value, Some("eur"))
        .unwrap();
    assert_eq!(serde_json::to_value(shown).unwrap(), COMMITTABLE_BOUND);
}

#[test]
fn oversize_minimum_literal_rejected_at_parse() {
    let joined =
        document::load_parse_err(&measure_spec(&format!("minimum {OVERSIZE_LITERAL} eur")));
    assert_eq!(
        joined,
        format!("source-1.lemma:5:14: Invalid number: '{OVERSIZE_LITERAL}'")
    );
}

#[test]
fn minimum_with_milli_unit_loads_and_show_converts() {
    let plan = document::load_ok(measure_spec_with_milli(&format!(
        "minimum {COMMITTABLE_EUR_MINIMUM_FOR_MILLI} eur"
    )))
    .plan("t", "2026")
    .unwrap();
    let bound = &plan.bounds("money").unwrap()[0];
    assert_eq!(bound.command, Command::Minimum);
    let value = &bound.value;
    assert_eq!(
        plan.constraint_magnitude("money", value, Some("eur"))
            .as_deref(),
        Some(COMMITTABLE_EUR_MINIMUM_FOR_MILLI)
    );
    let shown = plan
        .constraint_magnitude("money", value, Some("milli"))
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
    .plan("t", "2026")
    .unwrap();
    let bound = &plan.bounds("money").unwrap()[0];
    assert_eq!(bound.command, Command::Maximum);
    let value = &bound.value;
    assert_eq!(
        plan.constraint_magnitude("money", value, Some("eur"))
            .as_deref(),
        Some(COMMITTABLE_EUR_MINIMUM_FOR_MILLI)
    );
    let shown = plan
        .constraint_magnitude("money", value, Some("milli"))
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
    .plan("t", "2026")
    .unwrap();
    let value = plan.suggestion("money").unwrap();
    assert_eq!(
        plan.constraint_magnitude("money", value, Some("eur"))
            .as_deref(),
        Some(COMMITTABLE_EUR_MINIMUM_FOR_MILLI)
    );
    let shown = plan
        .constraint_magnitude("money", value, Some("milli"))
        .unwrap();
    assert_eq!(
        serde_json::to_value(shown).unwrap(),
        format!("{COMMITTABLE_EUR_MINIMUM_FOR_MILLI}000")
    );
}

#[test]
fn committable_maximum_at_10_pow_28_loads() {
    let plan = document::load_ok(measure_spec(&format!("maximum {COMMITTABLE_BOUND} eur")))
        .plan("t", "2026")
        .unwrap();
    let bound = &plan.bounds("money").unwrap()[0];
    assert_eq!(bound.command, Command::Maximum);
    let value = &bound.value;
    assert_eq!(
        plan.constraint_magnitude("money", value, Some("eur"))
            .as_deref(),
        Some(COMMITTABLE_BOUND)
    );
    let shown = plan
        .constraint_magnitude("money", value, Some("eur"))
        .unwrap();
    assert_eq!(serde_json::to_value(shown).unwrap(), COMMITTABLE_BOUND);
}

#[test]
fn oversize_maximum_literal_rejected_at_parse() {
    let joined =
        document::load_parse_err(&measure_spec(&format!("maximum {OVERSIZE_LITERAL} eur")));
    assert_eq!(
        joined,
        format!("source-1.lemma:5:14: Invalid number: '{OVERSIZE_LITERAL}'")
    );
}

#[test]
fn committable_suggest_at_10_pow_28_loads() {
    let plan = document::load_ok(measure_spec(&format!("suggest {COMMITTABLE_BOUND} eur")))
        .plan("t", "2026")
        .unwrap();
    let value = plan.suggestion("money").unwrap();
    assert_eq!(
        plan.constraint_magnitude("money", value, Some("eur"))
            .as_deref(),
        Some(COMMITTABLE_BOUND)
    );
    let shown = plan
        .constraint_magnitude("money", value, Some("eur"))
        .unwrap();
    assert_eq!(serde_json::to_value(shown).unwrap(), COMMITTABLE_BOUND);
}

#[test]
fn oversize_suggest_literal_rejected_at_parse() {
    let joined =
        document::load_parse_err(&measure_spec(&format!("suggest {OVERSIZE_LITERAL} eur")));
    assert_eq!(
        joined,
        format!("source-1.lemma:5:14: Invalid number: '{OVERSIZE_LITERAL}'")
    );
}
