//! Arithmetic on a value of a measure type that extends a type of another spec.
//!
//! `tracks.burn` extends `base.burn` with the unit `kcal_per_lap`. A spec that
//! uses `base` before `tracks` types the result of `rate * 1` as `base.burn`,
//! while the value keeps `kcal_per_lap` as its display unit. Building the response
//! then panics: the display unit is not a unit of the type the rule was given.
//! With `tracks` used first, or without arithmetic, the same request succeeds.

use indexmap::IndexMap;
use lemma::{DateTimeValue, Engine, EvaluateDataValue, SourceType};
use rust_decimal::Decimal;
use std::collections::BTreeMap;

const TYPES: &str = r#"
spec base
data burn: measure
    -> unit kcal_per_meter: 1

spec tracks
uses base
data burn: base.burn
    -> unit kcal_per_lap: 0.02
"#;

const RULES: &str = r#"
data rate: tracks.burn
rule as_is:
    rate
rule times_one:
    rate * 1
"#;

/// Evaluates `rule` of a spec `node` that starts with `uses_lines`, with
/// `rate = 100 kcal_per_lap`.
fn evaluate(uses_lines: &str, rule: &str) -> BTreeMap<String, Decimal> {
    let code = format!("{TYPES}\nspec node\n{uses_lines}\n{RULES}");
    let mut engine = Engine::new();
    engine
        .load([(SourceType::Volatile, code)])
        .expect("specs must load");
    let mut data = IndexMap::new();
    data.insert(
        "rate".to_string(),
        EvaluateDataValue::string("100 kcal_per_lap"),
    );
    let now = DateTimeValue::now();
    let response = engine
        .evaluate(
            None,
            "node",
            Some(&now),
            data,
            Some(&[rule.to_string()]),
            false,
        )
        .expect("evaluation must succeed");
    let result = response.results.get(rule).expect("rule in results");
    assert!(!result.vetoed, "{rule}: got veto {:?}", result.veto_reason);
    result
        .result
        .as_ref()
        .expect("value")
        .measure
        .clone()
        .expect("measure map")
}

/// 100 kcal per lap is 2 kcal per meter.
fn assert_both_units(measure: &BTreeMap<String, Decimal>) {
    assert_eq!(
        measure.get("kcal_per_lap").map(Decimal::to_string),
        Some("100".to_string()),
        "kcal_per_lap column of {measure:?}"
    );
    assert_eq!(
        measure.get("kcal_per_meter").map(Decimal::to_string),
        Some("2".to_string()),
        "kcal_per_meter column of {measure:?}"
    );
}

// =============================================================================
// Controls
// =============================================================================

#[test]
fn value_read_as_is_keeps_the_extended_type() {
    assert_both_units(&evaluate("uses base\nuses tracks", "as_is"));
}

#[test]
fn arithmetic_keeps_the_extended_type_when_the_extension_is_used_first() {
    assert_both_units(&evaluate("uses tracks\nuses base", "times_one"));
}

#[test]
fn arithmetic_keeps_the_extended_type_when_only_the_extension_is_used() {
    assert_both_units(&evaluate("uses tracks", "times_one"));
}

// =============================================================================
// The defect
// =============================================================================

#[test]
fn arithmetic_keeps_the_extended_type_when_the_base_is_used_first() {
    assert_both_units(&evaluate("uses base\nuses tracks", "times_one"));
}

// =============================================================================
// Branches
// =============================================================================

/// `rule chosen` of a spec using `base`, `tracks` and `fields`, whose branches have
/// different extensions of `base.burn`; `rate = 100 kcal_per_lap`.
fn evaluate_branches(rules: &str, rule: &str) -> BTreeMap<String, Decimal> {
    let code = format!(
        r#"{TYPES}
spec fields
uses base
data burn: base.burn
    -> unit kcal_per_field: 0.5

spec node
uses base
uses tracks
uses fields
data plain: base.burn
data rate: tracks.burn
data field_rate: fields.burn
{rules}
"#
    );
    let mut engine = Engine::new();
    engine
        .load([(SourceType::Volatile, code)])
        .expect("specs must load");
    let data = IndexMap::from([
        (
            "plain".to_string(),
            EvaluateDataValue::string("3 kcal_per_meter"),
        ),
        (
            "rate".to_string(),
            EvaluateDataValue::string("100 kcal_per_lap"),
        ),
        (
            "field_rate".to_string(),
            EvaluateDataValue::string("8 kcal_per_field"),
        ),
    ]);
    let now = DateTimeValue::now();
    let response = engine
        .evaluate(
            None,
            "node",
            Some(&now),
            data,
            Some(&[rule.to_string()]),
            false,
        )
        .expect("evaluation must succeed");
    let result = response.results.get(rule).expect("rule in results");
    assert!(!result.vetoed, "{rule}: got veto {:?}", result.veto_reason);
    result
        .result
        .as_ref()
        .expect("value")
        .measure
        .clone()
        .expect("measure map")
}

const TAKEN: &str = "rule chosen:\n    plain\n    unless plain > 1 kcal_per_meter then rate\n";

#[test]
fn a_branch_keeps_the_extension_when_the_default_is_the_base() {
    assert_both_units(&evaluate_branches(TAKEN, "chosen"));
}

#[test]
fn arithmetic_on_such_a_rule_keeps_the_extension() {
    let rules = format!("{TAKEN}\nrule doubled:\n    chosen * 2\n");
    let measure = evaluate_branches(&rules, "doubled");
    assert_eq!(
        measure.get("kcal_per_lap").map(Decimal::to_string),
        Some("200".to_string())
    );
}

#[test]
fn the_base_default_is_still_returned_when_no_branch_is_taken() {
    let rules = "rule chosen:\n    plain\n    unless plain > 9 kcal_per_meter then rate\n";
    let measure = evaluate_branches(rules, "chosen");
    assert_eq!(
        measure.get("kcal_per_meter").map(Decimal::to_string),
        Some("3".to_string())
    );
}

#[test]
fn branches_of_two_extensions_keep_the_unit_of_the_one_taken() {
    let rules = "rule chosen:\n    rate\n    unless plain > 1 kcal_per_meter then field_rate\n";
    let measure = evaluate_branches(rules, "chosen");
    assert_eq!(
        measure.get("kcal_per_field").map(Decimal::to_string),
        Some("8".to_string())
    );
    assert_eq!(
        measure.get("kcal_per_meter").map(Decimal::to_string),
        Some("4".to_string())
    );
}

// =============================================================================
// A value without a unit of its own
// =============================================================================

#[test]
fn adding_an_extension_to_a_unitless_value_keeps_the_unit_of_the_extension() {
    let code = r#"
spec base
data energy: measure
    -> unit kcal: 1
data distance: measure
    -> unit meter: 1
data burn: measure
    -> unit kcal_per_meter: kcal/meter

spec tracks
uses base
data burn: base.burn
    -> unit kcal_per_lap: 0.02 kcal/meter

spec node
uses base
uses tracks
data rate: tracks.burn
rule plain:
    10 kcal / (2 meter)
rule total:
    plain + rate
rule difference:
    plain - rate
"#;
    let mut engine = Engine::new();
    engine
        .load([(SourceType::Volatile, code.to_string())])
        .expect("specs must load");
    let now = DateTimeValue::now();
    let response = engine
        .evaluate(
            None,
            "node",
            Some(&now),
            IndexMap::from([(
                "rate".to_string(),
                EvaluateDataValue::string("100 kcal_per_lap"),
            )]),
            None,
            false,
        )
        .expect("evaluation must succeed");
    let measure = |rule: &str| {
        response.results[rule]
            .result
            .as_ref()
            .expect("value")
            .measure
            .clone()
            .expect("measure map")
    };
    // 100 kcal per lap is 2 kcal per meter.
    assert_eq!(measure("total")["kcal_per_meter"].to_string(), "7");
    assert_eq!(measure("total")["kcal_per_lap"].to_string(), "350");
    assert_eq!(measure("difference")["kcal_per_meter"].to_string(), "3");
}

// =============================================================================
// A value in a unit of an extension, bound to data of the base
// =============================================================================

const BOUND: &str = r#"
spec base
data burn: measure
    -> unit kcal_per_meter: 1

spec tracks
uses base
data burn: base.burn
    -> unit kcal_per_lap: 0.02

spec fields
uses base
data burn: base.burn
    -> unit kcal_per_field: 0.5

spec target
uses base
data a: base.burn
rule as_is: a
rule doubled: a * 2
rule plus: a + 1 kcal_per_meter
rule branch: 1 kcal_per_meter
    unless a > 1 kcal_per_meter then a
rule big: a > 1 kcal_per_meter

spec reader
uses global target
rule as_is: target.a
rule doubled: target.doubled
rule plus: target.plus
rule branch: target.branch
rule big: target.big

spec node
uses base
uses tracks
uses fields
data rate: tracks.burn
data other: fields.burn
data pick: boolean
rule rule_rate: rate
rule chosen: other
    unless pick then rate
"#;

/// Every rule of `target` reads `a` bound to 100 kcal per lap, which is 2 kcal per meter.
/// `read` is the expression reading member `{}` of the bound instance.
fn assert_bound(declarations: &str, read: &str) {
    for (member, expected) in [("as_is", 2), ("doubled", 4), ("plus", 3), ("branch", 2)] {
        for explain in [false, true] {
            let result = bound_result(declarations, read, member, explain);
            let measure = result.result.expect("value").measure.expect("measure map");
            assert_eq!(
                measure["kcal_per_meter"],
                Decimal::from(expected),
                "{member}, explain {explain}: {measure:?}"
            );
            assert_eq!(
                measure["kcal_per_lap"],
                Decimal::from(expected * 50),
                "{member}, explain {explain}: {measure:?}"
            );
        }
    }
    for explain in [false, true] {
        let result = bound_result(declarations, read, "big", explain);
        assert_eq!(result.result(), Some("true"), "big, explain {explain}");
    }
}

fn bound_result(declarations: &str, read: &str, member: &str, explain: bool) -> lemma::RuleResult {
    let code = format!(
        "{BOUND}\n{declarations}\nrule result:\n    {}\n",
        read.replace("{}", member)
    );
    let mut engine = Engine::new();
    engine
        .load([(SourceType::Volatile, code)])
        .expect("specs must load");
    let data = [
        ("rate", "100 kcal_per_lap"),
        ("other", "8 kcal_per_field"),
        ("pick", "true"),
    ]
    .map(|(name, value)| (name.to_string(), EvaluateDataValue::string(value)));
    let now = DateTimeValue::now();
    let response = engine
        .evaluate(
            None,
            "node",
            Some(&now),
            IndexMap::from(data),
            Some(&["result".to_string()]),
            explain,
        )
        .expect("evaluation must succeed");
    let result = response.results["result"].clone();
    assert!(!result.vetoed, "{member}: veto {:?}", result.veto_reason);
    result
}

macro_rules! bound_tests {
    ($($name:ident: $declarations:expr, $read:expr;)*) => {
        $(
            #[test]
            fn $name() {
                assert_bound($declarations, $read);
            }
        )*
    };
}

bound_tests! {
    uses_with_data: "uses target\n    -> with a: rate", "target.{}";
    uses_with_rule: "uses target\n    -> with a: rule_rate", "target.{}";
    uses_with_branches: "uses target\n    -> with a: chosen", "target.{}";
    spec_written_row_with_data: "uses target\ndata rows: target list\n    -> with a: rate", "(rows -> first).{}";
    spec_written_row_with_rule: "uses target\ndata rows: target list\n    -> with a: rule_rate", "(rows -> first).{}";
    spec_written_row_with_branches: "uses target\ndata rows: target list\n    -> with a: chosen", "(rows -> first).{}";
    rule_made_row_with_data: "uses target\nrule rows: target list\n    -> with a: rate", "(rows -> first).{}";
    rule_made_row_with_rule: "uses target\nrule rows: target list\n    -> with a: rule_rate", "(rows -> first).{}";
    rule_made_row_with_literal: "uses target\nrule rows: target list\n    -> with a: 100 kcal_per_lap", "(rows -> first).{}";
    rule_made_row_with_branches: "uses target\nrule rows: target list\n    -> with a: chosen", "(rows -> first).{}";
    provider_with_data: "uses global target\n    -> with a: rate\nuses reader", "reader.{}";
    provider_with_rule: "uses global target\n    -> with a: rule_rate\nuses reader", "reader.{}";
    provider_with_branches: "uses global target\n    -> with a: chosen\nuses reader", "reader.{}";
}

/// A sum over such rows, whose members are typed by the base.
#[test]
fn sums_over_rows_bound_to_an_extension() {
    for rows in [
        "data rows: target list\n    -> with a: rate",
        "rule rows: target list\n    -> with a: rate",
    ] {
        for (member, expected) in [("as_is", 2), ("doubled", 4), ("plus", 3), ("branch", 2)] {
            for explain in [false, true] {
                let result = bound_result(
                    &format!("uses target\n{rows}"),
                    "rows -> sum {}",
                    member,
                    explain,
                );
                let measure = result.result.expect("value").measure.expect("measure map");
                assert_eq!(
                    measure["kcal_per_meter"],
                    Decimal::from(expected),
                    "{rows} {member}, explain {explain}"
                );
            }
        }
    }
}

/// The instance itself as a result: its rows of data and rules are in the response.
#[test]
fn an_instance_bound_to_an_extension_as_result() {
    for rows in [
        "data rows: target list\n    -> with a: rate",
        "rule rows: target list\n    -> with a: rate",
    ] {
        let result = bound_result(&format!("uses target\n{rows}"), "rows", "", false);
        assert!(result.result().is_some(), "{rows}");
    }
}
