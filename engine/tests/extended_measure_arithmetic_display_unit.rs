#![cfg(feature = "compiler")]

//! Arithmetic, branches and bindings on a value of a measure type that extends a type of
//! another spec. The value reads in every unit of its family, whatever `uses` comes first.

#[path = "support/document.rs"]
pub mod document;

use lemma_engine::{data, Data, Outcome, Rational, Value};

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

fn outcome(code: &str, rule: &str, input: Data) -> Outcome {
    let answer = document::load_ok(code)
        .evaluate("node", "2026", "2026", input)
        .expect("evaluate");
    let result = answer[rule].clone();
    assert!(result.violations().is_empty(), "{rule}: {result:?}");
    result
}

fn assert_magnitude(outcome: &Outcome, unit: &str, expected: i64) {
    assert_eq!(
        outcome.amount_in(unit),
        Some(Rational::from(expected)),
        "{unit} of {outcome:?}"
    );
}

/// Evaluates `rule` of a spec `node` that starts with `uses_lines`, with
/// `rate = 100 kcal_per_lap`.
fn evaluate(uses_lines: &str, rule: &str) -> Outcome {
    outcome(
        &format!("{TYPES}\nspec node\n{uses_lines}\n{RULES}"),
        rule,
        data! {"rate": "100 kcal_per_lap"},
    )
}

/// 100 kcal per lap is 2 kcal per meter.
fn assert_both_units(outcome: &Outcome) {
    assert_magnitude(outcome, "kcal_per_meter", 2);
    assert_magnitude(outcome, "kcal_per_lap", 100);
}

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

#[test]
fn arithmetic_keeps_the_extended_type_when_the_base_is_used_first() {
    assert_both_units(&evaluate("uses base\nuses tracks", "times_one"));
}

// =============================================================================
// Branches
// =============================================================================

/// `rule chosen` of a spec using `base`, `tracks` and `fields`, whose branches have
/// different extensions of `base.burn`; `rate = 100 kcal_per_lap`.
fn evaluate_branches(rules: &str, rule: &str) -> Outcome {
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
    outcome(
        &code,
        rule,
        data! {
            "plain": "3 kcal_per_meter",
            "rate": "100 kcal_per_lap",
            "field_rate": "8 kcal_per_field"
        },
    )
}

const TAKEN: &str = "rule chosen:\n    plain\n    unless plain > 1 kcal_per_meter then rate\n";

#[test]
fn a_branch_keeps_the_extension_when_the_default_is_the_base() {
    assert_both_units(&evaluate_branches(TAKEN, "chosen"));
}

#[test]
fn arithmetic_on_such_a_rule_keeps_the_extension() {
    let rules = format!("{TAKEN}\nrule doubled:\n    chosen * 2\n");
    let chosen = evaluate_branches(&rules, "doubled");
    assert_magnitude(&chosen, "kcal_per_lap", 200);
}

#[test]
fn the_base_default_is_still_returned_when_no_branch_is_taken() {
    let rules = "rule chosen:\n    plain\n    unless plain > 9 kcal_per_meter then rate\n";
    let chosen = evaluate_branches(rules, "chosen");
    assert_magnitude(&chosen, "kcal_per_meter", 3);
}

#[test]
fn branches_of_two_extensions_keep_the_unit_of_the_one_taken() {
    let rules = "rule chosen:\n    rate\n    unless plain > 1 kcal_per_meter then field_rate\n";
    let chosen = evaluate_branches(rules, "chosen");
    assert_magnitude(&chosen, "kcal_per_field", 8);
    assert_magnitude(&chosen, "kcal_per_meter", 4);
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
    let measure = |rule: &str| outcome(code, rule, data! {"rate": "100 kcal_per_lap"});
    // 100 kcal per lap is 2 kcal per meter.
    assert_magnitude(&measure("total"), "kcal_per_meter", 7);
    assert_magnitude(&measure("total"), "kcal_per_lap", 350);
    assert_magnitude(&measure("difference"), "kcal_per_meter", 3);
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
uses target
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
    let result = bound_result(declarations, read, "big");
    assert!(matches!(result.value(), Some(Value::Boolean(true))));
    assert_explained(&result);
    let measures = [("as_is", 2), ("doubled", 4), ("plus", 3), ("branch", 2)]
        .map(|(member, expected)| (bound_result(declarations, read, member), expected));
    for (result, expected) in &measures {
        assert_magnitude(result, "kcal_per_meter", *expected);
        assert_explained(result);
    }
    for (result, expected) in &measures {
        assert_magnitude(result, "kcal_per_lap", expected * 50);
    }
}

fn assert_explained(result: &Outcome) {
    let root = result.explain().root().expect("explained rule");
    assert_eq!(root.format(), result.format());
}

fn bound_result(declarations: &str, read: &str, member: &str) -> Outcome {
    // `reader` reads the repository input `target`.
    let specs = if read.starts_with("reader.") {
        BOUND.replace("\nspec target\n", "\nglobal spec target\n")
    } else {
        BOUND.to_owned()
    };
    outcome(
        &format!(
            "{specs}\n{declarations}\nrule result:\n    {}\n",
            read.replace("{}", member)
        ),
        "result",
        data! {"rate": "100 kcal_per_lap", "other": "8 kcal_per_field", "pick": true},
    )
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
    provider_with_data: "uses reader\n    -> with target.a: rate", "reader.{}";
    provider_with_rule: "uses reader\n    -> with target.a: rule_rate", "reader.{}";
    provider_with_branches: "uses reader\n    -> with target.a: chosen", "reader.{}";
}

/// A sum over such rows, whose members are typed by the base.
#[test]
fn sums_over_rows_bound_to_an_extension() {
    for rows in [
        "data rows: target list\n    -> with a: rate",
        "rule rows: target list\n    -> with a: rate",
    ] {
        for (member, expected) in [("as_is", 2), ("doubled", 4), ("plus", 3), ("branch", 2)] {
            let result = bound_result(&format!("uses target\n{rows}"), "rows -> sum {}", member);
            assert_magnitude(&result, "kcal_per_meter", expected);
            assert_explained(&result);
        }
    }
}

/// The instance itself as a result: its rows of data and rules are in the answer.
#[test]
fn an_instance_bound_to_an_extension_as_result() {
    for rows in [
        "data rows: target list\n    -> with a: rate",
        "rule rows: target list\n    -> with a: rate",
    ] {
        let code = format!("{BOUND}\nuses target\n{rows}\nrule result:\n    rows\n");
        let answer = document::load_ok(code)
            .evaluate(
                "node",
                "2026",
                "2026",
                data! {"rate": "100 kcal_per_lap", "other": "8 kcal_per_field", "pick": true},
            )
            .expect("evaluate");
        assert!(answer["result"].value().is_some(), "{rows}");
        for (member, expected) in [("a", 2), ("doubled", 4)] {
            let path = format!("result.1.{member}");
            let value = answer
                .get(&path)
                .unwrap_or_else(|| panic!("{path}: {rows}"));
            assert_magnitude(&value, "kcal_per_meter", expected);
        }
    }
}
