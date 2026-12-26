#![cfg(feature = "compiler")]

//! A `uses -> with` slot bound to a slot that is itself bound to a rule.
//!
//! `outer` binds `middle.x` to its rule `x`. `middle` binds `inner.x` to its own
//! data `x`. A rule of `inner` that reads `x` needs `outer`'s rule `x` evaluated
//! first. Both slots are sealed, so the caller cannot supply either: reporting
//! `middle.x` as missing data leaves the request without a way to succeed.
//!
//! The inner row may be opened first by a read that does not need that slot: the slot
//! stays open until a read needs it.
//!
//! The same chain tracks a dynamic unit in the second half of this file: there the
//! rule is needed to settle a request value written in that unit.

use lemma_engine::{data, Answer, Data, InputValue, Requirement, Value};

#[path = "support/document.rs"]
pub mod document;
use document::present_paths;

const SPECS: &str = r#"
spec inner
data x: number
data y: number
rule double:
    x * 2
rule other:
    y

spec middle
uses inner
    -> with x: x
data x: number
rule via_inner:
    inner.double
rule other_then_double:
    inner.other + inner.double
rule own:
    x

spec outer
uses middle
    -> with x: x
data n: number
rule x:
    n + 1
rule through_two_slots:
    middle.via_inner
rule through_one_slot:
    middle.own
rule other_first:
    middle.other_then_double
spec tracks
uses units: lemma std
data track_length: units.length
data distance: units.length
    -> unit lap: track_in_meter
data energy: measure
    -> unit kcal: 1
data burn: measure
    -> unit kcal_per_meter: kcal/meter
    -> unit kcal_per_lap: kcal/lap
rule track_in_meter:
    track_length as meter as number

spec part
uses units: lemma std
uses tracks
    -> with track_length: track_length
data track_length: units.length
data rate: tracks.burn
rule effort:
    rate

spec node
uses units: lemma std
uses part
    -> with track_length: track_length
data segments: number
data children: node list
rule track_length:
    segments * 10 meter
rule total:
    part.effort + (children -> sum children.total)

spec node_data
uses units: lemma std
uses part
    -> with track_length: track_length
data track_length: units.length
rule total:
    part.effort

spec tree
uses units: lemma std
uses leaf: node
    -> with segments: 5
uses trunk: node
    -> with segments: 5
    -> with children: leaf
rule tree_total:
    trunk.total
"#;

fn evaluate(spec: &str, data: Data) -> Answer {
    document::load_ok(SPECS)
        .evaluate(spec, "2026", "2026", data)
        .expect("evaluation must succeed")
}

fn amount(value: i64, unit: &str) -> InputValue {
    InputValue::Amount(value.into(), unit.into())
}

fn assert_in_unit(answer: &Answer, name: &str, unit: &str, expected: i64) {
    let value = answer[name]
        .amount_in(unit)
        .unwrap_or_else(|| panic!("{name} must settle in {unit}, got {:?}", answer[name]));
    assert!(
        Value::Number(value) == rust_decimal::Decimal::from(expected),
        "{name}: {:?}",
        answer[name]
    );
}

/// 100 kcal per lap of 50 meter is 2 kcal per meter.
fn assert_kcal_per_meter(answer: &Answer, name: &str, expected: i64) {
    assert_in_unit(answer, name, "kcal_per_meter", expected);
}

// =============================================================================
// Plain numbers
// =============================================================================

#[test]
fn slot_bound_to_rule_through_one_slot_settles() {
    let answer = evaluate("outer", data! {"n":1});
    assert_eq!(answer["through_one_slot"], 2);
}

#[test]
fn slot_bound_to_rule_through_two_slots_settles_when_that_rule_is_also_requested() {
    let answer = evaluate("outer", data! {"n":1});
    for (_, outcome) in answer.iter() {
        assert!(
            outcome.value().is_some() || !outcome.violations().is_empty(),
            "{outcome:?}"
        );
    }
    assert_eq!(answer["x"], 2);
    assert_eq!(answer["through_two_slots"], 4);
}

/// The defect in its smallest form: only `through_two_slots` is requested.
#[test]
fn slot_bound_to_rule_through_two_slots_settles() {
    let answer = evaluate("outer", data! {"n":1});
    assert_eq!(answer["through_two_slots"], 4);
}

/// `inner.other` opens the inner row and does not read `x`; `inner.double` reads it next.
#[test]
fn slot_bound_to_rule_through_two_slots_settles_after_another_read_of_the_row() {
    let answer = evaluate("outer", data! {"n":1,"middle.inner.y":3});
    assert_eq!(answer["other_first"], 7);
}

/// The same request without `n`: that is what is missing, not the sealed `middle.x`.
#[test]
fn slot_bound_to_rule_through_two_slots_names_the_data_that_rule_misses() {
    let answer = evaluate("outer", data! {"middle.inner.y":3});
    assert_eq!(present_paths(&answer, "other_first"), ["n"]);
}

// =============================================================================
// Dynamic unit: controls. The same request settles when the rule is not the only path
// =============================================================================

#[test]
fn slot_bound_to_data_settles_request_value_in_dynamic_unit() {
    let answer = evaluate(
        "node_data",
        data! {"track_length":amount(50,"meter"),"part.rate":amount(100,"kcal_per_lap")},
    );
    assert_kcal_per_meter(&answer, "total", 2);
}

#[test]
fn slot_bound_to_rule_settles_when_that_rule_is_also_requested() {
    let answer = evaluate(
        "node",
        data! {"segments":5,"part.rate":amount(100,"kcal_per_lap")},
    );
    assert_in_unit(&answer, "track_length", "meter", 50);
    assert_kcal_per_meter(&answer, "total", 2);
}

#[test]
fn slot_bound_to_rule_settles_request_value_in_static_unit() {
    let answer = evaluate(
        "node",
        data! {"segments":5,"part.rate":amount(2,"kcal_per_meter")},
    );
    assert_kcal_per_meter(&answer, "total", 2);
}

// =============================================================================
// Dynamic unit: the defect
// =============================================================================

/// Only `total` is requested. Its value is written in `kcal_per_lap`, whose
/// scale comes from the rule `track_length` through two sealed slots.
#[test]
fn slot_bound_to_rule_settles_request_value_in_dynamic_unit() {
    let answer = evaluate(
        "node",
        data! {"segments":5,"part.rate":amount(100,"kcal_per_lap")},
    );
    assert_kcal_per_meter(&answer, "total", 2);
}

/// The same chain inside a list row. No rule of the requesting spec can name
/// the row's `track_length`, so requesting every rule does not help.
#[test]
fn slot_bound_to_rule_in_list_row_settles_request_value_in_dynamic_unit() {
    let answer = evaluate(
        "tree",
        data! {
            "leaf.part.rate":amount(100,"kcal_per_lap"),
            "trunk.part.rate":amount(100,"kcal_per_lap"),
            "trunk.children.1.part.rate":amount(100,"kcal_per_lap")
        },
    );
    assert_kcal_per_meter(&answer, "tree_total", 4);
}

/// `burn` has a unit sized by `rate` and one sized by the sealed `track_length`. Settling
/// the value reads `rate` first, which opens the row of `tracks`.
#[test]
fn slot_bound_to_rule_settles_request_value_when_another_unit_is_sized_first() {
    let code = r#"
spec tracks
data track_length: number
data rate: number
data energy: measure
    -> unit kcal: 1
    -> unit snack: rate
data distance: measure
    -> unit meter: 1
    -> unit lap: track_length
data burn: measure
    -> unit snack_per_meter: snack/meter
    -> unit kcal_per_lap: kcal/lap

spec part
uses tracks
    -> with track_length: track_length
data track_length: number
data burn: tracks.burn
rule effort:
    burn

spec node
uses part
    -> with track_length: track_length
data segments: number
rule track_length:
    segments * 10
rule total:
    part.effort
"#;
    let answer = document::load_ok(code)
        .evaluate(
            "node",
            "2026",
            "2026",
            data! {"segments":5,"part.burn":amount(100,"kcal_per_lap"),"part.tracks.rate":2},
        )
        .expect("evaluation must succeed");
    // 100 kcal per lap of 50 meter is 2 kcal per meter; a snack is 2 kcal.
    assert_in_unit(&answer, "total", "kcal_per_lap", 100);
    assert_in_unit(&answer, "total", "snack_per_meter", 1);
}

/// Rows a rule of `middle` makes, whose field is `middle`'s slot, bound by `outer` to a
/// rule of an import or a global that misses data.
#[test]
fn rule_made_rows_over_a_slot_bound_to_a_member_rule_name_its_data() {
    for declaration in ["spec source", "global spec source"] {
        for read in [
            "(rows -> first).x",
            "rows -> sum double",
            "(rows -> first).double",
        ] {
            let code = format!(
                "{declaration}\ndata n: number\nrule x:\n    n + 1\n\nspec inner\ndata x: number\nrule double:\n    x * 2\n\nspec middle\nuses inner\ndata x: number\nrule rows:\n    inner list\n    -> add x: x\nrule out:\n    {read}\n\nspec outer\nuses source\nuses middle\n    -> with x: source.x\nrule total:\n    middle.out\n"
            );
            let answer = document::load_ok(code)
                .evaluate("outer", "2026", "2026", data! {})
                .expect("evaluation must succeed");
            assert_eq!(
                present_paths(&answer, "total"),
                ["source.n"],
                "{declaration}: {read}"
            );
        }
    }
}

/// Rows as a result, whose nested slot is bound from the evaluated spec: through one
/// row, and through a row of a row.
#[test]
fn rows_as_result_with_a_nested_slot_bound_by_the_evaluated_spec() {
    let specs = "spec inner\ndata x: number\nrule double:\n    x * 2\n\nspec line\nuses inner\ndata amount: number\nrule total:\n    inner.double\n\nspec sheet\nuses line\ndata title: number\nrule total:\n    line.total\n\nspec volume\nuses sheet\ndata pages: number\ndata sheets: sheet list\nrule total:\n    sheets -> sum sheets.total\n";
    for (rows, target) in [
        ("uses line\ndata rows: line list\n    -> add amount: 3, inner.x: TARGET", "n"),
        ("uses line\ndata rows: line list\n    -> add amount: 3, inner.x: TARGET", "m"),
        ("uses sheet\ndata rows: sheet list\n    -> add title: 3, line.inner.x: TARGET", "m"),
        (
            "uses volume\nuses s: sheet\n    -> with title: 3\n    -> with line.inner.x: TARGET\nuses b: volume\n    -> with pages: 1\n    -> with sheets: s\ndata rows: volume list\n    -> add b",
            "m",
        ),
        (
            "uses volume\nuses s: sheet\n    -> with title: 3\n    -> with line.inner.x: TARGET\nuses b: volume\n    -> with pages: 1\n    -> with sheets: s\ndata rows: volume list\n    -> add b",
            "n",
        ),
    ] {
        let code = format!(
            "{specs}\nspec outer\ndata n: number\nrule m:\n    n + 0.0\n{}\nrule all_rows:\n    rows\nrule total:\n    rows -> sum rows.total\n",
            rows.replace("TARGET", target)
        );
        let engine = document::load_ok(&code);
        for rules in [
            vec!["all_rows"],
            vec!["all_rows", "total"],
            vec!["total", "all_rows"],
        ] {
            for (inputs, supplied) in [(data! {"n":4}, true), (data! {}, false)] {
                let answer = engine
                    .evaluate("outer", "2026", "2026", inputs)
                    .expect("evaluation must succeed");
                for &rule in &rules {
                    let path = if rule == "all_rows" {
                        "all_rows.1.total"
                    } else {
                        rule
                    };
                    let total = answer
                        .get(path)
                        .unwrap_or_else(|| panic!("{path} is missing: {code}"));
                    if supplied {
                        assert_eq!(total, 8, "{path}: {code}");
                    } else {
                        let causes = total.violations();
                        assert_eq!(causes.len(), 1, "{path}: {causes:?} {code}");
                        assert_eq!(causes[0].requirement, Requirement::Present);
                        assert_eq!(causes[0].path, "n", "{path}: {code}");
                    }
                }
            }
        }
    }
}
