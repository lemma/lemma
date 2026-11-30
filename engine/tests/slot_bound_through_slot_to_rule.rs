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

use indexmap::IndexMap;
use lemma::{DateTimeValue, Engine, EvaluateDataValue, RuleResult, SourceType};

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
uses lemma units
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
uses lemma units
uses tracks
    -> with track_length: track_length
data track_length: units.length
data rate: tracks.burn
rule effort:
    rate

spec node
uses lemma units
uses part
    -> with track_length: track_length
data segments: number
data children: node list
rule track_length:
    segments * 10 meter
rule total:
    part.effort + (children -> sum children.total)

spec node_data
uses lemma units
uses part
    -> with track_length: track_length
data track_length: units.length
rule total:
    part.effort

spec tree
uses lemma units
uses leaf: node
    -> with segments: 5
uses trunk: node
    -> with segments: 5
    -> with children: leaf
rule tree_total:
    trunk.total
"#;

fn engine() -> Engine {
    let mut engine = Engine::new();
    engine
        .load([(SourceType::Volatile, SPECS.to_string())])
        .expect("specs must load");
    engine
}

fn data(pairs: &[(&str, &str)]) -> IndexMap<String, EvaluateDataValue> {
    pairs
        .iter()
        .map(|(k, v)| (k.to_string(), EvaluateDataValue::string(*v)))
        .collect()
}

fn evaluate(spec: &str, pairs: &[(&str, &str)], rules: Option<&[String]>) -> lemma::Response {
    let now = DateTimeValue::now();
    engine()
        .evaluate(None, spec, Some(&now), data(pairs), rules, false)
        .expect("evaluation must succeed")
}

fn rule<'a>(response: &'a lemma::Response, name: &str) -> &'a RuleResult {
    response.results.get(name).unwrap_or_else(|| {
        panic!(
            "rule '{name}' missing from results: {:?}",
            response.results.keys().collect::<Vec<_>>()
        )
    })
}

fn assert_number(response: &lemma::Response, name: &str, expected: &str) {
    let r = rule(response, name);
    assert!(
        !r.vetoed,
        "{name}: must settle, got veto {:?} with missing data {:?}",
        r.veto_reason,
        r.missing_data()
    );
    let number = r
        .result
        .as_ref()
        .expect("value")
        .number
        .as_ref()
        .expect("number");
    assert_eq!(number.to_string(), expected, "{name}");
}

/// 100 kcal per lap of 50 meter is 2 kcal per meter.
fn assert_kcal_per_meter(response: &lemma::Response, name: &str, expected: &str) {
    let r = rule(response, name);
    assert!(
        !r.vetoed,
        "{name}: must settle, got veto {:?} with missing data {:?}",
        r.veto_reason,
        r.missing_data()
    );
    let kcal_per_meter = r
        .result
        .as_ref()
        .expect("value")
        .measure
        .as_ref()
        .expect("measure map")
        .get("kcal_per_meter")
        .expect("kcal_per_meter column");
    assert_eq!(kcal_per_meter.to_string(), expected, "{name}");
}

// =============================================================================
// Plain numbers
// =============================================================================

#[test]
fn slot_bound_to_rule_through_one_slot_settles() {
    let response = evaluate(
        "outer",
        &[("n", "1")],
        Some(&["through_one_slot".to_string()]),
    );
    assert_number(&response, "through_one_slot", "2");
}

#[test]
fn slot_bound_to_rule_through_two_slots_settles_when_that_rule_is_also_requested() {
    let response = evaluate("outer", &[("n", "1")], None);
    assert_number(&response, "through_two_slots", "4");
}

/// The defect in its smallest form: only `through_two_slots` is requested.
#[test]
fn slot_bound_to_rule_through_two_slots_settles() {
    let response = evaluate(
        "outer",
        &[("n", "1")],
        Some(&["through_two_slots".to_string()]),
    );
    assert_number(&response, "through_two_slots", "4");
}

/// `inner.other` opens the inner row and does not read `x`; `inner.double` reads it next.
#[test]
fn slot_bound_to_rule_through_two_slots_settles_after_another_read_of_the_row() {
    let response = evaluate(
        "outer",
        &[("n", "1"), ("middle.inner.y", "3")],
        Some(&["other_first".to_string()]),
    );
    assert_number(&response, "other_first", "7");
}

/// The same request without `n`: that is what is missing, not the sealed `middle.x`.
#[test]
fn slot_bound_to_rule_through_two_slots_names_the_data_that_rule_misses() {
    let response = evaluate(
        "outer",
        &[("middle.inner.y", "3")],
        Some(&["other_first".to_string()]),
    );
    assert_eq!(rule(&response, "other_first").missing_data(), ["n"]);
}

// =============================================================================
// Dynamic unit: controls. The same request settles when the rule is not the only path
// =============================================================================

#[test]
fn slot_bound_to_data_settles_request_value_in_dynamic_unit() {
    let response = evaluate(
        "node_data",
        &[
            ("track_length", "50 meter"),
            ("part.rate", "100 kcal_per_lap"),
        ],
        Some(&["total".to_string()]),
    );
    assert_kcal_per_meter(&response, "total", "2");
}

#[test]
fn slot_bound_to_rule_settles_when_that_rule_is_also_requested() {
    let response = evaluate(
        "node",
        &[("segments", "5"), ("part.rate", "100 kcal_per_lap")],
        None,
    );
    assert_kcal_per_meter(&response, "total", "2");
}

#[test]
fn slot_bound_to_rule_settles_request_value_in_static_unit() {
    let response = evaluate(
        "node",
        &[("segments", "5"), ("part.rate", "2 kcal_per_meter")],
        Some(&["total".to_string()]),
    );
    assert_kcal_per_meter(&response, "total", "2");
}

// =============================================================================
// Dynamic unit: the defect
// =============================================================================

/// Only `total` is requested. Its value is written in `kcal_per_lap`, whose
/// scale comes from the rule `track_length` through two sealed slots.
#[test]
fn slot_bound_to_rule_settles_request_value_in_dynamic_unit() {
    let response = evaluate(
        "node",
        &[("segments", "5"), ("part.rate", "100 kcal_per_lap")],
        Some(&["total".to_string()]),
    );
    assert_kcal_per_meter(&response, "total", "2");
}

/// The same chain inside a list row. No rule of the requesting spec can name
/// the row's `track_length`, so requesting every rule does not help.
#[test]
fn slot_bound_to_rule_in_list_row_settles_request_value_in_dynamic_unit() {
    let response = evaluate(
        "tree",
        &[
            ("leaf.part.rate", "100 kcal_per_lap"),
            ("trunk.part.rate", "100 kcal_per_lap"),
            ("trunk.children.1.part.rate", "100 kcal_per_lap"),
        ],
        None,
    );
    assert_kcal_per_meter(&response, "tree_total", "4");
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
            data(&[
                ("segments", "5"),
                ("part.burn", "100 kcal_per_lap"),
                ("part.tracks.rate", "2"),
            ]),
            Some(&["total".to_string()]),
            false,
        )
        .expect("evaluation must succeed");
    let total = rule(&response, "total");
    assert!(
        !total.vetoed,
        "total: must settle, got veto {:?} with missing data {:?}",
        total.veto_reason,
        total.missing_data()
    );
    let measure = total
        .result
        .as_ref()
        .expect("value")
        .measure
        .as_ref()
        .expect("measure map");
    // 100 kcal per lap of 50 meter is 2 kcal per meter; a snack is 2 kcal.
    assert_eq!(measure["kcal_per_lap"].to_string(), "100");
    assert_eq!(measure["snack_per_meter"].to_string(), "1");
}

/// Rows a rule of `middle` makes, whose field is `middle`'s slot, bound by `outer` to a
/// rule of an import or a global that misses data.
#[test]
fn rule_made_rows_over_a_slot_bound_to_a_member_rule_name_its_data() {
    for (uses, key) in [
        ("uses source", "source.n"),
        ("uses global source", "global.source.n"),
    ] {
        for read in [
            "(rows -> first).x",
            "rows -> sum double",
            "(rows -> first).double",
        ] {
            let code = format!(
                "spec source\ndata n: number\nrule x:\n    n + 1\n\nspec inner\ndata x: number\nrule double:\n    x * 2\n\nspec middle\nuses inner\ndata x: number\nrule rows:\n    inner list\n    -> with x: x\nrule out:\n    {read}\n\nspec outer\n{uses}\nuses middle\n    -> with x: source.x\nrule total:\n    middle.out\n"
            );
            let mut engine = Engine::new();
            engine
                .load([(SourceType::Volatile, code)])
                .expect("specs must load");
            let now = DateTimeValue::now();
            let response = engine
                .evaluate(None, "outer", Some(&now), IndexMap::new(), None, false)
                .expect("evaluation must succeed");
            assert_eq!(rule(&response, "total").missing_data(), [key], "{read}");
        }
    }
}

/// Rows as a result, whose nested slot is bound from the evaluated spec: through one
/// row, and through a row of a row.
#[test]
fn rows_as_result_with_a_nested_slot_bound_by_the_evaluated_spec() {
    let specs = "spec inner\ndata x: number\nrule double:\n    x * 2\n\nspec line\nuses inner\ndata amount: number\nrule total:\n    inner.double\n\nspec sheet\nuses line\ndata title: number\nrule total:\n    line.total\n\nspec book\nuses sheet\ndata pages: number\ndata sheets: sheet list\nrule total:\n    sheets -> sum sheets.total\n";
    for (rows, target) in [
        ("uses line\ndata rows: line list\n    -> with amount: 3, inner.x: TARGET", "n"),
        ("uses line\ndata rows: line list\n    -> with amount: 3, inner.x: TARGET", "m"),
        ("uses sheet\ndata rows: sheet list\n    -> with title: 3, line.inner.x: TARGET", "m"),
        (
            "uses book\nuses s: sheet\n    -> with title: 3\n    -> with line.inner.x: TARGET\nuses b: book\n    -> with pages: 1\n    -> with sheets: s\ndata rows: book list\n    -> with b",
            "m",
        ),
        (
            "uses book\nuses s: sheet\n    -> with title: 3\n    -> with line.inner.x: TARGET\nuses b: book\n    -> with pages: 1\n    -> with sheets: s\ndata rows: book list\n    -> with b",
            "n",
        ),
    ] {
        let code = format!(
            "{specs}\nspec outer\ndata n: number\nrule m:\n    n + 0.0\n{}\nrule all_rows:\n    rows\nrule total:\n    rows -> sum rows.total\n",
            rows.replace("TARGET", target)
        );
        let mut engine = Engine::new();
        engine
            .load([(SourceType::Volatile, code.clone())])
            .unwrap_or_else(|e| panic!("specs must load: {e:?}\n{code}"));
        let now = DateTimeValue::now();
        for rules in [vec!["all_rows"], vec!["all_rows", "total"], vec!["total", "all_rows"]] {
            let rules: Vec<String> = rules.into_iter().map(str::to_string).collect();
            let response = engine
                .evaluate(None, "outer", Some(&now), data(&[("n", "4")]), Some(&rules), false)
                .expect("evaluation must succeed");
            let json = serde_json::to_string(&lemma::api::Response::from(&response)).expect("json");
            assert!(json.contains("\"number\":\"8\""), "{code}\n{json}");

            let response = engine
                .evaluate(None, "outer", Some(&now), data(&[]), Some(&rules), false)
                .expect("evaluation must succeed");
            let json = serde_json::to_string(&lemma::api::Response::from(&response)).expect("json");
            assert!(json.contains("Required data 'n' was not provided."), "{code}\n{json}");
        }
    }
}
