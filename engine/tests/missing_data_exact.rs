#![cfg(feature = "compiler")]
//! The missing-data contract from 0.11.5, including partial requests.
#[path = "support/migration.rs"]
mod migration;
use indexmap::IndexMap;
use lemma_engine::{Data, Engine, InputValue, Plan};
use std::collections::BTreeSet;

fn load(code: &str) -> Plan {
    let mut engine = Engine::new();
    engine.load(code).unwrap();
    engine.plan("main").unwrap()
}
type Inputs<'a> = &'a [(&'a str, &'a str)];

fn data(inputs: Inputs) -> Data {
    let mut data = Data::new();
    for &(key, value) in inputs {
        let v = match value {
            "true" => InputValue::Boolean(true),
            "false" => InputValue::Boolean(false),
            number => InputValue::Integer(number.parse::<i64>().unwrap()),
        };
        data.insert(key, v);
    }
    data
}

fn assert_missing(code: &str, inputs: Inputs, expected: &[&str]) {
    let plan = load(code);
    for explain in [false, true] {
        let answer = plan.evaluate("2026", "2026", data(inputs)).unwrap();
        let result = &answer["r"];
        if explain {
            result.explain();
        }
        assert_eq!(result.needed().paths(), expected, "given {inputs:?}");
        for path in expected {
            assert!(result.needed().contains(path));
        }
        for (name, _) in answer.iter() {
            if result.options(name).is_some() {
                assert!(expected.contains(&name));
            }
        }
    }
}

fn assert_result(code: &str, inputs: Inputs, expected: &str) {
    let answer = load(code).evaluate("2026", "2026", data(inputs)).unwrap();
    assert_eq!(answer["r"].format(), Some(expected));
}

/// Spec `main` with numbers `x`, `y`, `z`, booleans `a`, `b`, `c` and `rules`.
fn main_spec(rules: &str) -> String {
    format!(
        "spec main\ndata x: number\ndata y: number\ndata z: number\ndata a: boolean\ndata b: boolean\ndata c: boolean\nrule stop: veto \"stop\"\n{rules}\n"
    )
}

// =============================================================================
// A condition below an undecided one that is already decided
// =============================================================================

#[test]
fn a_true_condition_below_rules_out_the_default() {
    assert_missing(
        &main_spec("rule r: x\n  unless c then 5\n  unless b then 7"),
        &[("c", "true")],
        &["b"],
    );
}

#[test]
fn a_false_condition_below_keeps_the_default() {
    assert_missing(
        &main_spec("rule r: x\n  unless c then 5\n  unless b then 7"),
        &[("c", "false")],
        &["b", "x"],
    );
}

#[test]
fn a_negated_condition_below_rules_out_the_default() {
    assert_missing(
        &main_spec("rule r: x\n  unless not(c) then 5\n  unless b then 7"),
        &[("c", "false")],
        &["b"],
    );
}

#[test]
fn a_comparison_below_rules_out_the_default() {
    assert_missing(
        &main_spec("rule r: x\n  unless y > 1 then 5\n  unless b then 7"),
        &[("y", "3")],
        &["b"],
    );
}

#[test]
fn a_conjunction_below_rules_out_the_default() {
    assert_missing(
        &main_spec("rule r: x\n  unless c and a then 5\n  unless b then 7"),
        &[("c", "true"), ("a", "true")],
        &["b"],
    );
}

#[test]
fn a_disjunction_below_rules_out_the_default() {
    assert_missing(
        &main_spec("rule r: x\n  unless c or a then 5\n  unless b then 7"),
        &[("c", "true")],
        &["b"],
    );
}

#[test]
fn a_rule_below_rules_out_the_default() {
    assert_missing(
        &main_spec("rule g: c\nrule r: x\n  unless g then 5\n  unless b then 7"),
        &[("c", "true")],
        &["b"],
    );
}

#[test]
fn a_constant_rule_below_rules_out_the_default() {
    assert_missing(
        &main_spec("rule g: 2 > 1\nrule r: x\n  unless g then 5\n  unless b then 7"),
        &[],
        &["b"],
    );
}

#[test]
fn a_branch_below_that_wins_keeps_its_own_data() {
    assert_missing(
        &main_spec("rule r: x\n  unless c then z\n  unless b then 7"),
        &[("c", "true")],
        &["b", "z"],
    );
}

#[test]
fn a_branch_below_that_wins_rules_out_the_arms_under_it() {
    assert_missing(
        &main_spec("rule r: x\n  unless a then y\n  unless c then 5\n  unless b then 7"),
        &[("c", "true")],
        &["b"],
    );
}

#[test]
fn an_open_condition_between_stays_needed() {
    assert_missing(
        &main_spec("rule r: x\n  unless c then 5\n  unless a then 6\n  unless b then 7"),
        &[("c", "true")],
        &["b", "a"],
    );
}

#[test]
fn a_branch_below_that_wins_with_a_veto_rules_out_the_default() {
    assert_missing(
        &main_spec("rule r: x\n  unless c then veto \"closed\"\n  unless b then 7"),
        &[("c", "true")],
        &["b"],
    );
}

#[test]
fn a_vetoed_condition_below_rules_out_the_default() {
    assert_missing(
        &main_spec("rule r: x\n  unless stop > 1 then 5\n  unless b then 7"),
        &[],
        &["b"],
    );
}

#[test]
fn a_vetoed_condition_below_rules_out_its_own_branch() {
    assert_missing(
        &main_spec("rule r: x\n  unless stop > 1 then z\n  unless b then 7"),
        &[],
        &["b"],
    );
}

#[test]
fn a_condition_that_fails_its_type_below_rules_out_the_default() {
    assert_missing(
        &main_spec(
            "data n: number\n  -> maximum 9\nrule r: x\n  unless n > 1 then 5\n  unless b then 7",
        ),
        &[("n", "99")],
        &["b"],
    );
}

#[test]
fn a_numeric_sum_can_type_a_veto_without_hiding_operand_sources() {
    use lemma_engine::Requirement::{Present, Stated};

    let plan = load(&main_spec("rule r: 1\n  unless b then (x + y) * stop"));
    let answer = plan
        .evaluate("2026", "2026", data(&[("b", "true")]))
        .unwrap();
    let causes = answer["r"].violations();
    assert_eq!(
        causes
            .iter()
            .map(|cause| (cause.path.as_str(), &cause.requirement))
            .collect::<Vec<_>>(),
        [("x", &Present), ("y", &Present), ("stop", &Stated)]
    );
    assert_result(
        &main_spec("rule r: 1\n  unless b then (x + y) * stop"),
        &[("b", "false")],
        "1",
    );
}

fn assert_strict_replay(code: &str, failing_branch: bool, sources: &[&str]) {
    use lemma_engine::runtime::{Input, ReqVal, Requirement, ResultValue};

    let plan = migration::saved_plan(code, "main");
    assert!(migration::pending(
        &plan,
        "r",
        "b",
        &["a", "c", "x", "y", "z"]
    ));
    let mut input = Input::default();
    input.set(&plan, "b", ReqVal::Bool(failing_branch)).unwrap();
    let mut answer = plan.evaluate(input).unwrap();
    let Some(ResultValue::Violation(violations)) = answer.get("r").unwrap() else {
        panic!("expected a strict violation")
    };
    assert_eq!(violations.len(), sources.len());
    for (cause, &path) in violations.iter().zip(sources) {
        assert_eq!(cause.path, path);
        assert_eq!(
            cause.requirement,
            if path == "stop" {
                Requirement::Stated
            } else {
                Requirement::Present
            }
        );
    }
}

/// A branch that is a veto whatever the missing data is needs none of it.
#[test]
fn an_open_branch_that_is_a_veto_anyway_rules_out_its_data() {
    for (body, sources) in [
        ("x + stop", &["x", "stop"][..]),
        ("stop + x", &["stop", "x"]),
        ("x * stop", &["x", "stop"]),
        ("x - stop", &["x", "stop"]),
        ("stop / x", &["stop", "x"]),
        ("(x + y) * stop", &["x", "y", "stop"]),
    ] {
        let code = main_spec(&format!("rule r: 1\n  unless b then {body}"));
        assert_missing(&code, &[], &["b"]);
        assert_strict_replay(&code, true, sources);
    }
}

#[test]
fn an_open_branch_that_has_its_value_rules_out_the_rest() {
    assert_missing(
        &main_spec("rule q: a and c\nrule r: 1\n  unless b then 2\n  unless y > 1 and q then 3"),
        &[("a", "false")],
        &["b"],
    );
    assert_missing(
        &main_spec("rule q: x\n  unless c then 5\nrule r: q\n  unless b then q + 1"),
        &[("c", "true")],
        &["b"],
    );
}

#[test]
fn a_branch_below_that_is_a_veto_anyway_rules_out_its_data() {
    let code = main_spec("rule q: 1\n  unless c then x\n  unless stop > 1 then x\nrule p: 2\n  unless y > 1 then 3\nrule r: p + q\n  unless b then 1");
    assert_missing(&code, &[], &["b"]);
    assert_strict_replay(&code, false, &["y", "stop"]);
}

// =============================================================================
// The same through what reads the rule
// =============================================================================

const DECIDED: &str = "rule q: x\n  unless c then 5\n  unless b then 7\n";

#[test]
fn a_reference_to_the_rule_misses_the_same() {
    let code = main_spec(&format!("{DECIDED}rule r: q"));
    assert_missing(&code, &[("c", "true")], &["b"]);
}

#[test]
fn arithmetic_on_the_rule_misses_the_same() {
    let code = main_spec(&format!("{DECIDED}rule r: q + z"));
    assert_missing(&code, &[("c", "true"), ("z", "1")], &["b"]);
}

#[test]
fn a_condition_on_the_rule_misses_the_same() {
    let code = main_spec(&format!("{DECIDED}rule r: 1\n  unless q is z then 2"));
    assert_missing(&code, &[("c", "true"), ("z", "1")], &["b"]);
}

#[test]
fn a_branch_that_is_the_rule_misses_the_same() {
    let code = main_spec(&format!("{DECIDED}rule r: z\n  unless a then q"));
    assert_missing(&code, &[("c", "true"), ("a", "true")], &["b"]);
}

#[test]
fn folded_arithmetic_on_the_rule_misses_the_same() {
    let code = main_spec(&format!("{DECIDED}rule r: q + 0"));
    assert_missing(&code, &[("c", "true")], &["b"]);
}

#[test]
fn a_used_spec_misses_the_same() {
    assert_missing(
        "spec inner\ndata x: number\ndata b: boolean\ndata c: boolean\nrule q: x\n  unless c then 5\n  unless b then 7\n\nspec main\nuses inner\nrule r: inner.q\n",
        &[("inner.c", "true")],
        &["inner.b"],
    );
}

#[test]
fn a_spec_two_uses_deep_misses_the_same() {
    assert_missing(
        "spec inner\ndata x: number\ndata b: boolean\ndata c: boolean\nrule q: x\n  unless c then 5\n  unless b then 7\n\nspec middle\nuses inner\nrule q: inner.q\n\nspec main\nuses middle\nrule r: middle.q\n",
        &[("middle.inner.c", "true")],
        &["middle.inner.b"],
    );
}

#[test]
fn a_global_misses_the_same() {
    assert_missing(
        "global spec inner\ndata x: number\ndata b: boolean\ndata c: boolean\nrule q: x\n  unless c then 5\n  unless b then 7\n\nspec main\nuses inner\nrule r: inner.q\n",
        &[("inner.c", "true")],
        &["inner.b"],
    );
}

const WIRED: &str = "spec inner\ndata x: number\ndata b: boolean\ndata c: boolean\nrule q: x\n  unless c then 5\n  unless b then 7\n\nspec main\nuses inner\n  -> with x: worth\n  -> with c: known\ndata n: number\ndata known: boolean\nrule worth: n + 1\nrule r: inner.q\n";

/// `inner.x` is bound to a rule that misses `n`; nothing can read it.
#[test]
fn a_slot_bound_to_a_rule_misses_the_same() {
    assert_missing(WIRED, &[("known", "true")], &["inner.b"]);
}

#[test]
fn a_slot_bound_to_a_rule_that_is_read_names_its_data() {
    assert_missing(WIRED, &[("known", "false")], &["inner.b", "n"]);
}

#[test]
fn a_slot_bound_to_a_condition_that_misses_data_names_that_data() {
    assert_missing(
        "spec inner\ndata x: number\ndata b: boolean\ndata c: boolean\nrule q: x\n  unless c then 5\n  unless b then 7\n\nspec main\nuses inner\n  -> with b: open\ndata n: number\nrule open: n > 1\nrule r: inner.q\n",
        &[("inner.c", "true")],
        &["n"],
    );
}

const ROW: &str = "spec row\ndata x: number\ndata b: boolean\ndata c: boolean\nrule q: x\n  unless c then 5\n  unless b then 7\n\n";

fn one_row(pairs: Inputs) -> Data {
    lemma_engine::data! {"rows":vec![data(pairs)]}
}

#[test]
fn a_request_row_misses_the_same() {
    let engine = load(&format!(
        "{ROW}spec main\nuses row\ndata rows: row list\nrule r: rows -> sum rows.q\n"
    ));
    let response = engine
        .evaluate("2026", "2026", one_row(&[("c", "true")]))
        .unwrap();
    assert_eq!(response["r"].needed().paths(), ["rows.1.b"]);
}

#[test]
fn a_member_read_of_a_request_row_misses_the_same() {
    let engine = load(&format!(
        "{ROW}spec main\nuses row\ndata rows: row list\nrule r: (rows -> first).q\n"
    ));
    let response = engine
        .evaluate("2026", "2026", one_row(&[("c", "true")]))
        .unwrap();
    assert_eq!(response["r"].needed().paths(), ["rows.1.b"]);
}

#[test]
fn a_spec_written_row_misses_the_same() {
    assert_missing(
        &format!("{ROW}spec main\nuses row\ndata n: number\ndata open: boolean\ndata rows: row list\n  -> with x: n, b: open, c: true\nrule r: rows -> sum rows.q\n"),
        &[],
        &["open"],
    );
}

/// A rule that makes rows reads every field it writes: it vetoes when one misses data.
#[test]
fn rows_a_rule_makes_miss_every_field_it_writes() {
    let code = format!("{ROW}spec main\nuses row\ndata n: number\ndata open: boolean\nrule rows: row list\n  -> with x: n, b: open, c: true\nrule r: rows -> sum q\n");
    assert_missing(&code, &[], &["n", "open"]);
    assert_missing(&code, &[("open", "true")], &["n"]);
    assert_missing(&code, &[("n", "1")], &["open"]);
}

// =============================================================================
// Conditions on one value
// =============================================================================

/// `y is 1 and c` is false when `c` is, whatever `y` is.
const KEYED: &str = "rule r: x\n  unless y is 1 and c then 5\n  unless y is 2 and c then 6";

#[test]
fn a_false_operand_decides_conditions_on_one_value() {
    assert_result(&main_spec(KEYED), &[("c", "false"), ("x", "1")], "1");
}

#[test]
fn a_false_operand_decides_conditions_on_one_value_in_either_order() {
    assert_result(
        &main_spec("rule r: x\n  unless c and y is 1 then 5\n  unless c and y is 2 then 6"),
        &[("c", "false"), ("x", "1")],
        "1",
    );
}

#[test]
fn a_false_operand_decides_conditions_on_one_vetoed_value() {
    assert_result(
        &main_spec("rule r: x\n  unless stop is 1 and c then 5\n  unless stop is 2 and c then 6"),
        &[("c", "false"), ("x", "1")],
        "1",
    );
}

#[test]
fn different_false_operands_decide_conditions_on_one_value() {
    assert_result(
        &main_spec("rule r: x\n  unless y is 1 and c then 5\n  unless y is 2 and b then 6"),
        &[("c", "false"), ("b", "false"), ("x", "1")],
        "1",
    );
}

#[test]
fn decided_conditions_on_one_value_miss_only_the_default() {
    assert_missing(&main_spec(KEYED), &[("c", "false")], &["x"]);
}

#[test]
fn a_decided_branch_on_one_value_rules_out_its_data() {
    assert_missing(
        &main_spec("rule r: x\n  unless y is 1 and c then z\n  unless y is 2 and b then 6"),
        &[("c", "false"), ("x", "1"), ("b", "true")],
        &["y"],
    );
}

#[test]
fn a_decided_condition_under_conditions_on_one_value_rules_out_the_default() {
    assert_missing(
        &main_spec("rule r: x\n  unless c then 5\n  unless y is 1 and b then 6\n  unless y is 2 and b then 7"),
        &[("c", "true"), ("b", "true")],
        &["y"],
    );
}

// =============================================================================
// Every subset of the data, against evaluation itself
// =============================================================================

const DOMAINS: &[(&str, &[&str])] = &[
    ("x", &["3"]),
    ("y", &["0", "2"]),
    ("z", &["4"]),
    ("a", &["true", "false"]),
    ("b", &["true", "false"]),
    ("c", &["true", "false"]),
];

/// Every choice of one value per domain.
fn choices<'a>(domains: &[(&'a str, &'a [&'a str])]) -> Vec<Vec<(&'a str, &'a str)>> {
    domains
        .iter()
        .fold(vec![Vec::new()], |chosen, (name, values)| {
            chosen
                .iter()
                .flat_map(|prefix| {
                    values.iter().map(move |value| {
                        let mut next = prefix.clone();
                        next.push((*name, *value));
                        next
                    })
                })
                .collect()
        })
}

/// For every subset of the data of `rules` and every value of it: a rule that misses data
/// misses exactly the keys `k` that some values of the other missing data leave it
/// missing. Each input is in one condition only, so conditions do not exclude each other.
fn assert_exact(rules: &str) {
    let engine = load(&main_spec(rules));
    let used: Vec<(&str, &[&str])> = DOMAINS
        .iter()
        .copied()
        .filter(|(name, _)| {
            rules
                .split(|c: char| !c.is_alphanumeric() && c != '_')
                .any(|word| word == *name)
        })
        .collect();
    let mut wrong = Vec::new();
    for subset in 0..(1usize << used.len()) {
        let given: Vec<_> = used
            .iter()
            .copied()
            .enumerate()
            .filter(|(index, _)| subset & (1 << index) != 0)
            .map(|(_, domain)| domain)
            .collect();
        let open: Vec<_> = used
            .iter()
            .copied()
            .filter(|(name, _)| !given.iter().any(|(other, _)| other == name))
            .collect();
        for inputs in choices(&given) {
            let response = engine.evaluate("2026", "2026", data(&inputs)).unwrap();
            let mut needed: IndexMap<String, BTreeSet<String>> = IndexMap::new();
            for (key, _) in &open {
                let others: Vec<_> = open.iter().copied().filter(|(o, _)| o != key).collect();
                for rest in choices(&others) {
                    let all: Vec<_> = inputs.iter().chain(&rest).copied().collect();
                    let completed = engine.evaluate("2026", "2026", data(&all)).unwrap();
                    for (name, result) in completed.iter().filter(|(name, _)| {
                        engine
                            .show("2026")
                            .unwrap()
                            .declaration
                            .rules
                            .iter()
                            .any(|r| r.name == *name)
                    }) {
                        if !result.needed().paths().is_empty() {
                            needed
                                .entry(name.to_owned())
                                .or_default()
                                .insert(key.to_string());
                        }
                    }
                }
            }
            for (name, result) in response.iter().filter(|(name, _)| {
                engine
                    .show("2026")
                    .unwrap()
                    .declaration
                    .rules
                    .iter()
                    .any(|r| r.name == *name)
            }) {
                if result.needed().paths().is_empty() {
                    continue;
                }
                let listed: BTreeSet<String> = result.needed().paths().into_iter().collect();
                let needed = needed.get(name).cloned().unwrap_or_default();
                if listed != needed {
                    wrong.push(format!(
                        "{name} given {inputs:?}: lists {listed:?}, needs {needed:?}"
                    ));
                }
            }
        }
    }
    assert!(
        wrong.is_empty(),
        "{} of the requests are wrong, the first: {}",
        wrong.len(),
        wrong[0]
    );
}

#[test]
fn exact_for_one_unless() {
    assert_exact("rule r: x\n  unless b then z");
}

#[test]
fn exact_for_two_unless() {
    assert_exact("rule r: x\n  unless c then z\n  unless b then 7");
}

#[test]
fn exact_for_four_unless() {
    assert_exact(
        "rule r: x\n  unless y > 1 then 1\n  unless a then z\n  unless c then 3\n  unless b then x",
    );
}

#[test]
fn exact_for_nested_rules() {
    assert_exact(
        "rule q: x\n  unless c then z\nrule r: q\n  unless b then 7\nrule s: z\n  unless a then r",
    );
}

#[test]
fn exact_for_vetoes_in_branches() {
    assert_exact("rule r: x\n  unless c then veto \"closed\"\n  unless b then z\n  unless a then veto \"full\"");
}

#[test]
fn exact_for_connectives() {
    assert_exact("rule r: x\n  unless a and c then z\n  unless b then 7");
}

#[test]
fn exact_for_a_disjunction() {
    assert_exact("rule r: x\n  unless a or y > 1 then 5\n  unless b or c then z");
}

#[test]
fn exact_for_arithmetic_on_branches() {
    assert_exact("rule q: x\n  unless c then 5\n  unless b then z\nrule r: q + x");
}

#[test]
fn the_same_guard_cannot_select_opposite_arms_across_a_reference() {
    let code = main_spec("rule inner: x unless b then 0\nrule r: 0 unless b then inner");
    assert_missing(&code, &[], &["b"]);
    assert_result(&code, &[("b", "true")], "0");
    assert_result(&code, &[("b", "false")], "0");
    let plan = migration::saved_plan(&code, "main");
    assert!(migration::pending(
        &plan,
        "r",
        "b",
        &["x", "y", "z", "a", "c"]
    ));
}
