#![cfg(feature = "compiler")]

//! End-to-end tests for strict veto semantics under normalization.
//!
//! Normalization may only delete a subexpression whose removal cannot change the
//! result: a total operand, a literal `false` operand of `and`, or a literal `true`
//! operand of `or`. Those absorbing literals decide the connective whatever the
//! other operands are. These tests pin the contract that the folded and unfolded
//! forms of the same expression produce identical evaluation results for all of:
//! value present, value missing, and operand vetoes.

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{data, Data, Requirement, Value};

#[test]
fn multiply_by_zero_with_missing_data_vetoes() {
    let engine = document::load_ok(
        r#"
spec strict_multiply
data x: number
rule r: x * 0
"#,
    );

    let missing = engine
        .evaluate("strict_multiply", "2026", "2026", data! {})
        .unwrap();
    let result = &missing["r"];
    assert!(
        result.value().is_none(),
        "x is missing: the multiply must veto, not fold to 0"
    );

    let supplied = engine
        .evaluate("strict_multiply", "2026", "2026", data! {"x": 7})
        .unwrap();
    let result = &supplied["r"];
    assert!(result.violations().is_empty());
    assert_eq!(*result, 0);
}

/// A zero amount keeps its measure: the exact magnitude is zero in `eur`.
fn assert_zero_eur(outcome: &lemma_engine::Outcome) {
    assert!(outcome.violations().is_empty());
    assert!(matches!(outcome.value(), Some(Value::Amount(..))));
    let (unit, magnitude) = outcome.amount().expect("amount");
    assert_eq!(unit, "eur");
    assert!(Value::Number(magnitude) == rust_decimal::Decimal::ZERO);
}

#[test]
fn multiply_measure_data_by_zero_keeps_unit() {
    let code = r#"
spec strict_measure_multiply
data money: measure -> unit eur: 1
data price: money
rule r: price * 0
"#;
    let a = document::load_ok(code)
        .evaluate(
            "strict_measure_multiply",
            "2026",
            "2026",
            lemma_engine::data! {"price":lemma_engine::InputValue::Amount(5.into(),"eur".into())},
        )
        .unwrap();
    assert_eq!(a["r"].format(), Some("0 eur"));
    assert_zero_eur(&a["r"]);
    let missing = document::evaluate(code, "strict_measure_multiply");
    assert_eq!(document::present_paths(&missing, "r"), ["price"]);
}

#[test]
fn multiply_measure_literal_by_zero_folds_to_typed_zero() {
    let a = document::load_ok(
        r#"
spec folded_measure_multiply
data money: measure -> unit eur: 1
data rate: 5 eur
rule r: rate * 0
"#,
    )
    .evaluate(
        "folded_measure_multiply",
        "2026",
        "2026",
        lemma_engine::data! {},
    )
    .unwrap();
    assert_eq!(a["r"].format(), Some("0 eur"));
    assert_zero_eur(&a["r"]);
}

#[test]
fn multiply_vetoing_rule_by_zero_propagates_the_veto() {
    let engine = document::load_ok(
        r#"
spec strict_veto_multiply
rule blocked: veto "credit check failed"
rule r: blocked * 0
"#,
    );

    let response = engine
        .evaluate("strict_veto_multiply", "2026", "2026", data! {})
        .unwrap();
    let result = &response["r"];
    assert!(
        result.value().is_none(),
        "the inlined veto must propagate through the multiply"
    );
    assert_eq!(
        result.violations()[0].message.as_deref(),
        Some("credit check failed")
    );
}

#[test]
fn and_with_literal_false_is_false_without_missing_data() {
    let engine = document::load_ok(
        r#"
spec strict_and
data flag: boolean
rule r: flag and (1 > 2)
"#,
    );

    // `1 > 2` constant-folds to `false`, which decides the conjunction whatever
    // `flag` is, so a missing `flag` does not veto.
    let missing = engine
        .evaluate("strict_and", "2026", "2026", data! {})
        .unwrap();
    let result = &missing["r"];
    assert!(
        result.violations().is_empty(),
        "flag is not needed: false decides the and"
    );
    assert!(matches!(result.value(), Some(Value::Boolean(false))));

    let supplied = engine
        .evaluate("strict_and", "2026", "2026", data! {"flag": true})
        .unwrap();
    let result = &supplied["r"];
    assert!(result.violations().is_empty());
    assert!(matches!(result.value(), Some(Value::Boolean(false))));
}

#[test]
fn exp_of_log_keeps_domain_veto() {
    let engine = document::load_ok(
        r#"
spec strict_exp_log
data offset: number
rule r: exp (log offset)
"#,
    );

    let negative = engine
        .evaluate("strict_exp_log", "2026", "2026", data! {"offset": -5})
        .unwrap();
    let result = &negative["r"];
    assert!(
        result.value().is_none(),
        "log of a negative operand must veto; the exp/log collapse would erase it"
    );
    let causes = result.violations();
    assert_eq!(causes.len(), 1);
    assert_eq!(causes[0].requirement, Requirement::InsideDomain);
    assert_eq!(causes[0].path, "r");

    let positive = engine
        .evaluate("strict_exp_log", "2026", "2026", data! {"offset": 5})
        .unwrap();
    let result = &positive["r"];
    assert!(result.violations().is_empty());
}

#[test]
fn power_zero_with_missing_data_vetoes() {
    let engine = document::load_ok(
        r#"
spec strict_power_zero
data x: number
rule r: x ^ 0
"#,
    );

    let missing = engine
        .evaluate("strict_power_zero", "2026", "2026", data! {})
        .unwrap();
    let result = &missing["r"];
    assert!(
        result.value().is_none(),
        "x is missing: the power must veto, not fold to 1"
    );

    let supplied = engine
        .evaluate("strict_power_zero", "2026", "2026", data! {"x": 9})
        .unwrap();
    let result = &supplied["r"];
    assert!(result.violations().is_empty());
    assert_eq!(*result, 1);
}

#[test]
fn self_doubling_rule_chain_shares_graph_cells() {
    // Each rule references its predecessor twice. Shared NormalForm graph
    // growth is linear in chain length — not Expression tree blowup.
    // Cell-count band is asserted in transitive_normalization_plan_shape::
    // doubling_chain_graph_stays_linear (crate-private normal_forms table).
    let n = 40;
    let mut code = String::from("\nspec doubling\ndata input: number\nrule r0: input > 0\n");
    for index in 1..=n {
        code.push_str(&format!(
            "rule r{index}: r{previous} and not r{previous}\n",
            previous = index - 1
        ));
    }

    let started = std::time::Instant::now();
    let engine = document::load_ok(code);
    let response = engine
        .evaluate("doubling", "2026", "2026", data! {"input":1})
        .unwrap();
    let result = response.get(&format!("r{n}")).unwrap();
    assert!(result.violations().is_empty());
    assert!(matches!(result.value(), Some(Value::Boolean(false))));
    assert!(
        started.elapsed().as_secs_f64() < 2.0,
        "doubling n={n} load+run took {:?}; expected shared-graph path",
        started.elapsed()
    );
}
#[derive(Debug)]
enum Outcome {
    Result(&'static str),
    Missing(Vec<&'static str>),
    Sources(Vec<&'static str>),
}

fn assert_outcome(
    result: &lemma_engine::Outcome,
    expected: &Outcome,
    inputs: &[&str],
    context: &str,
) {
    match expected {
        Outcome::Result(value) => {
            assert!(result.violations().is_empty(), "{context}: {result:?}");
            match *value {
                "true" => assert!(
                    matches!(result.value(), Some(Value::Boolean(true))),
                    "{context}"
                ),
                "false" => assert!(
                    matches!(result.value(), Some(Value::Boolean(false))),
                    "{context}"
                ),
                number => assert_eq!(*result, number.parse::<i64>().unwrap(), "{context}"),
            }
        }
        Outcome::Missing(names) => {
            assert!(
                result.value().is_none(),
                "{context}: expected missing data, got {result:?}"
            );
            assert!(
                result
                    .violations()
                    .iter()
                    .any(|v| v.requirement == Requirement::Present),
                "{context}"
            );
            // These flat fixtures declare a finite set of scalar inputs. Check every one.
            for key in inputs {
                assert_eq!(
                    result.open().contains(key),
                    names.contains(key),
                    "{context}: {key}"
                );
            }
        }
        Outcome::Sources(names) => {
            assert!(result.value().is_none(), "{context}: expected a violation");
            let sources = result.violations();
            assert_eq!(
                sources.iter().map(|v| v.path.as_str()).collect::<Vec<_>>(),
                *names,
                "{context}"
            );
            for source in sources {
                if source.path == "blocked" {
                    assert_eq!(source.requirement, Requirement::Stated, "{context}");
                    assert_eq!(source.message.as_deref(), Some("blocked"), "{context}");
                } else {
                    assert_eq!(source.requirement, Requirement::Present, "{context}");
                }
            }
            for name in inputs {
                assert_eq!(
                    result.open().contains(name),
                    names.contains(name),
                    "{context}: {name}"
                );
            }
        }
    }
}

const RESIDUAL_FIRST_FOLDED: &str = r#"
spec order
data model: text
data extra: boolean
data flag_c: boolean
data amount: number
rule r: 0
  unless model is "b" and extra then amount
  unless flag_c and model is "c" then 3
"#;

const RESIDUAL_FIRST_UNFOLDED: &str = r#"
spec order
data model: text
data extra: boolean
data flag_c: boolean
data amount: number
rule r: 0
  unless model is "b" and extra then amount
  unless flag_c and model is "c" then 3
  unless model is "z" then 9
"#;
#[test]
fn residual_first_conjunction_folded_and_unfolded_agree() {
    let cases: [(&[(&str, &str)], Outcome); 6] = [
        (
            &[("model", "b"), ("extra", "true"), ("amount", "5")],
            Outcome::Result("5"),
        ),
        (
            &[("model", "b"), ("extra", "true")],
            Outcome::Missing(vec!["amount"]),
        ),
        (&[("model", "b"), ("extra", "false")], Outcome::Result("0")),
        (&[("model", "c")], Outcome::Missing(vec!["flag_c"])),
        (&[("model", "c"), ("flag_c", "false")], Outcome::Result("0")),
        (&[("model", "c"), ("flag_c", "true")], Outcome::Result("3")),
    ];
    for (form, source) in [
        ("folded", RESIDUAL_FIRST_FOLDED),
        ("unfolded", RESIDUAL_FIRST_UNFOLDED),
    ] {
        let engine = document::load_ok(source);
        for (inputs, expected) in &cases {
            let mut data = Data::new();
            for &(key, value) in *inputs {
                match key {
                    "model" => data.insert(key, value),
                    "amount" => data.insert(key, value.parse::<i64>().unwrap()),
                    "extra" | "flag_c" => data.insert(key, value.parse::<bool>().unwrap()),
                    _ => unreachable!("BUG: unknown fixture input"),
                }
            }
            let response = engine.evaluate("order", "2026", "2026", data).unwrap();
            let result = &response["r"];
            let context = format!("{form} {inputs:?}");
            assert_outcome(
                result,
                expected,
                &["model", "amount", "extra", "flag_c"],
                &context,
            );
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq)]
enum OperandKind {
    True,
    False,
    Missing,
    Veto,
}

/// Operand text for the matrix spec. `Veto` operands are the rule `blocked`.
fn operand_expression(kind: OperandKind, name: &'static str) -> &'static str {
    match kind {
        OperandKind::Veto => "blocked",
        OperandKind::True | OperandKind::False | OperandKind::Missing => name,
    }
}

// A deciding operand discards the other sources. Otherwise all distinct
// sources survive in operand order, including missing inputs alongside vetoes.
fn expected_junction(
    first: (OperandKind, &'static str),
    second: (OperandKind, &'static str),
    deciding: OperandKind,
) -> Outcome {
    let and = deciding == OperandKind::False;
    let mut names = Vec::new();
    for (kind, name) in [first, second] {
        if kind == deciding {
            return Outcome::Result(if and { "false" } else { "true" });
        }
        match kind {
            OperandKind::Missing => names.push(name),
            OperandKind::Veto => names.push("blocked"),
            OperandKind::True | OperandKind::False => {}
        }
    }
    names.dedup();
    if names.is_empty() {
        Outcome::Result(if and { "true" } else { "false" })
    } else {
        Outcome::Sources(names)
    }
}
#[test]
fn and_is_order_independent_for_every_operand_kind_pair() {
    let kinds = [
        OperandKind::True,
        OperandKind::False,
        OperandKind::Missing,
        OperandKind::Veto,
    ];
    for first_kind in kinds {
        for second_kind in kinds {
            let first = (first_kind, "a");
            let second = (second_kind, "b");
            let engine = document::load_ok(format!(
                r#"
spec matrix
data a: boolean
data b: boolean
rule blocked: veto "blocked"
rule forward: {} and {}
rule backward: {} and {}
"#,
                operand_expression(first_kind, "a"),
                operand_expression(second_kind, "b"),
                operand_expression(second_kind, "b"),
                operand_expression(first_kind, "a"),
            ));
            let mut inputs = Data::new();
            match first_kind {
                OperandKind::True => inputs.insert("a", true),
                OperandKind::False => inputs.insert("a", false),
                OperandKind::Missing | OperandKind::Veto => {}
            }
            match second_kind {
                OperandKind::True => inputs.insert("b", true),
                OperandKind::False => inputs.insert("b", false),
                OperandKind::Missing | OperandKind::Veto => {}
            }
            let response = engine.evaluate("matrix", "2026", "2026", inputs).unwrap();
            assert_outcome(
                &response["forward"],
                &expected_junction(first, second, OperandKind::False),
                &["a", "b"],
                &format!("forward {first_kind:?} and {second_kind:?}"),
            );
            assert_outcome(
                &response["backward"],
                &expected_junction(second, first, OperandKind::False),
                &["a", "b"],
                &format!("backward {second_kind:?} and {first_kind:?}"),
            );
        }
    }
}
#[test]
fn or_is_order_independent_for_every_operand_kind_pair() {
    let kinds = [
        OperandKind::True,
        OperandKind::False,
        OperandKind::Missing,
        OperandKind::Veto,
    ];
    for first_kind in kinds {
        for second_kind in kinds {
            let first = (first_kind, "a");
            let second = (second_kind, "b");
            let engine = document::load_ok(format!(
                r#"
spec matrix
data a: boolean
data b: boolean
rule blocked: veto "blocked"
rule forward: {} or {}
rule backward: {} or {}
"#,
                operand_expression(first_kind, "a"),
                operand_expression(second_kind, "b"),
                operand_expression(second_kind, "b"),
                operand_expression(first_kind, "a"),
            ));
            let mut inputs = Data::new();
            match first_kind {
                OperandKind::True => inputs.insert("a", true),
                OperandKind::False => inputs.insert("a", false),
                OperandKind::Missing | OperandKind::Veto => {}
            }
            match second_kind {
                OperandKind::True => inputs.insert("b", true),
                OperandKind::False => inputs.insert("b", false),
                OperandKind::Missing | OperandKind::Veto => {}
            }
            let response = engine.evaluate("matrix", "2026", "2026", inputs).unwrap();
            assert_outcome(
                &response["forward"],
                &expected_junction(first, second, OperandKind::True),
                &["a", "b"],
                &format!("forward {first_kind:?} or {second_kind:?}"),
            );
            assert_outcome(
                &response["backward"],
                &expected_junction(second, first, OperandKind::True),
                &["a", "b"],
                &format!("backward {second_kind:?} or {first_kind:?}"),
            );
        }
    }
}

#[test]
fn standalone_violation_has_no_declared_primitive() {
    let engine =
        document::load_ok("spec underwriting\nrule blocked: veto \"credit check failed\"\n");
    let plan = engine.plan("underwriting").unwrap();
    assert_eq!(plan.primitive("2026", "blocked"), None);
    let response = plan.evaluate("2026", "2026", data! {}).unwrap();
    let result = &response["blocked"];
    assert!(result.value().is_none());
    assert_eq!(result.violations().len(), 1);
    assert_eq!(
        result.violations()[0].message.as_deref(),
        Some("credit check failed")
    );
}

// =============================================================================
// An `unless` decided in planning that leaves only a veto
// =============================================================================

/// `r` of spec `decided` with declarations `body` is the veto `closed` for `inputs`, and
/// needs no data.
fn assert_always_closed(body: &str, inputs: Data) {
    let engine = document::load_ok(format!("spec decided\n{body}\n"));
    for given in [inputs, data! {}] {
        let context = format!("{body}\ngiven {given:?}");
        let answer = engine.evaluate("decided", "2026", "2026", given).unwrap();
        let result = &answer["r"];
        assert_vetoed(result, "closed", &context);
        assert_eq!(result.open().paths(), [""; 0], "{context}");
    }
}

/// `result` has no value, and its one source is a veto that states `reason`.
fn assert_vetoed(result: &lemma_engine::Outcome, reason: &str, context: &str) {
    assert!(result.value().is_none(), "{context}: {result:?}");
    let sources = result.violations();
    assert_eq!(sources.len(), 1, "{context}: {sources:?}");
    assert_eq!(sources[0].requirement, Requirement::Stated, "{context}");
    assert_eq!(sources[0].message.as_deref(), Some(reason), "{context}");
}

#[test]
fn always_true_unless_with_a_veto_over_data_is_the_veto() {
    assert_always_closed(
        "data x: number\nrule r: x\n  unless 2 > 1 then veto \"closed\"",
        data! {"x": 3},
    );
}

#[test]
fn literal_true_unless_with_a_veto_is_the_veto() {
    assert_always_closed(
        "data x: number\nrule r: x\n  unless true then veto \"closed\"",
        data! {"x": 3},
    );
}

#[test]
fn always_true_unless_with_a_veto_over_a_literal_is_the_veto() {
    assert_always_closed("rule r: 5\n  unless 2 > 1 then veto \"closed\"", data! {});
}

#[test]
fn always_true_unless_with_a_veto_over_text_is_the_veto() {
    assert_always_closed(
        "data name: text\nrule r: name\n  unless 2 > 1 then veto \"closed\"",
        data! {"name": "Ada"},
    );
}

#[test]
fn always_true_unless_with_a_veto_after_a_live_unless_is_the_veto() {
    assert_always_closed(
        "data x: number\ndata y: number\nrule r: x\n  unless y > 1 then 4\n  unless 2 > 1 then veto \"closed\"",
        data! {"x": 3, "y": 2},
    );
}

#[test]
fn default_veto_under_an_always_false_unless_is_the_veto() {
    assert_always_closed(
        "data x: number\nrule r: veto \"closed\"\n  unless 1 > 2 then x",
        data! {"x": 3},
    );
}

#[test]
fn always_true_veto_before_a_live_veto_is_a_veto() {
    let engine = document::load_ok(
        r#"
spec decided
data x: number
data y: number
rule r: x
  unless 2 > 1 then veto "closed"
  unless y > 1 then veto "full"
"#,
    );
    for (y, reason) in [(0, "closed"), (2, "full")] {
        let answer = engine
            .evaluate("decided", "2026", "2026", data! {"x": 3, "y": y})
            .unwrap();
        assert_vetoed(&answer["r"], reason, &format!("y = {y}"));
    }
    let missing = engine
        .evaluate("decided", "2026", "2026", data! {"x": 3})
        .unwrap();
    assert_eq!(missing["r"].open().paths(), ["y"]);
    assert_eq!(document::present_paths(&missing, "r"), ["y"]);
}

#[test]
fn default_veto_before_a_live_veto_is_a_veto() {
    let engine = document::load_ok(
        r#"
spec decided
data x: number
data y: number
rule r: veto "closed"
  unless 1 > 2 then x
  unless y > 1 then veto "full"
"#,
    );
    for (y, reason) in [(0, "closed"), (2, "full")] {
        let answer = engine
            .evaluate("decided", "2026", "2026", data! {"y": y})
            .unwrap();
        assert_vetoed(&answer["r"], reason, &format!("y = {y}"));
    }
}

#[test]
fn the_last_of_two_always_true_vetoes_is_the_veto() {
    assert_always_closed(
        "data x: number\nrule r: x\n  unless 2 > 1 then veto \"full\"\n  unless 3 > 2 then veto \"closed\"",
        data! {"x": 3},
    );
}

#[test]
fn always_true_unless_with_a_vetoing_rule_is_the_veto() {
    assert_always_closed(
        "data x: number\nrule blocked: veto \"closed\"\nrule r: x\n  unless 2 > 1 then blocked",
        data! {"x": 3},
    );
}

#[test]
fn default_vetoing_rule_under_an_always_false_unless_is_the_veto() {
    assert_always_closed(
        "data x: number\nrule blocked: veto \"closed\"\nrule r: blocked\n  unless 1 > 2 then x",
        data! {"x": 3},
    );
}

#[test]
fn always_true_unless_with_a_veto_over_a_measure_is_the_veto() {
    assert_always_closed(
        "data distance: measure\n  -> unit meter: 1\ndata x: distance\nrule r: x\n  unless 2 > 1 then veto \"closed\"",
        data! {"x": lemma_engine::InputValue::Amount(3.into(), "meter".into())},
    );
}

#[test]
fn always_true_unless_with_a_veto_over_a_list_is_the_veto() {
    assert_always_closed(
        "data xs: number list\nrule r: xs\n  unless 2 > 1 then veto \"closed\"",
        data! {},
    );
}

#[test]
fn arithmetic_on_a_rule_decided_to_a_veto_is_the_veto() {
    assert_always_closed(
        "data x: number\nrule decided_veto: x\n  unless 2 > 1 then veto \"closed\"\nrule r: decided_veto + 1",
        data! {"x": 3},
    );
}

#[test]
fn comparing_a_rule_decided_to_a_veto_is_the_veto() {
    assert_always_closed(
        "data x: number\nrule decided_veto: x\n  unless 2 > 1 then veto \"closed\"\nrule r: decided_veto > 1",
        data! {"x": 3},
    );
}

#[test]
fn explaining_a_rule_decided_to_a_veto_gives_the_veto() {
    let engine = document::load_ok(
        r#"
spec decided
data x: number
data y: number
rule r: x
  unless 2 > 1 then veto "closed"
rule s: r + 1
rule t: x
  unless 2 > 1 then veto "closed"
  unless y > 1 then veto "full"
"#,
    );
    for inputs in [data! {"x": 3, "y": 0}, data! {"y": 2}, data! {}] {
        let answer = engine.evaluate("decided", "2026", "2026", inputs).unwrap();
        for name in ["r", "s", "t"] {
            assert!(answer[name].explain().root().is_some(), "{name}");
        }
        for name in ["r", "s"] {
            assert_vetoed(&answer[name], "closed", name);
        }
    }
}

/// The same decision through a rule: the outcome the folded forms must have.
#[test]
fn always_true_unless_with_a_veto_through_a_rule_is_the_veto() {
    assert_always_closed(
        "data x: number\nrule always: 2 > 1\nrule r: x\n  unless always then veto \"closed\"",
        data! {"x": 3},
    );
}

/// A live `unless` after the decided veto still wins when it matches.
#[test]
fn live_unless_after_an_always_true_veto_still_decides() {
    let engine = document::load_ok(
        r#"
spec decided
data x: number
data y: number
rule r: x
  unless 2 > 1 then veto "closed"
  unless y > 1 then 4
"#,
    );
    let matched = engine
        .evaluate("decided", "2026", "2026", data! {"x": 3, "y": 2})
        .unwrap();
    assert_eq!(matched["r"].format(), Some("4"));
    let unmatched = engine
        .evaluate("decided", "2026", "2026", data! {"x": 3, "y": 0})
        .unwrap();
    assert_vetoed(&unmatched["r"], "closed", "y = 0");
}

// =============================================================================
// Arithmetic that folds away over an `unless`
// =============================================================================

/// `r`, declared as `folded` over `base`, has the outcome of `base` whatever part of
/// `inputs` is given: the same value, or the same missing data.
fn assert_reads_as_base(base: &str, folded: &str, inputs: &Data) {
    let engine = document::load_ok(format!(
        "spec folding\ndata x: number\ndata y: number\ndata name: text\nrule base: x\n{base}\n{folded}\n"
    ));
    let inputs = inputs.iter().collect::<Vec<_>>();
    for subset in 0..(1usize << inputs.len()) {
        let mut given = Data::new();
        for (index, (key, value)) in inputs.iter().enumerate() {
            if subset & (1 << index) != 0 {
                given.insert(*key, (*value).clone());
            }
        }
        let context = format!("{folded}, given {given:?}");
        let answer = engine.evaluate("folding", "2026", "2026", given).unwrap();
        let plain = &answer["base"];
        let result = &answer["r"];
        assert_eq!(result.format(), plain.format(), "{context}");
        assert_eq!(result.open().paths(), plain.open().paths(), "{context}");
        assert_eq!(result.violations(), plain.violations(), "{context}");
        assert_eq!(
            result.open().is_empty(),
            result.value().is_some(),
            "{context}"
        );
    }
}

const THRESHOLD: &str = "  unless y > 1 then 1";
/// `y` picks the default, so `x` is needed.
fn below() -> Data {
    data! {"x": 5, "y": 0}
}

#[test]
fn adding_zero_to_an_unless_misses_the_same_data() {
    assert_reads_as_base(THRESHOLD, "rule r: base + 0", &below());
}

#[test]
fn subtracting_zero_from_an_unless_misses_the_same_data() {
    assert_reads_as_base(THRESHOLD, "rule r: base - 0", &below());
}

#[test]
fn multiplying_an_unless_by_one_misses_the_same_data() {
    assert_reads_as_base(THRESHOLD, "rule r: base * 1", &below());
}

#[test]
fn adding_zero_twice_to_an_unless_misses_the_same_data() {
    assert_reads_as_base(THRESHOLD, "rule once: base + 0\nrule r: once + 0", &below());
}

#[test]
fn adding_zero_to_a_three_way_unless_misses_the_same_data() {
    assert_reads_as_base(
        "  unless y > 1 then 1\n  unless y > 5 then 2",
        "rule r: base + 0",
        &below(),
    );
}

#[test]
fn adding_zero_to_an_unless_on_text_misses_the_same_data() {
    assert_reads_as_base(
        "  unless name is \"Ada\" then 1",
        "rule r: base + 0",
        &data! {"x": 5, "name": "Grace"},
    );
}

#[test]
fn negating_an_unless_twice_misses_the_same_data() {
    assert_reads_as_base(THRESHOLD, "rule r: -(-base)", &below());
}

#[test]
fn raising_an_unless_to_the_first_power_misses_the_same_data() {
    assert_reads_as_base(THRESHOLD, "rule r: base ^ 1", &below());
}

#[test]
fn dividing_an_unless_by_one_misses_the_same_data() {
    assert_reads_as_base(THRESHOLD, "rule r: base / 1", &below());
}

#[test]
fn adding_zero_to_an_alias_of_an_unless_misses_the_same_data() {
    assert_reads_as_base(THRESHOLD, "rule alias: base\nrule r: alias + 0", &below());
}

#[test]
fn a_larger_sum_over_a_folded_unless_names_what_both_miss() {
    let engine = document::load_ok(
        r#"
spec folding
data x: number
data y: number
data z: number
rule base: x
  unless y > 1 then 1
rule r: (base + 0) + z
"#,
    );
    let answer = engine
        .evaluate("folding", "2026", "2026", data! {"y": 0})
        .unwrap();
    assert_eq!(answer["r"].open().paths(), ["x", "z"]);
    assert_eq!(document::present_paths(&answer, "r"), ["x", "z"]);
}

/// `z` sits in a branch planning drops: it is never read, so never missing.
#[test]
fn an_always_false_unless_over_an_unless_misses_the_same_data() {
    assert_reads_as_base(
        THRESHOLD,
        "data z: number\nrule r: base\n  unless 1 > 2 then z",
        &below(),
    );
}

#[test]
fn an_always_true_unless_to_an_unless_misses_the_same_data() {
    assert_reads_as_base(
        THRESHOLD,
        "data z: number\nrule r: z\n  unless 2 > 1 then base",
        &below(),
    );
}

#[test]
fn an_always_false_unless_over_a_folded_unless_misses_the_same_data() {
    assert_reads_as_base(
        THRESHOLD,
        "data z: number\nrule r: (base + 0)\n  unless 1 > 2 then z",
        &below(),
    );
}

/// A matching `unless` needs no default: `x` is not missing.
#[test]
fn adding_zero_to_a_matching_unless_needs_no_default() {
    let engine = document::load_ok(
        r#"
spec folding
data x: number
data y: number
rule base: x
  unless y > 1 then 1
rule r: base + 0
"#,
    );
    let answer = engine
        .evaluate("folding", "2026", "2026", data! {"y": 2})
        .unwrap();
    assert_eq!(answer["r"].format(), Some("1"));
}

/// A reference folds nothing: the outcome the folded forms must have.
#[test]
fn a_reference_to_an_unless_misses_the_same_data() {
    assert_reads_as_base(THRESHOLD, "rule r: base", &below());
}
