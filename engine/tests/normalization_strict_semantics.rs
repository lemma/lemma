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
                    result.needed().contains(key),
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
                    result.needed().contains(name),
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
            match (form, expected) {
                // The unfolded piecewise keeps lower-priority arms live while an
                // undecided arm is unknown, so its missing list may add data.
                ("unfolded", Outcome::Missing(names)) => {
                    assert!(
                        result.value().is_none(),
                        "{context}: expected missing data, got {result:?}"
                    );
                    for name in names {
                        assert!(
                            result.needed().contains(name),
                            "{context}: missing list {:?} does not include {name}",
                            result.violations()
                        );
                    }
                }
                _ => assert_outcome(
                    result,
                    expected,
                    &["model", "amount", "extra", "flag_c"],
                    &context,
                ),
            }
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
