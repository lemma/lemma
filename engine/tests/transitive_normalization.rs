#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn cross_rule_sqrt_product_is_exact_two() {
    let a = document::load_ok(
        r#"
spec test
rule sqrt_two: sqrt 2
rule sqrt_product: sqrt_two * sqrt_two
"#,
    )
    .evaluate("test", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(a["sqrt_product"], 2);
}

#[test]
fn cross_rule_log_exp_is_exact_one() {
    let a = document::load_ok(
        r#"
spec t
rule a: exp 1
rule b: log a
"#,
    )
    .evaluate("t", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(a["b"], 1);
}

#[test]
fn logarithm_inversion_keeps_missing_and_domain_requirements_across_rules() {
    use lemma_engine::{data, Requirement};
    let engine = document::load_ok(
        r#"
spec growth
data factor: number
rule rate: log factor
rule recovered: exp rate
"#,
    );
    for (input, requirement) in [
        (data! {}, Requirement::Present),
        (data! {"factor": 0}, Requirement::InsideDomain),
        (data! {"factor": -5}, Requirement::InsideDomain),
    ] {
        let answer = engine.evaluate("growth", "2026", input).unwrap();
        for name in ["rate", "recovered"] {
            assert!(answer[name].value().is_none());
            let causes = answer[name].violations();
            assert_eq!(causes.len(), 1);
            assert_eq!(causes[0].requirement, requirement);
            // A missing argument names the input. A domain failure names the
            // rule that applies the logarithm, also when another rule reads it.
            let subject = if requirement == Requirement::Present {
                "factor"
            } else {
                "rate"
            };
            assert_eq!(causes[0].path, subject);
            assert!(causes[0].positions.is_empty());
            assert_eq!(
                answer[name].needed().contains("factor"),
                requirement == Requirement::Present
            );
        }
    }
}

fn number_json(outcome: &lemma_engine::Outcome) -> serde_json::Value {
    serde_json::to_value(outcome.value()).unwrap()
}

/// `1 + 10^-power` as the structured value of a number.
fn small_factor(power: u32) -> serde_json::Value {
    let scale = 10_u128.pow(power);
    serde_json::json!({
        "type": "number",
        "value": {
            "negative": false,
            "numerator": (scale + 1).to_string(),
            "denominator": scale.to_string()
        }
    })
}

const SMALL_GROWTH_RULES: [&str; 7] = [
    "rule first_factor: 1 + 1 / (10 ^ 30)",
    "rule second_factor: 1 + 1 / (10 ^ 31)",
    "rule first_rate: log first_factor",
    "rule second_rate: log second_factor",
    "rule first_result: exp first_rate",
    "rule second_result: exp second_rate",
    "rule plain: exp 0",
];

/// The recovered values for the exponents 30, 31 and 30 again, in three
/// arrangements: rules in source order, rules in reverse order and one row each.
fn recovered_in_each_arrangement() -> [Vec<serde_json::Value>; 3] {
    let named = |rules: Vec<&str>| {
        let answer = document::evaluate(
            &format!("spec small_growth\n{}\n", rules.join("\n")),
            "small_growth",
        );
        assert_eq!(answer["plain"], 1);
        ["first_result", "second_result", "first_result"]
            .map(|name| number_json(&answer[name]))
            .to_vec()
    };
    let forward = named(SMALL_GROWTH_RULES.to_vec());
    let reversed = named(SMALL_GROWTH_RULES.iter().rev().copied().collect());
    let rows = document::evaluate(
        r#"
spec growth
data exponent: number
rule factor: 1 + 1 / (10 ^ exponent)
rule rate: log factor
rule recovered: exp rate
spec portfolio
uses growth
data items: growth list
  -> with exponent: 30
  -> with exponent: 31
  -> with exponent: 30
"#,
        "portfolio",
    );
    let rows = (1..=3)
        .map(|row| {
            let factor = rows.get(&format!("items.{row}.factor")).unwrap();
            assert_eq!(number_json(&factor), small_factor([30, 31, 30][row - 1]));
            number_json(&rows.get(&format!("items.{row}.recovered")).unwrap())
        })
        .collect();
    [forward, reversed, rows]
}

#[test]
fn logarithm_inversion_agrees_across_rule_order_and_rows() {
    let [forward, reversed, rows] = recovered_in_each_arrangement();
    assert_eq!(forward, reversed);
    assert_eq!(forward, rows);
    // Equal inputs in independent rows give equal results.
    assert_eq!(rows[0], rows[2]);
}

const GUARDED_GROWTH: &str = r#"
spec guarded_growth
data factor: number
data use_growth: boolean
rule rate: 0 unless use_growth then log factor
rule recovered: exp rate
"#;

#[test]
fn untaken_logarithm_branch_introduces_no_reads() {
    use lemma_engine::data;
    let engine = document::load_ok(GUARDED_GROWTH);
    for input in [
        data! {"use_growth": false},
        data! {"use_growth": false, "factor": 0},
        data! {"use_growth": false, "factor": -5},
    ] {
        let answer = engine.evaluate("guarded_growth", "2026", input).unwrap();
        assert_eq!(answer["rate"], 0);
        assert_eq!(answer["recovered"], 1);
        for name in ["rate", "recovered"] {
            let outcome = &answer[name];
            assert!(outcome.violations().is_empty(), "{name}");
            assert!(outcome.needed().is_empty(), "{name}");
            let graph = outcome.explain();
            assert!(
                graph
                    .iter()
                    .all(|step| step.op != "log" && step.member.as_deref() != Some("factor")),
                "{name} must not read the untaken logarithm or its argument"
            );
        }
    }
}

#[test]
fn taken_logarithm_branch_keeps_its_requirement_and_subject() {
    use lemma_engine::{data, Requirement};
    let engine = document::load_ok(GUARDED_GROWTH);
    for (input, requirement, subject) in [
        (data! {"use_growth": true}, Requirement::Present, "factor"),
        (
            data! {"use_growth": true, "factor": 0},
            Requirement::InsideDomain,
            "rate",
        ),
        (
            data! {"use_growth": true, "factor": -5},
            Requirement::InsideDomain,
            "rate",
        ),
    ] {
        let answer = engine.evaluate("guarded_growth", "2026", input).unwrap();
        for name in ["rate", "recovered"] {
            assert!(answer[name].value().is_none());
            let causes = answer[name].violations();
            assert_eq!(causes.len(), 1, "{name}");
            assert_eq!(causes[0].requirement, requirement, "{name}");
            assert_eq!(causes[0].path, subject, "{name}");
        }
    }
}

#[test]
fn explicit_rounding_before_the_exponential_returns_one() {
    let answer = document::evaluate(
        r#"
spec rounded_growth
rule factor: 1 + 1 / (10 ^ 30)
rule rate: log factor
rule rounded_rate: rate -> round
rule result: exp rounded_rate
"#,
        "rounded_growth",
    );
    assert_eq!(number_json(&answer["factor"]), small_factor(30));
    assert_eq!(answer["rounded_rate"], 0);
    assert_eq!(answer["result"], 1);
    let graph = answer["result"].explain();
    for op in ["log", "round", "exp"] {
        assert_eq!(graph.iter().filter(|step| step.op == op).count(), 1, "{op}");
    }
}

#[test]
fn rule_chain_quadruple_is_exact_two_hundred() {
    let a = document::load_ok(
        r#"
spec t
data base_value: 50
rule doubled: base_value * 2
rule quadruple: doubled * 2
"#,
    )
    .evaluate("t", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(a["quadruple"], 200);
}

const RECONSTRUCTION: &str = r#"
spec reconstruction
data amount: number
rule x: (sqrt amount) + 2
rule y: sqrt amount
rule z: (x - 2) * y
rule eligible: z >= amount
"#;

#[test]
fn reconstruction_preserves_both_rule_references() {
    let answer = document::load_ok(RECONSTRUCTION)
        .evaluate("reconstruction", "2026", lemma_engine::data! {"amount": 2})
        .unwrap();
    let result = &answer["z"];
    let before = result.format().map(str::to_owned);
    let graph = result.explain();
    let product = graph.root().unwrap();
    assert_eq!(product.op, "mul");
    let &[difference, y] = product.reads.as_slice() else {
        panic!("the product must read the subtraction and y")
    };
    assert_eq!(graph[difference].op, "sub");
    let &[x, offset] = graph[difference].reads.as_slice() else {
        panic!("the subtraction must read x and the offset")
    };
    assert_eq!(graph[offset].format(), Some("2"));
    for (reference, member) in [(x, "x"), (y, "y")] {
        assert_eq!(graph[reference].expression, member);
        let &[target] = graph[reference].reads.as_slice() else {
            panic!("each reference must lead to its defining rule")
        };
        assert_eq!(graph[target].member.as_deref(), Some(member));
    }
    for (id, symbolic, decimal) in [
        (x, "2 + √2", "3.4142135623730950488016887242"),
        (y, "√2", "1.4142135623730950488016887242"),
        (difference, "√2", "1.4142135623730950488016887242"),
    ] {
        assert_eq!(graph[id].format(), Some(symbolic));
        assert_eq!(graph[id].decimal_preview().as_deref(), Some(decimal));
        assert_eq!(graph[id].format(), Some(symbolic));
    }
    assert_eq!(answer["x"].format(), Some("2 + √2"));
    assert_eq!(answer["x"].decimal_preview(), graph[x].decimal_preview());
    assert_eq!(answer["y"].decimal_preview(), graph[y].decimal_preview());
    assert_eq!(result.decimal_preview(), None);
    assert_eq!(result.format(), before.as_deref());
    assert_eq!(product.format(), result.format());
    assert_eq!(result, &2);
}

#[test]
fn reconstruction_compares_the_mathematical_value() {
    let engine = document::load_ok(RECONSTRUCTION);
    for amount in [0, 1, 4, 2, 3] {
        let answer = engine
            .evaluate(
                "reconstruction",
                "2026",
                lemma_engine::data! {"amount": amount},
            )
            .unwrap();
        assert!(
            matches!(
                answer["eligible"].value(),
                Some(lemma_engine::Value::Boolean(true))
            ),
            "amount = {amount}"
        );
        assert_eq!(answer["z"], amount);
    }
}

#[test]
fn reconstruction_returns_the_supplied_fraction_in_the_explanation() {
    let engine = document::load_ok(RECONSTRUCTION);
    for (hundredths, numerator, denominator) in [(0, "0", "1"), (25, "1", "4"), (50, "1", "2")] {
        let amount = rust_decimal::Decimal::new(hundredths, 2);
        let answer = engine
            .evaluate(
                "reconstruction",
                "2026",
                lemma_engine::data! {"amount": amount},
            )
            .unwrap();
        let result = &answer["z"];
        assert!(result.value().unwrap() == amount);
        let root = result.explain().root().unwrap();
        assert_eq!(
            serde_json::to_value(root).unwrap()["value"],
            serde_json::json!({
                "type": "number",
                "value": {"negative": false, "numerator": numerator, "denominator": denominator}
            })
        );
    }
}

#[test]
fn reconstruction_preserves_missing_and_negative_inputs() {
    use lemma_engine::{data, Requirement};
    let engine = document::load_ok(RECONSTRUCTION);
    for (input, requirement) in [
        (data! {}, Requirement::Present),
        (data! {"amount": -2}, Requirement::InsideDomain),
    ] {
        let answer = engine.evaluate("reconstruction", "2026", input).unwrap();
        for name in ["z", "eligible"] {
            assert!(answer[name].value().is_none());
            let causes = answer[name].violations();
            assert!(!causes.is_empty());
            for cause in causes {
                assert_eq!(cause.requirement, requirement);
                if requirement == Requirement::Present {
                    assert_eq!(cause.path, "amount");
                }
            }
        }
    }
}

#[test]
fn literal_reconstruction_is_exact() {
    let answer = document::evaluate(
        r#"
spec reconstruction
rule x: (sqrt 2) + 2
rule y: sqrt 2
rule z: (x - 2) * y
"#,
        "reconstruction",
    );
    assert_eq!(answer["z"], 2);
}

#[test]
fn root_is_strictly_greater_than_its_rounded_preview() {
    let answer = document::evaluate(
        r#"
spec threshold
rule root: sqrt 2
rule above: root > 1.4142135623730950488016887242
"#,
        "threshold",
    );
    assert!(matches!(
        answer["above"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn mixed_radical_conjugates_cancel_across_rules() {
    let answer = document::load_ok(
        r#"
spec conjugates
data first_amount: number
data second_amount: number
rule a: sqrt first_amount
rule b: sqrt second_amount
rule combined: a + b
rule difference: a - b
rule result: combined * difference
"#,
    )
    .evaluate(
        "conjugates",
        "2026",
        lemma_engine::data! {"first_amount": 2, "second_amount": 3},
    )
    .unwrap();
    assert_eq!(answer["result"], -1);
}

#[test]
fn scaled_radicals_compare_equal_across_rules() {
    let answer = document::load_ok(
        r#"
spec equivalent
data amount: number
rule scaled: 2 * (sqrt amount)
rule root: sqrt (4 * amount)
rule equal: scaled is root
"#,
    )
    .evaluate("equivalent", "2026", lemma_engine::data! {"amount": 5})
    .unwrap();
    assert!(matches!(
        answer["equal"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn exact_root_as_unit_scale_survives_conversion() {
    let answer = document::load_ok(
        r#"
spec geometry
data side: number
rule diagonal: sqrt side
data length: measure
  -> unit meter: 1
  -> unit diagonal_unit: diagonal
rule distance: 1 diagonal_unit as meter as number
rule squared: distance * distance
rule inverse: 1 meter as diagonal_unit as number
rule identity: distance * inverse
"#,
    )
    .evaluate("geometry", "2026", lemma_engine::data! {"side": 2})
    .unwrap();
    assert_eq!(answer["squared"], 2);
    assert_eq!(answer["identity"], 1);
}

#[test]
fn nonpositive_irrational_scale_reports_the_unit_requirement() {
    let answer = document::load_ok(
        r#"
spec geometry
data side: number
rule rate: 1 - sqrt side
data length: measure
  -> unit meter: 1
  -> unit offset_unit: rate
rule distance: 1 offset_unit as meter as number
"#,
    )
    .evaluate("geometry", "2026", lemma_engine::data! {"side": 2})
    .unwrap();
    let causes = answer["distance"].violations();
    assert_eq!(causes.len(), 1);
    assert_eq!(
        causes[0].requirement,
        lemma_engine::Requirement::ScalePositive
    );
}

#[test]
fn mixed_radical_order_is_independent_of_basis_and_operand_order() {
    let answer = document::load_ok(
        r#"
spec diagonal_lengths
data width_squared: number
data height_squared: number
rule a: sqrt width_squared
rule b: sqrt height_squared
rule combined: a + b
rule swapped: b + a
rule same_length: combined is swapped
rule above_three: combined > 3
rule below_four: 4 > combined
rule squared: combined * combined
rule expanded: 5 + 2 * (sqrt 6)
rule same_square: squared is expanded
rule longer: (sqrt 5) + (sqrt 7)
rule ordered: combined < longer
"#,
    )
    .evaluate(
        "diagonal_lengths",
        "2026",
        lemma_engine::data! {"width_squared": 2, "height_squared": 3},
    )
    .unwrap();
    for rule in [
        "same_length",
        "above_three",
        "below_four",
        "same_square",
        "ordered",
    ] {
        assert!(
            matches!(
                answer[rule].value(),
                Some(lemma_engine::Value::Boolean(true))
            ),
            "{rule}"
        );
    }
}
