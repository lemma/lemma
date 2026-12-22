#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn cross_rule_sqrt_product_multiplies_the_rounded_root() {
    let a = document::load_ok(
        r#"
spec test
rule sqrt_two: sqrt 2
rule sqrt_product: sqrt_two * sqrt_two
"#,
    )
    .evaluate("test", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    // `sqrt 2` is the nearest multiple of 10^-28, and its product with itself is exact.
    assert_eq!(
        number_json(&a["sqrt_product"]),
        serde_json::json!({"type": "number", "value": {
            "negative": false,
            "numerator": "49999999999999999999999999999314242287890508342735591641",
            "denominator": "25000000000000000000000000000000000000000000000000000000"
        }})
    );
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
    .evaluate("t", "2026", "2026", lemma_engine::data! {})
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
        let answer = engine.evaluate("growth", "2026", "2026", input).unwrap();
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
        let answer = engine
            .evaluate("guarded_growth", "2026", "2026", input)
            .unwrap();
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
        let answer = engine
            .evaluate("guarded_growth", "2026", "2026", input)
            .unwrap();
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
    .evaluate("t", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(a["quadruple"], 200);
}

/// Every calculation with a root that is not rational gives a number.
#[test]
fn calculations_with_an_irrational_root_give_numbers() {
    let answer = document::load_ok(
        r#"
spec diagonals
data side: number
rule half: (sqrt side) * 50%
rule cube: (sqrt side) ^ 3
rule sine: sin (sqrt side)
rule fourth_root: sqrt (sqrt side)
rule three_roots: (sqrt side) + (sqrt 3) + (sqrt 5)
rule constant_roots: (sqrt 2) + (sqrt 3) + (sqrt 5)
"#,
    )
    .evaluate("diagonals", "2026", "2026", lemma_engine::data! {"side": 2})
    .unwrap();
    for (rule, numerator, denominator) in [
        (
            "half",
            "7071067811865475244008443621",
            "10000000000000000000000000000",
        ),
        (
            "cube",
            "353553390593273762200422181045150960715164062311525963411710009995922232843027372061",
            "125000000000000000000000000000000000000000000000000000000000000000000000000000000000",
        ),
        (
            "sine",
            "9877659459927355270691340721",
            "10000000000000000000000000000",
        ),
        (
            "fourth_root",
            "5946035575013605333587499853",
            "5000000000000000000000000000",
        ),
        (
            "three_roots",
            "3363957717151101274211442959",
            "625000000000000000000000000",
        ),
        (
            "constant_roots",
            "3363957717151101274211442959",
            "625000000000000000000000000",
        ),
    ] {
        assert!(answer[rule].violations().is_empty(), "{rule}");
        assert_eq!(
            number_json(&answer[rule]),
            serde_json::json!({"type": "number", "value": {
                "negative": false,
                "numerator": numerator,
                "denominator": denominator
            }}),
            "{rule}"
        );
    }
}

#[test]
fn calculations_with_a_root_keep_missing_and_negative_inputs() {
    use lemma_engine::{data, Requirement};
    let engine = document::load_ok(
        r#"
spec reconstruction
data amount: number
rule x: (sqrt amount) + 2
rule y: sqrt amount
rule z: (x - 2) * y
rule eligible: z >= amount
"#,
    );
    for (input, requirement) in [
        (data! {}, Requirement::Present),
        (data! {"amount": -2}, Requirement::InsideDomain),
    ] {
        let answer = engine
            .evaluate("reconstruction", "2026", "2026", input)
            .unwrap();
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
fn a_root_as_unit_size_converts_to_numbers() {
    let answer = document::load_ok(
        r#"
spec geometry
data side: number
rule diagonal: sqrt side
data length: measure
  -> unit meter: 1
  -> unit diagonal_unit: diagonal
rule distance: 1 diagonal_unit as meter as number
rule inverse: 1 meter as diagonal_unit as number
rule identity: distance * inverse
rule same: distance is diagonal
"#,
    )
    .evaluate("geometry", "2026", "2026", lemma_engine::data! {"side": 2})
    .unwrap();
    assert_eq!(answer["identity"], 1);
    assert!(matches!(
        answer["same"].value(),
        Some(lemma_engine::Value::Boolean(true))
    ));
}

#[test]
fn a_negative_unit_size_from_a_root_reports_the_unit_requirement() {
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
    .evaluate("geometry", "2026", "2026", lemma_engine::data! {"side": 2})
    .unwrap();
    let causes = answer["distance"].violations();
    assert_eq!(causes.len(), 1);
    assert_eq!(
        causes[0].requirement,
        lemma_engine::Requirement::ScalePositive
    );
}
