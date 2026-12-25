#![cfg(feature = "compiler")]

//! Behaviour of unless chains that planning folds into an ordered dispatch table.
//!
//! The fold is invisible by design: these cases pin the observable behaviour it must
//! not change — selected result, veto propagation, released data and narration.

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{data, Value};

fn assert_explained_number(result: &lemma_engine::Outcome, expected: i64) {
    assert_eq!(*result, expected);
    let step = result.explain().last().expect("root step");
    assert!(step.value().expect("number") == rust_decimal::Decimal::from(expected));
    assert_eq!(*result, expected);
}

use document::present_paths;
const LOOKUP: &str = r#"
spec lookup
data code: text
  -> option "NL"
  -> option "BE"
  -> option "DE"
rule name: veto "unknown code"
  unless code is "NL" then "Netherlands"
  unless code is "BE" then "Belgium"
  unless code is "DE" then "Germany"
"#;
/// Same exclusive is-chain without option constraints so an unknown code reaches
/// the veto default instead of failing input validation.
const LOOKUP_OPEN: &str = r#"
spec lookup
data code: text
rule name: veto "unknown code"
  unless code is "NL" then "Netherlands"
  unless code is "BE" then "Belgium"
  unless code is "DE" then "Germany"
"#;

const TIERS: &str = r#"
spec tiers
data quantity: number
rule discount: 0
  unless quantity >= 10 then 5
  unless quantity >= 100 then 10
  unless quantity is 50 then 7
"#;

/// `tip` borrows the Kind of `alias`, which borrows the Kind of the rule that
/// owns the fold: the Piecewise pre-image sits two references away, not one.
const REFERENCE_CHAIN: &str = r#"
spec chain
data code: text
rule country: "other"
  unless code is "NL" then "Netherlands"
  unless code is "BE" then "Belgium"
rule alias: country
rule tip: alias
"#;

/// The dispatch rule is reached through a `uses` binding, so inside the
/// consumer's plan the scrutinee is a rule reference, not a data leaf.
const BOUND_SCRUTINEE: &str = r#"
spec zones
data dest: text
rule zone_of: 2
  unless dest is "100" then 5
  unless dest is "200" then 8

spec rates
data zone: number
data weight: number
rule rate: 0
  unless zone is 5 and weight >= 1 then 14.20
  unless zone is 8 and weight >= 1 then 20.00

spec quote
uses z: zones
  -> with dest: dest
uses r: rates
  -> with zone: zone
  -> with weight: weight
data dest: text
data weight: number
rule zone: z.zone_of
rule total: r.rate
"#;

const RATE_CARD: &str = r#"
spec rates
data zone: number
data weight: number
rule rate: 0
  unless zone is 2 and weight >= 1 then 10
  unless zone is 2 and weight >= 5 then 20
  unless zone is 3 and weight >= 1 then 30
  unless zone is 3 and weight >= 5 then 40
"#;
#[test]
fn conjunctive_rate_card_selects_by_zone_and_weight() {
    let engine = document::load_ok(RATE_CARD);
    for (zone, weight, expected) in [
        (1, 10, 0),
        (2, 0, 0),
        (2, 1, 10),
        (2, 4, 10),
        (2, 5, 20),
        (3, 1, 30),
        (3, 5, 40),
        (9, 100, 0),
    ] {
        let answer = engine
            .evaluate("rates", "2026", "2026", data! {"zone":zone,"weight":weight})
            .unwrap();
        assert_eq!(answer["rate"], expected, "zone={zone} weight={weight}");
    }
}

#[test]
fn conjunctive_rate_card_explain_matches_value_mode() {
    let engine = document::load_ok(RATE_CARD);
    for (zone, weight, expected) in [(2, 5, 20), (3, 1, 30), (1, 10, 0)] {
        let answer = engine
            .evaluate("rates", "2026", "2026", data! {"zone":zone,"weight":weight})
            .unwrap();
        assert_explained_number(&answer["rate"], expected);
    }
}

#[test]
fn conjunctive_rate_card_releases_weight_when_zone_misses() {
    let engine = document::load_ok(RATE_CARD);
    let response = engine
        .evaluate("rates", "2026", "2026", data! {"zone":9})
        .unwrap();
    assert!(
        response["rate"].needed().is_empty(),
        "no zone matches, so weight is not needed"
    );
}

#[test]
fn conjunctive_rate_card_still_needs_weight_when_zone_hits() {
    let engine = document::load_ok(RATE_CARD);
    let response = engine
        .evaluate("rates", "2026", "2026", data! {"zone":2})
        .unwrap();
    assert_eq!(
        present_paths(&response, "rate"),
        vec!["weight".to_string()],
        "a matching zone still needs the weight residual"
    );
}

#[test]
fn equality_lookup_selects_the_matching_arm() {
    let engine = document::load_ok(LOOKUP);
    for (code, expected) in [("NL", "Netherlands"), ("BE", "Belgium"), ("DE", "Germany")] {
        let answer = engine
            .evaluate("lookup", "2026", "2026", data! {"code":code})
            .unwrap();
        assert!(matches!(answer["name"].value(), Some(Value::Text(s)) if s == expected));
    }
}

#[test]
fn ordering_chain_holds_at_below_and_above_every_boundary() {
    let engine = document::load_ok(TIERS);
    // 50 is an exact hit on the last arm, which wins over the `>= 10` arm below it.
    for (quantity, expected) in [
        (0, 0),
        (9, 0),
        (10, 5),
        (49, 5),
        (50, 7),
        (51, 5),
        (99, 5),
        (100, 10),
        (1000, 10),
    ] {
        let answer = engine
            .evaluate("tiers", "2026", "2026", data! {"quantity":quantity})
            .unwrap();
        assert_eq!(answer["discount"], expected, "quantity {quantity}");
    }
}

#[test]
fn a_negative_scrutinee_lands_below_every_boundary() {
    let engine = document::load_ok(TIERS);
    let answer = engine
        .evaluate("tiers", "2026", "2026", data! {"quantity":-1000})
        .unwrap();
    assert_eq!(answer["discount"], 0);
}

#[test]
fn an_unmatched_scrutinee_falls_through_to_the_default() {
    let engine = document::load_ok(
        r#"
spec lookup
data code: text
rule name: veto "unknown code"
  unless code is "NL" then "Netherlands"
"#,
    );
    let answer = engine
        .evaluate("lookup", "2026", "2026", data! {"code":"ZZ"})
        .unwrap();
    assert!(answer["name"].value().is_none());
    assert_eq!(
        answer["name"].violations()[0].message.as_deref(),
        Some("unknown code")
    );
}

#[test]
fn an_unbound_scrutinee_propagates_as_missing_data() {
    let engine = document::load_ok(LOOKUP);
    let response = engine.evaluate("lookup", "2026", "2026", data! {}).unwrap();
    let result = &response["name"];
    assert!(
        result.value().is_none(),
        "an unbound scrutinee must veto, got {result:?}"
    );
    assert_eq!(
        present_paths(&response, "name"),
        vec!["code".to_string()],
        "the scrutinee is the only thing the rule still needs"
    );
}

// Each reference borrows the Kind of the one below it and records no pre-image
// of its own, so the walk that reports missing data has to follow the chain
// down to the rule that owns the fold.
#[test]
fn missing_data_travels_through_a_chain_of_references_to_a_dispatch_rule() {
    let engine = document::load_ok(REFERENCE_CHAIN);
    let response = engine.evaluate("chain", "2026", "2026", data! {}).unwrap();
    for name in ["country", "alias", "tip"] {
        let result = &response[name];
        assert!(
            result.value().is_none(),
            "'{name}' has no value without a code: {result:?}"
        );
        assert_eq!(
            present_paths(&response, name),
            vec!["code".to_string()],
            "'{name}' still needs the scrutinee the references lead to"
        );
    }
}

#[test]
fn a_reference_chain_carries_the_value_it_borrows() {
    let engine = document::load_ok(REFERENCE_CHAIN);
    let answer = engine
        .evaluate("chain", "2026", "2026", data! {"code":"BE"})
        .unwrap();
    for name in ["country", "alias", "tip"] {
        assert!(
            matches!(answer[name].value(),Some(Value::Text(s)) if s=="Belgium"),
            "rule {name}"
        );
    }
}

#[test]
fn a_bound_rule_scrutinee_reports_the_data_behind_it() {
    let engine = document::load_ok(BOUND_SCRUTINEE);

    let response = engine
        .evaluate("quote", "2026", "2026", data! {"weight":1})
        .unwrap();
    let result = &response["total"];
    assert!(
        result.value().is_none(),
        "the rule bound to the scrutinee has no value: {result:?}"
    );
    assert_eq!(present_paths(&response, "total"), vec!["dest".to_string()]);

    let response = engine
        .evaluate("quote", "2026", "2026", data! {"dest":"100","weight":1})
        .unwrap();
    assert_eq!(response["total"].format(), Some("14.2"));
}

// The regions the dispatch did not select must release their data, exactly as the
// untaken arms of a Piecewise do.
#[test]
fn losing_regions_release_their_data() {
    let engine = document::load_ok(
        r#"
spec routing
data code: text
data dutch_rate: number
data belgian_rate: number
rule rate: 0
  unless code is "NL" then dutch_rate
  unless code is "BE" then belgian_rate
"#,
    );
    let response = engine
        .evaluate("routing", "2026", "2026", data! {"code":"NL"})
        .unwrap();
    assert!(!response["rate"].needed().contains("belgian_rate"));
    let missing = present_paths(&response, "rate");
    assert_eq!(
        missing,
        ["dutch_rate".to_string()].as_slice(),
        "only the selected region's data is still needed, got {missing:?}"
    );
}

#[test]
fn every_region_is_released_when_the_default_wins() {
    let engine = document::load_ok(
        r#"
spec routing
data code: text
data dutch_rate: number
data belgian_rate: number
rule rate: 0
  unless code is "NL" then dutch_rate
  unless code is "BE" then belgian_rate
"#,
    );
    let response = engine
        .evaluate("routing", "2026", "2026", data! {"code":"ZZ"})
        .unwrap();
    assert!(
        response["rate"].needed().is_empty(),
        "no arm can win, so neither rate is needed: {:?}",
        present_paths(&response, "rate")
    );
}

// A result shared by several regions stays live when one of them is selected.
#[test]
fn a_result_reachable_from_two_regions_is_not_released() {
    let engine = document::load_ok(
        r#"
spec shared
data code: text
data special: number
rule rate: 0
  unless code is "NL" then special
  unless code is "BE" then special
"#,
    );
    let response = engine
        .evaluate("shared", "2026", "2026", data! {"code":"BE"})
        .unwrap();
    assert_eq!(
        present_paths(&response, "rate"),
        vec!["special".to_string()],
        "the selected region needs it, so it must not be released"
    );
}

#[test]
fn explain_and_value_modes_agree_at_every_tier_region() {
    let engine = document::load_ok(TIERS);
    for (quantity, expected) in [
        (0, 0),
        (9, 0),
        (10, 5),
        (49, 5),
        (50, 7),
        (51, 5),
        (99, 5),
        (100, 10),
        (1000, 10),
    ] {
        let answer = engine
            .evaluate("tiers", "2026", "2026", data! {"quantity":quantity})
            .unwrap();
        assert_explained_number(&answer["discount"], expected);
    }
}

fn tier(quantity: i64) -> lemma_engine::Outcome {
    document::load_ok(TIERS)
        .evaluate("tiers", "2026", "2026", data! {"quantity": quantity})
        .expect("evaluate")["discount"]
        .clone()
}

#[test]
fn explanation_states_the_matched_condition_with_its_data() {
    let outcome = tier(100);
    let graph = outcome.explain();
    let matched = graph
        .iter()
        .find(|step| step.expression() == "quantity >= 100")
        .expect("matched guard");
    assert_eq!(matched.format(), Some("true"));
    let quantity = &graph[matched.reads[0]];
    assert_eq!(quantity.expression(), "quantity");
    assert_eq!(quantity.format(), Some("100"));
}

#[test]
fn explanation_states_untaken_conditions_as_the_flipped_fact() {
    let outcome = tier(10);
    let text = outcome.explain().to_string();
    let conditions = text
        .lines()
        .filter_map(|line| {
            line.strip_prefix("├─ ")
                .or_else(|| line.strip_prefix("└─ "))
        })
        .collect::<Vec<_>>();
    assert_eq!(
        conditions,
        ["quantity < 100", "quantity is not 50", "quantity >= 10"],
        "{text}"
    );
}

#[test]
fn exclusive_point_lookup_mid_hit_states_only_the_winner() {
    let answer = document::load_ok(LOOKUP)
        .evaluate("lookup", "2026", "2026", data! {"code":"DE"})
        .expect("evaluate");
    let graph = answer["name"].explain();
    let [guard, result] = graph.root().expect("lookup").reads.as_slice() else {
        panic!("one guard and one selected result expected")
    };
    assert_eq!(graph[*guard].expression(), "code is \"DE\"");
    assert_eq!(graph[*guard].format(), Some("true"));
    assert_eq!(graph[*result].format(), Some("Germany"));
    assert_eq!(graph.to_string(), "name: Germany\n└─ code is \"DE\"");
}

#[test]
fn inequality_matched_cause_still_expands_data_in_ascii() {
    let outcome = tier(100);
    let text = outcome.explain().to_string();
    let lines = text.lines().collect::<Vec<_>>();
    assert!(
        lines
            .windows(2)
            .any(|pair| pair[0].ends_with("quantity >= 100") && pair[1].ends_with("quantity: 100")),
        "{text}"
    );
}

#[test]
fn exclusive_point_lookup_default_attaches_scrutinee_without_is_not_dump() {
    let answer = document::load_ok(LOOKUP_OPEN)
        .evaluate("lookup", "2026", "2026", data! {"code":"FR"})
        .expect("evaluate");
    let result = &answer["name"];
    assert!(result.value().is_none());
    let violations = result.violations();
    let [reason] = violations.as_slice() else {
        panic!("one violation expected")
    };
    assert_eq!(reason.message.as_deref(), Some("unknown code"));
    let graph = result.explain();
    let code = graph
        .iter()
        .find(|step| step.member.as_deref() == Some("code"))
        .expect("scrutinee");
    assert_eq!(code.format(), Some("FR"));
    let text = graph.to_string();
    assert_eq!(text.matches("code is not").count(), 0, "{text}");
    assert_eq!(text.matches("code: FR").count(), 1, "{text}");
}

#[test]
fn a_vetoed_scrutinee_narrates_a_condition_from_the_pre_image() {
    let answer = document::evaluate(LOOKUP, "lookup");
    let graph = answer["name"].explain();
    assert_eq!(graph.body(), "code is \"DE\"");
}

/// A residual that is a bare boolean data leaf stays a Piecewise inside
/// each key region. Every arm body is the literal `true`, so the three arms share
/// one body id.
const ISSUE_NEGATED: &str = r#"
spec repro
data model: text
data quantity: number
data remote_negated: boolean
data hybrid_negated: boolean
data onsite_negated: boolean
rule negated: false
  unless model is "remote" and remote_negated then true
  unless model is "hybrid" and hybrid_negated then true
  unless model is "onsite" and onsite_negated then true
rule accepted: quantity is 1 and not negated
"#;

#[test]
fn issue_92_negated_matrix_agrees_in_value_and_explain_modes() {
    let engine = document::load_ok(ISSUE_NEGATED);
    for model in ["remote", "hybrid", "onsite", "other"] {
        for value in [false, true] {
            let expected = model != "other" && value;
            for explain in [false, true] {
                let response = engine
                    .evaluate(
                        "repro",
                        "2026",
                        "2026",
                        data! {
                            "model": model,
                            "quantity": 1,
                            "remote_negated": value && model == "remote",
                            "hybrid_negated": value && model == "hybrid",
                            "onsite_negated": value && model == "onsite",
                        },
                    )
                    .expect("evaluate");
                let negated = &response["negated"];
                let accepted = &response["accepted"];
                if explain {
                    let graph = negated.explain();
                    assert_eq!(
                        graph.root().expect("negated").format(),
                        Some(expected.to_string().as_str())
                    );
                    assert_eq!(
                        accepted.explain().root().expect("accepted").format(),
                        Some((!expected).to_string().as_str())
                    );
                    if expected {
                        let text = graph.to_string();
                        let winning = format!("model is \"{model}\" and {model}_negated");
                        assert!(text.lines().any(|line| line.ends_with(&winning)), "{text}");
                    }
                }
                assert_eq!(negated.format(), Some(expected.to_string().as_str()));
                assert_eq!(accepted.format(), Some((!expected).to_string().as_str()));
            }
        }
    }
}

#[test]
fn issue_92_missing_residual_reports_only_the_selected_flag() {
    let engine = document::load_ok(ISSUE_NEGATED);
    let response = engine
        .evaluate(
            "repro",
            "2026",
            "2026",
            data! {"model":"remote","quantity":1},
        )
        .unwrap();
    let negated = &response["negated"];
    assert!(
        negated.value().is_none(),
        "remote_negated is needed: {negated:?}"
    );
    assert_eq!(
        present_paths(&response, "negated"),
        vec!["remote_negated".to_string()],
        "only the selected region's residual is needed"
    );
}
/// Residual `n > m` compares two data, so it does not fold into a nested dispatch.
const TWO_DATA_RESIDUAL: &str = r#"
spec residual
data model: text
data n: number
data m: number
rule r: 0
  unless model is "a" and n > m then 1
  unless model is "b" and n > m then 2
"#;
#[test]
fn issue_92_two_data_residual_agrees_in_both_modes() {
    let engine = document::load_ok(TWO_DATA_RESIDUAL);
    for (model, n, m, expected) in [
        ("a", 5, 3, 1),
        ("a", 1, 3, 0),
        ("b", 5, 3, 2),
        ("b", 1, 3, 0),
        ("c", 5, 3, 0),
    ] {
        let answer = engine
            .evaluate(
                "residual",
                "2026",
                "2026",
                data! {"model":model,"n":n,"m":m},
            )
            .unwrap();
        assert_explained_number(&answer["r"], expected);
    }
}
/// Boolean residuals with numeric bodies; no residual is a comparison.
const BOOLEAN_RESIDUAL: &str = r#"
spec flags
data model: text
data flag: boolean
data flag2: boolean
rule r: 0
  unless model is "a" and flag then 1
  unless model is "b" and flag2 then 2
"#;
#[test]
fn issue_92_boolean_residual_with_numeric_bodies_agrees_in_both_modes() {
    let engine = document::load_ok(BOOLEAN_RESIDUAL);
    for (model, flag, flag2, expected) in [
        ("a", true, false, 1),
        ("a", false, false, 0),
        ("b", false, true, 2),
        ("b", false, false, 0),
        ("c", true, true, 0),
    ] {
        let answer = engine
            .evaluate(
                "flags",
                "2026",
                "2026",
                data! {"model":model,"flag":flag,"flag2":flag2},
            )
            .unwrap();
        assert_explained_number(&answer["r"], expected);
    }
}
/// The `b` region decides from `extra` alone; the `c` arm sits above it and its
/// residual `flag_c` is never read by the evaluator for `model is b`.
const RESIDUAL_ABOVE_WINNER: &str = r#"
spec above
data model: text
data extra: boolean
data amount: number
data flag_c: boolean
rule r: 0
  unless model is "b" and extra then amount
  unless flag_c and model is "c" then 3
"#;
#[test]
fn issue_92_missing_data_ignores_residuals_of_regions_the_evaluator_does_not_read() {
    let engine = document::load_ok(RESIDUAL_ABOVE_WINNER);
    let response = engine
        .evaluate("above", "2026", "2026", data! {"model":"b","extra":true})
        .unwrap();
    let result = &response["r"];
    assert!(result.value().is_none(), "amount is needed: {result:?}");
    assert!(!result.needed().contains("flag_c"));
    assert_eq!(
        present_paths(&response, "r"),
        vec!["amount".to_string()],
        "flag_c belongs to the c region, which the b selection never reads"
    );
}
