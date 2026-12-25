#![cfg(feature = "compiler")]

//! Only an entirely final violation permits recovery.
#[path = "support/document.rs"]
pub mod document;
use lemma_engine::{Requirement, Value};

#[test]
fn unless_validated_price_is_veto_then_fallback_value() {
    let code = r#"
spec pricing
data price: -5
data quantity: 2
rule validated_price: price
    unless price < 0 then veto "Price cannot be negative"
rule total: validated_price * quantity
    unless validated_price is veto then 0
"#;
    let answer = document::evaluate(code, "pricing");
    assert_eq!(answer["total"], 0);
}

#[test]
fn unless_re_veto_uses_outer_message_only() {
    let code = r#"
spec pricing
data price: -5
rule validated_price: price
    unless price < 0 then veto "Price cannot be negative"
rule total: validated_price
    unless validated_price is veto then veto "Upstream failed"
"#;
    let answer = document::evaluate(code, "pricing");
    let violations = answer["total"].violations();
    assert_eq!(violations.len(), 1);
    assert_eq!(violations[0].path, "total");
    assert_eq!(violations[0].requirement, Requirement::Stated);
    assert_eq!(violations[0].message.as_deref(), Some("Upstream failed"));
}

#[test]
fn rule_reference_is_veto_when_rule_vetoed() {
    let code = r#"
spec pricing
data quantity: -1
rule validated_quantity: quantity
    unless quantity < 0 then veto "Measure cannot be negative"
rule flag: validated_quantity is veto
"#;
    let answer = document::evaluate(code, "pricing");
    assert!(matches!(answer["flag"].value(), Some(Value::Boolean(true))));
}

#[test]
fn unless_on_rule_reference_is_veto_uses_rule_result_not_inlined_body() {
    let code = r#"
spec pricing
data price: 10
data quantity: -1
rule validated_quantity: quantity
    unless quantity < 0 then veto "Measure cannot be negative"
rule total: price * validated_quantity
    unless validated_quantity is veto then 0
"#;
    let answer = document::evaluate(code, "pricing");
    assert_eq!(answer["total"], 0);
}

#[test]
fn operand_is_veto_false_when_operand_has_value() {
    let code = r#"
spec pricing
data price: 10
rule validated_price: price
    unless price < 0 then veto "Price cannot be negative"
rule flag: validated_price is veto
"#;
    let answer = document::evaluate(code, "pricing");
    assert!(matches!(
        answer["flag"].value(),
        Some(Value::Boolean(false))
    ));
}

#[test]
fn commutative_veto_is_validated_price_matches_is_veto() {
    let code = r#"
spec pricing
data price: -5
rule validated_price: price
    unless price < 0 then veto "negative"
rule left_to_right: validated_price is veto
rule right_to_left: veto is validated_price
"#;
    let answer = document::evaluate(code, "pricing");
    for name in ["left_to_right", "right_to_left"] {
        assert!(matches!(answer[name].value(), Some(Value::Boolean(true))));
    }
}

#[test]
fn not_veto_is_x_matches_is_not_veto() {
    let code = r#"
spec pricing
data price: 10
rule validated_price: price
rule a: validated_price is not veto
rule b: not veto is validated_price
"#;
    let answer = document::evaluate(code, "pricing");
    for name in ["a", "b"] {
        assert!(matches!(answer[name].value(), Some(Value::Boolean(true))));
    }
}

#[test]
fn explanation_records_result_is_veto_on_unless_fallback() {
    let code = r#"
spec pricing
data price: -5
data quantity: 1
rule validated_price: price
    unless price < 0 then veto "negative"
rule total: validated_price * quantity
    unless validated_price is veto then 0
"#;
    let answer = document::evaluate(code, "pricing");
    let graph = answer["total"].explain();
    let [condition, selected] = graph.root().expect("total").reads.as_slice() else {
        panic!("expected one guard and one selected result")
    };
    assert_eq!(graph[*condition].expression(), "validated_price is veto");
    assert_eq!(graph[*condition].op, "is_veto");
    let [read] = graph[*condition].reads.as_slice() else {
        panic!("inspection reads its operand once")
    };
    assert_eq!(
        graph[*read].violations(),
        answer["validated_price"].violations()
    );
    assert!(answer["total"].violations().is_empty());
    assert_eq!(graph[*condition].format(), Some("true"));
    assert_eq!(graph[*selected].format(), Some("0"));
}

#[test]
fn parse_rejects_veto_with_message_in_is_veto_comparison() {
    let code = r#"
spec bad
data x: 1
rule r: x is veto "no"
"#;
    let error =
        document::plan_all(&mut lemma_engine::Engine::new(), code).expect_err("invalid comparison");
    let lemma_engine::Error::Parse(error) = error else {
        panic!("{error:?}")
    };
    assert_eq!(error.message(), "Expected an expression, found 'veto'");
}

#[test]
fn mixed_veto_retains_order_until_the_request_establishes_a_failure() {
    let code = r#"spec pricing
data quantity: number
rule price: veto "Product discontinued"
rule total: quantity * price
rule unavailable: total is veto
rule available: (quantity * price) is not veto
rule nested: (total is veto) is veto
rule recovered: total unless total is veto then 0"#;
    let engine = document::load_ok(code);
    let partial = engine
        .evaluate("pricing", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    let causes = partial["total"].violations();
    assert_eq!(causes.len(), 2);
    assert_eq!(causes[0].path, "quantity");
    assert_eq!(causes[0].requirement, Requirement::Present);
    assert_eq!(causes[1].path, "price");
    assert_eq!(causes[1].message.as_deref(), Some("Product discontinued"));
    for rule in ["unavailable", "available", "nested", "recovered"] {
        assert_eq!(partial[rule].violations(), causes);
    }
    let complete = engine
        .evaluate(
            "pricing",
            "2026",
            "2026",
            lemma_engine::data! {"quantity":2},
        )
        .unwrap();
    assert_eq!(complete["unavailable"].format(), Some("true"));
    assert_eq!(complete["available"].format(), Some("false"));
    assert_eq!(complete["nested"].format(), Some("false"));
    assert_eq!(complete["recovered"], 0);
    assert_eq!(
        (
            partial["price"].needed().paths(),
            partial["total"].needed().paths(),
            partial["unavailable"].needed().paths()
        ),
        (vec![], vec![], vec!["quantity".to_owned()])
    );
}

#[test]
fn inspection_of_a_standalone_veto_needs_no_value_witness() {
    let answer = document::evaluate(
        r#"spec pricing
rule price: veto "Discontinued"
rule unavailable: price is veto"#,
        "pricing",
    );
    assert_eq!(answer["unavailable"].format(), Some("true"));
}

#[test]
fn veto_recovery_keeps_the_imported_primary_and_selects_only_the_secondary() {
    let source = r#"spec carrier
data supported: boolean
rule price: 25 unless not supported then veto "Destination unsupported"

spec delivery
uses primary: carrier
  -> with supported: false
uses secondary: carrier
  -> with supported: true
rule shipping_price: primary.price
  unless primary.price is veto then secondary.price"#;
    let answer = document::evaluate(source, "delivery");
    let result = &answer["shipping_price"];
    assert_eq!(*result, 25);
    assert!(result.violations().is_empty());
    let explanation = result.explain();
    let [condition, selected] = explanation.root().unwrap().reads.as_slice() else {
        panic!("expected guard and selected branch")
    };
    assert_eq!(
        explanation[*condition].expression(),
        "primary.price is veto"
    );
    assert!(explanation[*condition]
        .origins
        .iter()
        .any(|(_, span)| &source[span.start..span.end] == "primary.price is veto"));
    assert_eq!(explanation[*selected].expression(), "secondary.price");
    let failure = explanation
        .iter()
        .find(|step| step.spec == "carrier" && step.op == "violate")
        .unwrap();
    assert_eq!(failure.violations()[0].path, "primary.price");
    assert_eq!(
        failure.violations()[0].message.as_deref(),
        Some("Destination unsupported")
    );
    assert!(failure
        .origins
        .iter()
        .any(|(_, span)| &source[span.start..span.end] == r#"veto "Destination unsupported""#));
}

#[test]
fn veto_recovery_gets_its_type_from_the_secondary() {
    let source = r#"spec pricing
data alternative_price: number
rule price: veto "Discontinued"
rule recovered: price unless price is veto then alternative_price"#;
    let engine = document::load_ok(source);
    let partial = engine
        .evaluate("pricing", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(partial["recovered"].needed().paths(), ["alternative_price"]);
    let complete = engine
        .evaluate(
            "pricing",
            "2026",
            "2026",
            lemma_engine::data! {"alternative_price":19},
        )
        .unwrap();
    assert_eq!(complete["recovered"], 19);
}

#[test]
fn veto_inspection_preserves_constant_validation_and_runtime_failures() {
    document::expect_plan_error(
        "spec pricing\nrule invalid: (1 / 0) is veto",
        "constant expression divides by zero",
    );
    let source = r#"spec pricing
data quantity: number
rule failed: (1 / quantity) is veto
rule succeeded: (1 / quantity) is not veto"#;
    let engine = document::load_ok(source);
    for (quantity, failed, succeeded) in [(0, "true", "false"), (1, "false", "true")] {
        let result = engine
            .evaluate(
                "pricing",
                "2026",
                "2026",
                lemma_engine::data! {"quantity":quantity},
            )
            .unwrap();
        assert_eq!(result["failed"].format(), Some(failed));
        assert_eq!(result["succeeded"].format(), Some(succeeded));
    }
}

#[test]
fn veto_inspection_after_absorption_and_missing_inputs() {
    let source = r#"spec review
data approved: boolean
rule prohibited: veto "Prohibited"
rule decision: approved and prohibited
rule override: approved or prohibited
rule unavailable: decision is veto
rule blocked: override is veto"#;
    let engine = document::load_ok(source);
    let partial = engine
        .evaluate("review", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    for (operand, probe) in [("decision", "unavailable"), ("override", "blocked")] {
        assert_eq!(partial[operand].violations().len(), 2);
        assert_eq!(partial[operand].violations(), partial[probe].violations());
    }
    for (approved, unavailable, blocked) in [(true, "true", "false"), (false, "false", "true")] {
        let result = engine
            .evaluate(
                "review",
                "2026",
                "2026",
                lemma_engine::data! {"approved":approved},
            )
            .unwrap();
        assert_eq!(result["unavailable"].format(), Some(unavailable));
        assert_eq!(result["blocked"].format(), Some(blocked));
    }
}

#[test]
fn veto_inspection_of_list_predicates_preserves_decisive_rows() {
    let source = r#"spec review
data name: text
data approved: boolean
rule decision: approved unless name is "Suspended" then veto "Suspended"

spec reviews
uses review
data applications: review list
  -> with name: "Suspended", approved: false
  -> with name: "Eligible", approved: true
rule any_failed: (applications -> any(decision)) is veto
rule all_failed: (applications -> all(decision)) is veto
rule has_failure: applications -> any(decision is veto)"#;
    for (eligible, any_failed, all_failed) in
        [("true", "false", "true"), ("false", "true", "false")]
    {
        let code = source.replace("approved: true", &format!("approved: {eligible}"));
        let answer = document::evaluate(&code, "reviews");
        assert_eq!(answer["any_failed"].format(), Some(any_failed));
        assert_eq!(answer["all_failed"].format(), Some(all_failed));
        assert_eq!(answer["has_failure"].format(), Some("true"));
    }
}

#[test]
fn strict_veto_demand() {
    let a = document::evaluate(
        r#"spec pricing
data quantity: number
rule price: veto "Product discontinued"
rule total: quantity * price"#,
        "pricing",
    );
    assert_eq!(a["total"].needed().paths(), Vec::<String>::new());
}

#[test]
fn veto_uses_the_pinned_current_or_requested_carrier_version() {
    use lemma_engine::{data, InputValue};

    let source = r#"spec carrier 2024-01-01
data suspended: true
rule price: 18 unless suspended then veto "Route suspended"

spec carrier 2026-01-01
data suspended: false
rule price: 25 unless suspended then veto "Route retired"

spec delivery 2026-01-01
data shipped_at: date
uses historic: carrier 2024-06-01
uses current: carrier
uses chosen: carrier
  -> effective shipped_at
rule previous: historic.price is veto
rule available: current.price is not veto
rule rejected: chosen.price is veto
rule price: chosen.price unless rejected then current.price"#;
    let engine = document::load_ok(source);
    let plan = engine.plan("delivery").unwrap();
    let pending = plan.evaluate("2026", "2026", data! {}).unwrap();
    assert_eq!(pending["previous"].format(), Some("true"));
    assert_eq!(pending["available"].format(), Some("true"));
    assert_eq!(
        document::present_paths(&pending, "rejected"),
        ["shipped_at"]
    );
    assert_eq!(
        pending["price"].violations(),
        pending["rejected"].violations()
    );
    for (date, rejected) in [("2025-12-31", "true"), ("2026-01-01", "false")] {
        let answer = plan
            .evaluate(
                "2026",
                "2026",
                data! {"shipped_at":InputValue::Date(date.into())},
            )
            .unwrap();
        assert_eq!(answer["rejected"].format(), Some(rejected));
        assert_eq!(answer["price"], 25);
        let trace = answer["price"].explain();
        let failures: Vec<_> = trace.iter().filter(|step| step.op == "violate").collect();
        if date == "2025-12-31" {
            let [failure] = failures.as_slice() else {
                panic!("expected only the chosen historic failure")
            };
            assert_eq!(failure.violations()[0].path, "chosen.price");
            let historic = plan.identity_at("2026", "historic").unwrap();
            assert_ne!(
                historic.effective_from,
                plan.identity_at("2026", "current").unwrap().effective_from
            );
            assert_eq!(failure.effective_from, historic.effective_from);
            assert_eq!(
                failure.violations()[0].message.as_deref(),
                Some("Route suspended")
            );
            assert!(failure
                .origins
                .iter()
                .any(|(_, span)| &source[span.start..span.end] == r#"veto "Route suspended""#));
        } else {
            assert!(failures.is_empty());
        }
    }
}

#[test]
fn veto_preserves_the_provider_repository_and_the_selected_failure() {
    for repo in ["freight", "@shipping/freight"] {
        let source = format!(
            r#"spec delivery
uses primary: {repo} carrier
uses backup: carrier
rule charge: primary.price unless primary.price is veto then backup.price
rule unavailable: charge is veto

spec carrier
data closed: true
rule price: 22 unless closed then veto "Depot closed"

repo {repo}
spec carrier
data suspended: true
rule price: 18 unless suspended then veto "No service""#
        );
        let answer = document::evaluate(&source, "delivery");
        assert_eq!(answer["unavailable"].format(), Some("true"));
        let failures = answer["charge"].violations();
        assert_eq!(failures.len(), 1);
        assert_eq!(failures[0].path, "backup.price");
        assert_eq!(failures[0].message.as_deref(), Some("Depot closed"));
        let trace = answer["charge"].explain();
        let causes: Vec<_> = trace
            .iter()
            .filter(|step| step.op == "violate")
            .map(|step| {
                (
                    step.repository.as_deref(),
                    step.violations()[0].path.clone(),
                )
            })
            .collect();
        assert_eq!(
            causes,
            [
                (Some(repo), "primary.price".to_owned()),
                (None, "backup.price".to_owned())
            ]
        );
    }
}

#[test]
fn recursive_rows_recover_locally_and_share_the_global_input() {
    use lemma_engine::data;
    let source = r#"global spec settings
data factor: number

spec line
uses settings
data amount: number
data parts: line list
rule charge: amount * settings.factor unless amount < 0 then veto "Refund"
rule billable: charge unless charge is veto then 0
rule total: billable + (parts -> sum parts.total)

spec invoice
uses line
data lines: line list
rule total: lines -> sum lines.total
rule ready: total is not veto"#;
    let engine = document::load_ok(source);
    let plan = engine.plan("invoice").unwrap();
    let open = plan
        .evaluate(
            "2026",
            "2026",
            data! {"lines":[{"amount":3,"parts":[{"amount":-4},{"amount":5}]}]},
        )
        .unwrap();
    assert_eq!(open["ready"].violations(), open["total"].violations());
    assert_eq!(open["ready"].needed().paths(), ["settings.factor"]);
    let answer = plan
        .evaluate(
            "2026",
            "2026",
            data! {"lines":[{"amount":3,"parts":[{"amount":-4},{"amount":5}]}],"settings.factor":2},
        )
        .unwrap();
    assert_eq!(answer["total"], 16);
    assert_eq!(answer["ready"].format(), Some("true"));
    let trace = answer["total"].explain();
    let failures: Vec<_> = trace.iter().filter(|step| step.op == "violate").collect();
    let [refund] = failures.as_slice() else {
        panic!("expected a single rejected child")
    };
    assert_eq!(refund.violations()[0].path, "lines.1.parts.1.charge");
    assert_eq!(refund.violations()[0].message.as_deref(), Some("Refund"));
}

#[test]
fn dynamic_unit_veto_tracks_the_selected_provider_scale() {
    use lemma_engine::data;
    let source = r#"spec tariff
data rate: number
data money: measure
  -> unit eur: 1
  -> unit usd: validated_rate
rule validated_rate: rate unless rate <= 0 then veto "Invalid exchange rate"
rule charge: 10 usd as eur as number

spec delivery
uses primary: tariff
uses secondary: tariff
rule amount: primary.charge unless primary.charge is veto then secondary.charge"#;
    let engine = document::load_ok(source);
    let plan = engine.plan("delivery").unwrap();
    let open = plan
        .evaluate("2026", "2026", data! {"secondary.rate":2})
        .unwrap();
    assert_eq!(document::present_paths(&open, "amount"), ["primary.rate"]);
    let answer = plan
        .evaluate("2026", "2026", data! {"primary.rate":0,"secondary.rate":2})
        .unwrap();
    assert_eq!(answer["amount"], 20);
    let trace = answer["amount"].explain();
    let failure = trace.iter().find(|step| step.op == "violate").unwrap();
    assert_eq!(failure.violations()[0].path, "primary.validated_rate");
    assert_eq!(
        failure.violations()[0].message.as_deref(),
        Some("Invalid exchange rate")
    );
    let valid = plan
        .evaluate("2026", "2026", data! {"primary.rate":3})
        .unwrap();
    assert_eq!(valid["amount"], 30);
    assert!(valid["amount"]
        .explain()
        .iter()
        .all(|step| step.instance() != "secondary"));
}

#[test]
fn veto_classifies_values_and_list_failures_in_both_polarities() {
    let source = r#"spec catalog_item
data code: text

spec catalog
uses catalog_item
data stock: catalog_item list
  -> key code
  -> with code: "tea"
data discontinued: catalog_item list
rule retained: stock -> first
rule absent: stock -> find "coffee"
rule empty: discontinued -> first"#;
    for (operand, failed) in [
        ("0", false),
        ("false", false),
        (r#""""#, false),
        ("discontinued", false),
        ("retained", false),
        ("absent", true),
        ("empty", true),
    ] {
        let code = format!(
            "{source}\nrule failed: {operand} is veto\nrule succeeded: {operand} is not veto"
        );
        let answer = document::evaluate(&code, "catalog");
        assert!(
            matches!(answer["failed"].value(),Some(Value::Boolean(value)) if value==failed),
            "{operand}"
        );
        assert!(
            matches!(answer["succeeded"].value(),Some(Value::Boolean(value)) if value!=failed),
            "{operand}"
        );
    }
}

#[test]
fn veto_inspects_a_runtime_precision_failure() {
    // At half of the 28th decimal unit the cubic correction brings
    // sin(angle) closer to the rounding boundary than its enclosure can resolve.
    let engine = document::load_ok(
        r#"spec bearings
data denominator: number
rule half_step: 1 / denominator / 10 ^ 28
rule angle: half_step + half_step ^ 3 / 6
rule offset: sin(angle)
rule failed: offset is veto
rule succeeded: offset is not veto"#,
    );
    let answer = engine
        .evaluate(
            "bearings",
            "2026",
            "2026",
            lemma_engine::data! {"denominator":2},
        )
        .unwrap();
    assert_eq!(
        answer["offset"].violations()[0].requirement,
        Requirement::PrecisionEnough
    );
    assert_eq!(answer["failed"].format(), Some("true"));
    assert_eq!(answer["succeeded"].format(), Some("false"));
}

#[test]
fn a_shared_global_preserves_distinct_missing_and_final_causes() {
    let engine = document::load_ok(
        r#"global spec rates
data base: number
data fuel: number
rule base_factor: 1 / base
rule fuel_factor: 1 / fuel
rule total: base_factor + fuel_factor

spec quote
uses rates
rule price: rates.total

spec dispatch
uses primary: quote
uses backup: quote
rule price: primary.price
rule failed: primary.price is veto
rule succeeded: backup.price is not veto
rule recovered: primary.price unless failed then backup.price"#,
    );
    let open = engine
        .evaluate("dispatch", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(
        document::present_paths(&open, "price"),
        ["rates.base", "rates.fuel"]
    );
    for rule in ["failed", "succeeded", "recovered"] {
        assert_eq!(open[rule].violations(), open["price"].violations());
    }
    let final_answer = engine
        .evaluate(
            "dispatch",
            "2026",
            "2026",
            lemma_engine::data! {"rates.base":0,"rates.fuel":0},
        )
        .unwrap();
    let causes = final_answer["price"].violations();
    assert_eq!(causes.len(), 2);
    assert!(causes
        .iter()
        .all(|v| v.requirement == Requirement::DivisorNotZero));
    assert_eq!(final_answer["failed"].format(), Some("true"));
    assert_eq!(final_answer["succeeded"].format(), Some("false"));
    assert_eq!(causes[0].path, "primary.rates.base_factor");
    assert_eq!(causes[1].path, "primary.rates.fuel_factor");
    let replacement = final_answer["recovered"].violations();
    assert_eq!(replacement.len(), 2);
    assert_eq!(replacement[0].path, "backup.rates.base_factor");
    assert_eq!(replacement[1].path, "backup.rates.fuel_factor");
    assert!(replacement
        .iter()
        .all(|v| v.requirement == Requirement::DivisorNotZero));
}

#[test]
fn veto_forms_round_trip_without_changing_polarity() {
    use lemma_engine::{formatting::format_source, parsing::source::SourceType};
    let source = r#"spec order
data quantity: 2
rule price: 18 unless quantity > 1 then veto "Limit exceeded"
rule failed: price is veto
rule succeeded: price is not veto
rule reversed: veto is price
rule negated: not veto is price
rule compound: (price * quantity) is veto"#;
    let formatted = format_source(source, SourceType::Volatile).unwrap();
    assert_eq!(
        format_source(&formatted, SourceType::Volatile).unwrap(),
        formatted
    );
    for code in [source, &formatted] {
        let answer = document::evaluate(code, "order");
        for name in ["failed", "reversed", "compound"] {
            assert_eq!(answer[name].format(), Some("true"), "{name}");
        }
        for name in ["succeeded", "negated"] {
            assert_eq!(answer[name].format(), Some("false"), "{name}");
        }
    }
}

#[test]
fn veto_does_not_convert_planning_errors_to_values() {
    document::expect_plan_error(
        r#"spec order
rule rejected: (1 > "pending") is veto"#,
        "Cannot compare number and text.",
    );
    document::planning_cycle(
        "spec order\nrule blocked: rejected is veto\nrule rejected: blocked is not veto",
    );
    document::expect_plan_error(
        r#"spec carrier 2024-01-01
data zone: text
rule price: 18

spec carrier 2026-01-01
rule price: 25

spec delivery
data shipped_at: date
uses chosen: carrier
  -> effective shipped_at
  -> with zone: "north"
rule rejected: chosen.price is veto"#,
        "unknown input zone on carrier effective 2026-01-01",
    );
    let source = "spec delivery\nuses primary: @shipping/freight carrier\nrule rejected: primary.price is veto";
    let mut engine = lemma_engine::Engine::new();
    engine.load(source).unwrap();
    let Err(lemma_engine::Error::MissingRepository {
        repository, name, ..
    }) = engine.plan("delivery")
    else {
        panic!("expected a missing provider repository")
    };
    assert_eq!(repository, "@shipping/freight");
    assert_eq!(name, "carrier");
}

#[test]
fn portable_veto_inspection_rejects_a_cyclic_operand_at_admission() {
    use lemma_engine::{
        compile,
        runtime::{CodecError, ExecutionPlan, Input, LoadError, ResultValue},
        ResourceLimits, Selection,
    };
    let bytes = compile(
        "delivery.lemma",
        "spec delivery\ndata distance: 0\nrule blocked: (1 / distance) is veto",
        Selection {
            repository: None,
            name: "delivery",
            instant: 0,
        },
        &ResourceLimits::representation(),
    )
    .unwrap()
    .into_bytes()
    .unwrap();
    let plan = ExecutionPlan::from_bytes(&bytes, bytes.len()).unwrap();
    let mut answer = plan.evaluate(Input::default()).unwrap();
    assert!(matches!(
        answer.get("blocked").unwrap(),
        Some(ResultValue::Value(Value::Boolean(true)))
    ));
    let mut doc: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    let expressions = doc["expressions"].as_array_mut().unwrap();
    let index = expressions
        .iter()
        .position(|node| node.get("IsVeto").is_some())
        .unwrap();
    expressions[index]["IsVeto"] = index.into();
    let invalid = serde_json::to_vec(&doc).unwrap();
    assert!(
        matches!(ExecutionPlan::from_bytes(&invalid,invalid.len()),Err(CodecError::Admission(LoadError::Expression(i))) if i==index)
    );
}

#[test]
fn an_imported_standalone_veto_gets_the_type_of_the_primary_branch() {
    let source = r#"spec carrier
rule price: veto "No service"

spec delivery
uses backup: carrier
data suspended: boolean
rule price: 18 unless suspended then veto "Route suspended"
rule charge: price unless price is veto then backup.price"#;
    let mut engine = lemma_engine::Engine::new();
    engine.load(source).unwrap();
    let plan = engine.plan("delivery").unwrap();
    let open = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(document::present_paths(&open, "charge"), ["suspended"]);
    let active = plan
        .evaluate("2026", "2026", lemma_engine::data! {"suspended":false})
        .unwrap();
    assert_eq!(active["charge"], 18);
    let rejected = plan
        .evaluate("2026", "2026", lemma_engine::data! {"suspended":true})
        .unwrap();
    let failures = rejected["charge"].violations();
    assert_eq!(failures.len(), 1);
    assert_eq!(failures[0].path, "backup.price");
    assert_eq!(failures[0].message.as_deref(), Some("No service"));
}

#[test]
fn shared_recovery_witness_does_not_depend_on_declaration_order() {
    let source = r#"spec carrier
rule price: veto "Unavailable"

spec quote
uses primary: carrier
uses backup: carrier"#;
    let rate = "rule shipping: primary.price unless primary.price is veto then backup.price";
    let backup = "rule alternate: backup.price unless backup.price is veto then 9";
    for (first, second) in [(rate, backup), (backup, rate)] {
        let mut engine = lemma_engine::Engine::new();
        engine
            .load(&format!("{source}\n{first}\n{second}"))
            .unwrap();
        let response = engine
            .evaluate("quote", "2026", "2026", lemma_engine::data! {})
            .unwrap();
        assert_eq!(response["alternate"], 9);
        assert_eq!(response["shipping"].violations()[0].path, "backup.price");
    }
}
