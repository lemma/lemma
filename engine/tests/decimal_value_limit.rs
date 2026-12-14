include!("support/unavailable.rs");

unavailable! { fixtures;
use indexmap::IndexMap;
use lemma::{DateTimeValue, Engine, SourceType};
}
use rust_decimal::Decimal;

fn magnitude_overflow_boundary_spec() -> String {
    let max_decimal = Decimal::MAX.normalize().to_string();
    format!(
        r#"
spec magnitude_overflow_boundary
data max_val: {max_decimal}
data two: 2
rule huge: max_val * two
rule safe: huge / two
"#
    )
}

unavailable! { fixtures;
fn rule_by_name<'response>(
    response: &'response lemma::Response,
    rule_name: &str,
) -> &'response lemma::RuleResult {
    response
        .results
        .values()
        .find(|result| result.rule.name == rule_name)
        .unwrap_or_else(|| panic!("rule '{rule_name}' must be in the response"))
}
}
unavailable! { "Veto status and formatted veto reasons";
#[test]
fn rule_vetoes_when_result_exceeds_decimal_value_limit() {
    let max_decimal = Decimal::MAX.normalize().to_string();
    let code = format!(
        r#"
spec decimal_limit
data max_val: {max_decimal}
data two: 2
rule over_limit: max_val * two
"#
    );

    let mut engine = Engine::new();
    engine
        .load([(SourceType::Volatile, &code.to_string())])
        .unwrap();

    let now = DateTimeValue::now();
    let response = engine
        .evaluate(
            None,
            "decimal_limit",
            Some(&now),
            IndexMap::new(),
            None,
            false,
        )
        .expect("evaluation must complete");

    let rule = response
        .results
        .get("over_limit")
        .expect("over_limit rule must be present");

    assert!(rule.vetoed);
    assert_eq!(
        rule.veto_reason.as_deref(),
        Some("The calculated result exceeds the decimal value limit.")
    );
}
}

#[test]
fn magnitude_overflow_intermediate_stored_exactly_explain_result_not_vetoed() {
    use lemma_engine::{data, Engine, Value};
    let mut engine = Engine::new();
    engine.load(&magnitude_overflow_boundary_spec()).unwrap();
    let answer = engine
        .evaluate("magnitude_overflow_boundary", "2026", data! {})
        .unwrap();
    let huge = &answer["huge"];
    let root = huge.explain().root().unwrap();
    assert!(matches!(root.value(), Some(Value::Number(_))));
    assert!(root.violations().is_empty());
    let message = "The calculated result exceeds the decimal value limit.";
    let causes = huge.violations();
    let [cause] = causes.as_slice() else {
        panic!("expected a decimal output limit violation")
    };
    assert_eq!(cause.message.as_deref(), Some(message));
    assert_eq!(serde_json::to_value(root).unwrap()["formatted"], message);
}

unavailable! { "Veto status and formatted veto reasons";
#[test]
fn magnitude_overflow_boundary_full_eval_huge_vetoes_safe_succeeds() {
    let mut engine = Engine::new();
    engine
        .load([(SourceType::Volatile, magnitude_overflow_boundary_spec())])
        .unwrap();

    let now = DateTimeValue::now();
    let response = engine
        .evaluate(
            None,
            "magnitude_overflow_boundary",
            Some(&now),
            IndexMap::new(),
            None,
            false,
        )
        .expect("evaluation must complete");

    let huge = response.results.get("huge").expect("huge");
    assert!(huge.vetoed);
    assert_eq!(
        huge.veto_reason.as_deref(),
        Some("The calculated result exceeds the decimal value limit.")
    );

    let safe = response.results.get("safe").expect("safe");
    assert!(
        !safe.vetoed,
        "safe must build RuleResultValue at response output even when huge exceeds magnitude limit"
    );
    assert_eq!(
        safe.result.as_ref().expect("rule result value").number,
        Some(Decimal::MAX.normalize())
    );
}
}

unavailable! { "Veto status and formatted veto reasons";
#[test]
fn magnitude_overflow_boundary_targeted_safe_succeeds() {
    let mut engine = Engine::new();
    engine
        .load([(SourceType::Volatile, magnitude_overflow_boundary_spec())])
        .unwrap();

    let now = DateTimeValue::now();
    let response = engine
        .evaluate(
            None,
            "magnitude_overflow_boundary",
            Some(&now),
            IndexMap::new(),
            Some(&["safe".to_string()]),
            false,
        )
        .expect("evaluation must complete");

    assert_eq!(response.results.len(), 1);
    let safe = response.results.get("safe").expect("safe");
    assert!(!safe.vetoed);
    assert_eq!(
        safe.result.as_ref().expect("rule result value").number,
        Some(Decimal::MAX.normalize())
    );
}
}
