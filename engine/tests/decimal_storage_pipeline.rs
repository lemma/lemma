//! Regression: stored rule results use Decimal in ValueKind and scalar JSON numbers.

include!("support/unavailable.rs");

unavailable! { fixtures;
use indexmap::IndexMap;
use lemma::DateTimeValue;
use lemma::{Engine, LiteralValue, ValueKind};
use rust_decimal::Decimal;
fn rule_number(resp: &lemma::Response, rule: &str) -> Decimal {
    let rr = resp
        .results
        .get(rule)
        .unwrap_or_else(|| panic!("rule '{rule}' not found"));
    if rr.vetoed {
        panic!(
            "rule '{rule}' vetoed: {}",
            rr.veto_reason.as_deref().unwrap_or("Vetoed")
        );
    }
    let lit = rr
        .explanation
        .as_ref()
        .expect("explanation")
        .result
        .literal_value()
        .expect("value");
    match &lit.value {
        ValueKind::Number(d) => lemma::ValueKind::Number(d.clone())
            .as_decimal_magnitude()
            .unwrap(),
        other => panic!("rule '{rule}' expected Number, got {:?}", other),
    }
}

}
#[path = "support/explain.rs"]
mod explain;
use lemma_engine::{data, Explanation, Value};
use rust_decimal::Decimal;

fn assert_json_number_scalar(root: &Explanation) {
    let json = serde_json::to_value(root).unwrap();
    assert_eq!(json["value"]["type"], "number");
    let number = &json["value"]["value"];
    assert!(
        number.is_string(),
        "stored number must be a JSON string, got {number}"
    );
    assert!(
        !number.is_array(),
        "stored number must not serialize as a pair"
    );
}

#[test]
fn exact_mul_stores_decimal() {
    let result = explain::evaluate(
        r#"
spec s
data x: 10
rule double: x * 2
"#,
        "s",
        "double",
        data! {},
        "2026",
    );
    assert!(result.violations().is_empty());
    let root = result.explain().root().unwrap();
    assert!(root.value().unwrap() == Decimal::from(20));
    assert_json_number_scalar(root);
}

#[test]
fn runtime_override_stores_decimal() {
    let result = explain::evaluate(
        r#"
spec s
data number_data: number
rule doubled: number_data * 2
"#,
        "s",
        "doubled",
        data! {"number_data":50},
        "2026",
    );
    assert!(result.violations().is_empty());
    let root = result.explain().root().unwrap();
    assert!(root.value().unwrap() == Decimal::from(100));
    assert_json_number_scalar(root);
}

unavailable! { "Decimal magnitudes in named display units";
#[test]
fn sqrt_exact_commits_decimal() {
    let code = r#"
spec s
rule root: sqrt 9
"#;
    let mut engine = Engine::new();
    engine
        .load([(lemma::SourceType::Volatile, code.to_string())])
        .expect("load");
    let now = DateTimeValue::now();
    let resp = engine
        .evaluate(None, "s", Some(&now), IndexMap::new(), None, true)
        .expect("evaluate");
    assert_eq!(rule_number(&resp, "root"), Decimal::from(3));
}
}

#[test]
fn sqrt_irrational_stays_decimal() {
    let result = explain::evaluate(
        r#"
spec s
rule root: sqrt 2
"#,
        "s",
        "root",
        data! {},
        "2026",
    );
    assert!(result.violations().is_empty());
    let root = result.explain().root().unwrap();
    assert!(matches!(root.value(), Some(Value::Number(_))));
    let decimal = Decimal::from_str_exact(root.format().unwrap()).unwrap();
    assert!(decimal > Decimal::ONE);
    assert!(decimal < Decimal::from(2));
    assert_json_number_scalar(root);
}

#[test]
fn sin_no_rational_relift() {
    let result = explain::evaluate(
        r#"
spec s
rule s: sin 1
"#,
        "s",
        "s",
        data! {},
        "2026",
    );
    assert!(result.violations().is_empty());
    let root = result.explain().root().unwrap();
    assert!(matches!(root.value(), Some(Value::Number(_))));
    assert_json_number_scalar(root);
}

#[test]
fn measure_result_magnitude_decimal() {
    let result = explain::evaluate(
        r#"
spec s
data money: measure
    -> unit eur: 1
    -> unit usd: 0.84
data amount: 100 usd
rule converted: amount as eur
"#,
        "s",
        "converted",
        data! {},
        "2026",
    );
    assert!(result.violations().is_empty());
    let root = result.explain().root().unwrap();
    let Some(Value::Amount(magnitude, _)) = root.value() else {
        panic!("expected measure")
    };
    assert!(Value::Number(magnitude) == Decimal::from(84));
    assert!(Value::Number(result.amount_in("eur").unwrap()) == Decimal::from(84));
    let json = serde_json::to_value(root).unwrap();
    assert_eq!(json["value"]["type"], "amount");
    let magnitude = &json["value"]["value"][0];
    assert!(magnitude.is_object());
    assert_eq!(magnitude["numerator"], "84");
    assert_eq!(magnitude["denominator"], "1");
}
