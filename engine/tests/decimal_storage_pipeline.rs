#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
#[path = "support/explain.rs"]
mod explain;
use lemma_engine::{data, Explanation, Value};
use rust_decimal::Decimal;

fn assert_json_number(root: &Explanation, numerator: &str, denominator: &str) {
    let json = serde_json::to_value(root).unwrap();
    assert_eq!(
        json["value"],
        serde_json::json!({"type":"number", "value":{"negative":false,"numerator":numerator,"denominator":denominator}})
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
    assert_json_number(root, "20", "1");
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
    assert_json_number(root, "100", "1");
}

#[test]
fn sqrt_exact_commits_decimal() {
    let a = document::load_ok(
        r#"
spec s
rule root: sqrt 9
"#,
    )
    .evaluate("s", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    let root = a["root"].explain().root().unwrap();
    assert!(root.value().unwrap() == Decimal::from(3));
    assert_json_number(root, "3", "1");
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
    assert_json_number(
        root,
        "7071067811865475244008443621",
        "5000000000000000000000000000",
    );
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
    assert_json_number(
        root,
        "525919365504935316657813951",
        "625000000000000000000000000",
    );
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
