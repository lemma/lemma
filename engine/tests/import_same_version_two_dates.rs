#![cfg(feature = "compiler")]

//! Each route into mid resolves its own applicable leaf units, independently of declaration order.

use lemma_engine::{data, Engine, InputValue, Value};

#[test]
fn version_reached_at_two_instants_resolves_route_specific_units() {
    for routes in [
        "uses early: mid 2025-03-01\nuses late: mid",
        "uses late: mid\nuses early: mid 2025-03-01",
    ] {
        let code = format!(
            r#"
spec leaf 2025-01-01
data amount: measure
  -> unit eur: 1

spec leaf 2026-01-01
data amount: measure
  -> unit eur: 1
  -> unit usd: 2

spec mid 2025-01-01
uses j: leaf
data price: j.amount

spec app 2026-06-01
{routes}
rule r: late.price
"#
        );
        let mut engine = Engine::new();
        engine
            .load(("same_version_two_dates.lemma", code.as_str()))
            .unwrap();
        let plan = engine.plan("app").unwrap();
        let answer=plan.evaluate("2026-06-01", "2026-06-01", data!{"late.price": InputValue::Amount(3.into(),"usd".into()),"early.price": InputValue::Amount(3.into(),"eur".into())}).unwrap();
        assert!(
            Value::Number(answer["r"].amount_in("eur").unwrap()) == rust_decimal::Decimal::from(6)
        );
        assert!(
            Value::Number(answer.get("early.price").unwrap().amount_in("eur").unwrap())
                == rust_decimal::Decimal::from(3)
        );
        let err = plan
            .evaluate(
                "2026-06-01",
                "2026-06-01",
                data! {"early.price":InputValue::Amount(3.into(),"usd".into())},
            )
            .err()
            .expect("early leaf has no usd");
        assert_eq!(
            err.to_string(),
            "Invalid input at early.price: unknown or ambiguous unit."
        );
    }
}
