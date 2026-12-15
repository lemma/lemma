//! A rule that yields stored rows (`items -> find wanted`) reads those rows' fields when
//! another rule reads a member of it. A field bound to that reader is a cycle: planning
//! must reject it, and a field bound elsewhere must evaluate.

use lemma::{DateTimeValue, Engine, EvaluateDataValue, SourceType};

fn load(code: &str) -> Result<Engine, String> {
    let mut engine = Engine::new();
    match engine.load([(SourceType::Volatile, code.to_string())]) {
        Ok(()) => Ok(engine),
        Err(errs) => Err(errs
            .iter()
            .map(|e| e.to_string())
            .collect::<Vec<_>>()
            .join("\n")),
    }
}

#[test]
fn member_of_a_found_row_bound_to_its_reader_is_a_cycle() {
    let msg = load(
        r#"
spec item
data code: text
data price: number

spec shop
uses item
data items: item list
  -> key code
  -> with code: "a", price: total
data wanted: text
rule selected: items -> find wanted
rule total: selected.price
"#,
    )
    .err()
    .expect("a cycle through a found row must fail planning");
    assert!(
        msg.contains("Circular dependency (rules: total)"),
        "got: {msg}"
    );
}

#[test]
fn member_of_a_found_row_bound_to_another_rule_evaluates() {
    let engine = load(
        r#"
spec item
data code: text
data price: number

spec shop
uses item
data items: item list
  -> key code
  -> with code: "a", price: base
data wanted: text
rule base: 4
rule selected: items -> find wanted
rule total: selected.price
"#,
    )
    .unwrap_or_else(|msg| panic!("planning rejected a valid spec: {msg}"));
    let data = [("wanted".to_string(), EvaluateDataValue::from("a"))]
        .into_iter()
        .collect();
    let response = engine
        .evaluate(None, "shop", Some(&DateTimeValue::now()), data, None, false)
        .expect("evaluate");
    let total = &response.results["total"];
    assert!(!total.vetoed, "total vetoed: {:?}", total.veto_reason);
    assert_eq!(total.result().expect("a value").to_string(), "4");
}
