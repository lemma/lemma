#![cfg(feature = "compiler")]

//! A deferred `with` binding whose target is plan data that references a rule of the
//! same plan: a cycle through that reference is a planning error.

use lemma_engine::{data, Answer, Engine};

fn load_and_evaluate(code: &str, spec: &str) -> Result<Answer, String> {
    let mut engine = Engine::new();
    let plan = engine
        .load(code)
        .and_then(|()| engine.plan(spec, "2026"))
        .map_err(|e| e.to_string())?;
    Ok(plan.evaluate(data! {}).expect("evaluate"))
}

#[test]
fn cycle_through_deferred_binding_to_reference_data_of_a_rule_is_rejected() {
    let code = r#"
spec mid
data y: number
rule z: y

spec inner
data x: number
rule total: x

spec outer
rule r: i.total + 1
uses m: mid
  -> with y: r
uses i: inner
  -> with x: m.y
"#;
    match load_and_evaluate(code, "outer") {
        Err(joined) => {
            eprintln!("LOAD ERROR: {joined}");
            assert!(
                joined.contains("Circular dependency"),
                "expected circular dependency, got: {joined}"
            )
        }
        Ok(_) => panic!("cycle r -> i.total -> x -> m.y -> r was planned"),
    }
}

#[test]
fn cycle_through_reference_data_in_a_list_row_is_rejected() {
    let code = r#"
spec mid
data y: number
rule z: y

spec inner
data x: number
rule total: x

spec line
rule r: i.total + 1
uses m: mid
  -> with y: r
uses i: inner
  -> with x: m.y

spec order
uses line
data lines: line list
rule first_r: (lines -> first).r
"#;
    match load_and_evaluate(code, "order") {
        Err(joined) => {
            eprintln!("LOAD ERROR: {joined}");
            assert!(
                joined.contains("Circular dependency"),
                "expected circular dependency, got: {joined}"
            )
        }
        Ok(_) => panic!("row cycle r -> i.total -> x -> m.y -> r was planned"),
    }
}

#[test]
fn deferred_binding_to_reference_data_of_a_rule_evaluates() {
    let code = r#"
spec mid
data y: number
rule z: y

spec inner
data x: number
rule total: x

spec outer
rule base: 4
uses m: mid
  -> with y: base
uses i: inner
  -> with x: m.y
rule r: i.total + 1
"#;
    let results = load_and_evaluate(code, "outer").expect("valid spec loads");
    assert_eq!(results["r"], 5);
}

#[test]
fn cycle_from_consumer_rule_through_row_deferred_binding_to_reference_data_is_rejected() {
    let code = r#"
spec mid
data y: number
rule z: y

spec inner
data x: number
rule total: x

spec line
data v: number
uses i: inner
  -> with x: v
rule t: i.total

spec order
rule r: (lines -> first).t + 1
uses m: mid
  -> with y: r
uses line
data lines: line list
  -> with v: m.y
"#;
    match load_and_evaluate(code, "order") {
        Err(joined) => {
            eprintln!("LOAD ERROR: {joined}");
            assert!(
                joined.contains("Circular dependency"),
                "expected circular dependency, got: {joined}"
            )
        }
        Ok(_) => panic!("cycle r -> lines.1.t -> v -> m.y -> r was planned"),
    }
}
