//! A deferred `with` binding whose target is plan data that references a rule of the
//! same plan: a cycle through that reference is a planning error.

use indexmap::IndexMap;
use lemma::{DateTimeValue, Engine};

fn load_and_evaluate(code: &str, spec: &str) -> Result<String, String> {
    let mut engine = Engine::new();
    if let Err(errors) = engine.load([(lemma::SourceType::Volatile, code.to_string())]) {
        return Err(errors
            .iter()
            .map(|e| e.to_string())
            .collect::<Vec<_>>()
            .join("\n"));
    }
    let response = engine
        .evaluate(
            None,
            spec,
            Some(&DateTimeValue::now()),
            IndexMap::new(),
            None,
            false,
        )
        .expect("evaluate");
    Ok(format!("{:?}", response.results))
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
        Ok(results) => panic!("cycle r -> i.total -> x -> m.y -> r was planned: {results}"),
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
        Ok(results) => panic!("row cycle r -> i.total -> x -> m.y -> r was planned: {results}"),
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
    assert!(results.contains("5"), "r must be 5, got: {results}");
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
        Ok(results) => panic!("cycle r -> lines.1.t -> v -> m.y -> r was planned: {results}"),
    }
}
