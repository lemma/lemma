#![cfg(feature = "compiler")]

//! External row types name a local import. A uses target names the spec.

use lemma_engine::{data, Engine, Error, Plan};
fn load(code: &str) -> Result<Plan, Error> {
    let mut engine = Engine::new();
    engine.load(("local_names.lemma", code))?;
    engine.plan("team")
}

#[test]
fn list_element_names_the_row_spec_through_its_local_name() {
    let engine = load(
        r#"
spec employee
data salary: number

spec team
uses e: employee
data staff: e list
  -> add salary: 10
  -> add salary: 20
rule headcount: staff -> count
"#,
    )
    .expect("`e` is the local name of `employee`");
    assert_eq!(
        engine.evaluate("2026", "2026", data! {}).expect("team")["headcount"],
        2
    );
}

#[test]
fn reject_list_element_naming_a_spec_independently_of_an_alias() {
    let result = load(
        r#"
spec employee
data salary: number

spec team
uses e: employee
data staff: employee list
  -> add salary: 10
"#,
    );
    assert!(
        matches!(result, Err(Error::Source { message, .. }) if message == "Unknown list element employee. Declare uses employee or use its local import name.")
    );
}

#[test]
fn reject_list_element_naming_a_spec_without_a_separate_import() {
    let result = load(
        r#"
spec employee
data salary: number

spec team
data staff: employee list
  -> add salary: 10
"#,
    );
    assert!(
        matches!(result, Err(Error::Source { message, .. }) if message == "Unknown list element employee. Declare uses employee or use its local import name.")
    );
}

#[test]
fn uses_alias_named_like_an_imported_spec_resolves_its_own_target() {
    let mut engine = Engine::new();
    engine
        .load((
            "alias_names.lemma",
            r#"
spec c
rule r: 3

spec b
rule r: 2

spec app
uses a: b
uses b: c
rule from_a: a.r
rule from_b: b.r
"#,
        ))
        .expect("`a` is spec `b`, `b` is spec `c`");

    let response = engine
        .evaluate("app", "2026", "2026", data! {})
        .expect("app evaluates");
    assert_eq!(response["from_a"], 2);
    assert_eq!(response["from_b"], 3);
}

#[test]
fn typed_rule_lists_require_the_local_import_even_inside_a_projection() {
    for expression in [
        "employee list -> add salary: 10",
        "(employee list -> add salary: 10 -> first).salary",
    ] {
        let result = load(&format!("spec employee\ndata salary: number\nspec team\nuses e: employee\nrule staff: {expression}"));
        assert!(
            matches!(result, Err(Error::Source { message, .. }) if message == "Unknown list element employee. Declare uses employee or use its local import name.")
        );
    }
}

#[test]
fn repository_row_imports_use_the_local_name_and_selected_version() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "repo myrepo
spec van
data payload: number
rule cost: 95 * payload
spec van 2027
data payload: number
rule cost: 100 * payload
repo dispatch
spec van
rule cost: 0
spec bus
data vehicles: van list
uses myrepo van
uses old: myrepo van 2026
rule fixed: old list -> add payload: 5
rule total: vehicles -> sum cost
rule frozen: fixed -> sum cost",
    )?;
    let plan = engine.plan(("dispatch", "bus"))?;
    for (date, total) in [("2026", 475), ("2027", 500)] {
        let answer = plan.evaluate(
            date,
            "2028",
            data! {"vehicles": [{"payload": 2}, {"payload": 3}]},
        )?;
        assert_eq!(answer["total"], total);
        assert_eq!(answer["frozen"], 475);
    }
    Ok(())
}

#[test]
fn the_same_name_in_another_repository_cannot_supply_a_row() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "repo carrier
spec van
data payload: number
spec bus
uses van
data vehicles: van list
repo dispatch
spec van
data payload: number
spec fleet
uses van
uses carrier bus -> with vehicles: van",
    )?;
    let result = engine.plan(("dispatch", "fleet"));
    assert!(
        matches!(result, Err(Error::Source { message, .. }) if message == "row type or key does not match the receiving list")
    );
    Ok(())
}

#[test]
fn row_bindings_only_demand_the_inputs_of_the_instances_read() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec van
data payload: number
rule cost: 95 * payload
spec bus
uses van
data vehicles: van list
rule total: vehicles -> sum cost
spec fleet
uses a: van -> with payload: 2
uses b: van
uses bus -> with vehicles: a, b
rule total: bus.total",
    )?;
    let plan = engine.plan("fleet")?;
    let answer = plan.evaluate("2026", "2026", data! {})?;
    let total = &answer["total"];
    assert_eq!(total.open().paths(), ["b.payload"]);
    // Either the named instance or the individual copy can supply the payload.
    assert!(total.required().unwrap().is_empty());
    let by_row = plan.evaluate("2026", "2026", data! {"bus.vehicles.2.payload": 3})?;
    assert_eq!(by_row["total"], 475);
    assert!(plan
        .evaluate("2026", "2026", data! {"bus.vehicles":[{"payload":5}]})
        .is_err());
    let answer = plan.evaluate("2026", "2026", data! {"b.payload":3})?;
    assert_eq!(answer["total"], 475);
    assert_eq!(
        answer["total"].explain().root().unwrap().format(),
        Some("475")
    );
    Ok(())
}
