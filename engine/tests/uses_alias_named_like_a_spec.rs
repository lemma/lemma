//! Inside a spec only the local names of its `uses` lines exist. `uses a: b` names
//! spec `b` as its target, even when another line `uses b: c` gives the local name `b`
//! to spec `c`. Everywhere else in the spec (list elements, member reads) a name is a
//! local name.

use lemma_engine::{data, Engine, Error, Plan};
fn load(code: &str) -> Result<Plan, Error> {
    let mut engine = Engine::new();
    engine.load(("local_names.lemma", code))?;
    engine.plan("team", "2026")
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
  -> with salary: 10
  -> with salary: 20
rule headcount: staff -> count
"#,
    )
    .expect("`e` is the local name of `employee`");
    assert_eq!(engine.evaluate(data! {}).expect("team")["headcount"], 2);
}

#[test]
fn list_element_naming_a_spec_without_a_local_name_is_rejected() {
    load(
        r#"
spec employee
data salary: number

spec team
uses e: employee
data staff: employee list
  -> with salary: 10
"#,
    )
    .err()
    .expect("`employee` is no name inside `team`; only `e` is");
}

#[test]
fn list_element_naming_a_spec_that_is_not_imported_is_rejected() {
    load(
        r#"
spec employee
data salary: number

spec team
data staff: employee list
  -> with salary: 10
"#,
    )
    .err()
    .expect("`team` has no `uses` line for `employee`");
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
        .evaluate("app", "2026", data! {})
        .expect("app evaluates");
    assert_eq!(response["from_a"], 2);
    assert_eq!(response["from_b"], 3);
}
