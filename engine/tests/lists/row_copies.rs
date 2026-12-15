//! A row written in a data list is a copy of the instance it names, a row appended
//! inside a rule takes that instance's values.

use crate::lists::*;

const STAFF: &str = r#"
spec employee
data name: text
data salary: number
rule double: salary * 2

spec b
uses employee
uses ada: employee -> with name: "Ada"
data staff: employee list -> with ada
rule pay: staff -> sum salary
rule ada_pay: ada.salary
"#;
#[test]
fn spec_row_salary_is_data_of_the_row() {
    let engine = load_ok(STAFF);
    let response = evaluate(&engine, "b", Data::new());
    assert_eq!(present_paths(&response, "pay"), vec!["staff.1.salary"]);
    assert_eq!(present_paths(&response, "ada_pay"), vec!["ada.salary"]);
}

#[test]
fn spec_row_salary_does_not_fill_the_named_instance() {
    let engine = load_ok(STAFF);
    let response = evaluate(
        &engine,
        "b",
        data([("staff.1.salary", InputValue::Integer(100))]),
    );
    assert_eq!(value(&response, "pay"), "100");
    assert_eq!(present_paths(&response, "ada_pay"), vec!["ada.salary"]);
}

#[test]
fn named_instance_salary_does_not_fill_the_spec_row() {
    let engine = load_ok(STAFF);
    let response = evaluate(
        &engine,
        "b",
        data([("ada.salary", InputValue::Integer(100))]),
    );
    assert_eq!(value(&response, "ada_pay"), "100");
    assert_eq!(present_paths(&response, "pay"), vec!["staff.1.salary"]);
}

#[test]
fn spec_row_copied_binding_cannot_be_set() {
    let engine = load_ok(STAFF);
    let error = evaluate_err(
        &engine,
        "b",
        data([("staff.1.name", InputValue::Text("\"Linus\"".into()))]),
    );
    assert_eq!(&error.to_string(), "invalid request: Intake");
}

#[test]
fn a_dotted_key_can_fill_an_unassigned_request_row_field() {
    let engine = load_ok(STAFF);
    let answer = evaluate(
        &engine,
        "b",
        data([
            ("staff", InputValue::Rows(vec![Data::new()])),
            ("staff.1.salary", InputValue::Integer(100)),
        ]),
    );
    assert_eq!(answer["pay"], 100);
    assert_eq!(present_paths(&answer, "ada_pay"), ["ada.salary"]);
}
const ITEMS: &str = r#"
spec employee
data name: text
data salary: number

spec c
uses employee
uses kim: employee -> with name: "Kim"
data items: employee list
rule more_items: items -> with kim
rule total: more_items -> sum salary
"#;
#[test]
fn appended_instance_row_has_its_own_inputs() {
    let engine = load_ok(ITEMS);
    let response = evaluate(&engine, "c", Data::new());
    assert_eq!(
        present_paths(&response, "total"),
        vec!["more_items.1.salary"]
    );
    let response = evaluate(
        &engine,
        "c",
        data([
            ("kim.salary", InputValue::Integer(20)),
            ("more_items.1.salary", InputValue::Integer(100)),
        ]),
    );
    assert_eq!(value(&response, "total"), "100");
}

#[test]
fn appended_instance_binding_cannot_be_set() {
    let engine = load_ok(ITEMS);
    let error = evaluate_err(
        &engine,
        "c",
        data([("kim.name", InputValue::Text("\"Linus\"".into()))]),
    );
    assert_eq!(error.to_string(), "invalid request: Intake");
}
