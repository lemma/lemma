//! Evaluation data for an instance is the rows' too that are filled from it, unless a
//! row says otherwise. What nothing provides is asked of the instance.

use crate::lists::{assert_sealed, evaluate, evaluate_err, load_ok, value};
use lemma_engine::data;

/// `payroll` puts rows in `staff`; `probe` fills it with `ada` and uses it.
const STAFF_FROM_OUTSIDE: &str = r#"
spec employee
data salary: number

spec payroll
uses employee
data staff: employee list
rule total: staff -> sum salary

spec probe
uses employee
uses ada: employee
uses p: payroll
  -> with staff: ada, ada
rule uitkomst: p.total
"#;

#[test]
fn rows_a_binding_puts_in_a_list_ask_their_instance() {
    let engine = load_ok(STAFF_FROM_OUTSIDE);
    let response = evaluate(&engine, "probe", data! {});
    assert_eq!(response["uitkomst"].open().paths(), vec!["ada.salary"]);
    let response = evaluate(&engine, "probe", data! {"ada.salary": "5"});
    assert_eq!(value(&response, "uitkomst"), "10");
}

#[test]
fn each_row_of_a_repeated_instance_takes_its_own_value() {
    let engine = load_ok(STAFF_FROM_OUTSIDE);
    let supplied = data! {"ada.salary": "5", "p.staff.2.salary": "7"};
    let response = evaluate(&engine, "probe", supplied);
    assert_eq!(value(&response, "uitkomst"), "12");
}

/// `template` holds `a` in a list it declares.
const HELD: &str = r#"
spec stap
data bedrag: number
data extra: number
  -> default 0
rule kosten: bedrag + extra

spec template
uses stap
uses a: stap
data stappen: stap list
  -> add a
rule totaal: stappen -> sum stappen.kosten

spec probe
uses t: template
rule via_naam: t.a.kosten
rule uitkomst: t.totaal
"#;

#[test]
fn a_list_the_request_replaces_takes_nothing_from_the_instance() {
    let engine = load_ok(HELD);
    let rows = vec![data! {"bedrag": "9"}];
    let supplied = data! {"t.stappen": rows, "t.a.bedrag": "5"};
    let response = evaluate(&engine, "probe", supplied);
    assert_eq!(value(&response, "via_naam"), "5");
    assert_eq!(value(&response, "uitkomst"), "9");
}

#[test]
fn a_value_for_the_instance_skips_a_row_field_a_binding_fills() {
    let source = HELD.replace(
        "uses t: template\n",
        "uses t: template\n  -> with stappen.1.bedrag: 7\n",
    );
    let engine = load_ok(&source);
    let response = evaluate(&engine, "probe", data! {"t.a.bedrag": "5"});
    assert_eq!(value(&response, "via_naam"), "5");
    assert_eq!(value(&response, "uitkomst"), "7");
    let error = evaluate_err(&engine, "probe", data! {"t.stappen.1.bedrag": "9"});
    assert_sealed(&error, "t.stappen.1.bedrag");
}

#[test]
fn a_row_of_run_data_asks_the_instance_its_spec_fills_it_from() {
    let engine = load_ok(
        r#"
spec stap
data bedrag: number

spec groep
uses stap
uses a: stap
data stappen: stap list
  -> add a
rule totaal: stappen -> sum stappen.bedrag

spec probe
uses groep
data groepen: groep list
rule uitkomst: groepen -> sum groepen.totaal
"#,
    );
    let rows = vec![data! {}];
    let response = evaluate(&engine, "probe", data! {"groepen": rows});
    assert_eq!(
        response["uitkomst"].open().paths(),
        vec!["groepen.1.a.bedrag"]
    );
    let rows = vec![data! {"a.bedrag": "5"}];
    let response = evaluate(&engine, "probe", data! {"groepen": rows});
    assert_eq!(value(&response, "uitkomst"), "5");
}
