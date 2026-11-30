//! A `uses -> with` on an instance reaches every list row filled from it, and one on
//! the `uses` a list names reaches every row of that list.

use crate::lists::{
    assert_contains, data, evaluate, list, lit, load_err, load_ok, map, missing_data, value,
};

/// `template` holds the instance `a` in a list; `probe` uses it with `binding`.
fn held_in_a_list(binding: &str) -> String {
    format!(
        "
spec stap
data bedrag: number
rule kosten: bedrag

spec template
uses stap
uses a: stap
data stappen: stap list
  -> with a
rule totaal: stappen -> sum stappen.kosten

spec probe
uses t: template{binding}
data bedrag: number
rule uitkomst: t.totaal
"
    )
}

#[test]
fn a_binding_on_an_instance_leaves_its_list_replaceable() {
    let engine = load_ok(&held_in_a_list("\n  -> with a.bedrag: 5"));
    assert_eq!(
        value(&evaluate(&engine, "probe", data(&[])), "uitkomst"),
        "5"
    );
    let rows = list(vec![map(&[("bedrag", lit("9"))])]);
    let response = evaluate(&engine, "probe", data(&[("t.stappen", rows)]));
    assert_eq!(value(&response, "uitkomst"), "9");
}

#[test]
fn show_keeps_listing_a_list_whose_rows_took_a_binding() {
    let engine = load_ok(&held_in_a_list("\n  -> with a.bedrag: 5"));
    let show = engine.show(None, "probe", None).expect("show probe");
    assert!(
        show.data.contains_key("t.stappen"),
        "the request can replace the list: {:?}",
        show.data.keys()
    );
}

#[test]
fn a_reference_bound_on_an_instance_is_read_by_its_row() {
    let engine = load_ok(&held_in_a_list("\n  -> with a.bedrag: bedrag"));
    let response = evaluate(&engine, "probe", data(&[]));
    assert_eq!(missing_data(&response, "uitkomst"), vec!["bedrag"]);
    let response = evaluate(&engine, "probe", data(&[("bedrag", lit("5"))]));
    assert_eq!(value(&response, "uitkomst"), "5");
}

#[test]
fn a_list_the_request_cannot_see_keeps_its_rows_when_another_is_bound_over_it() {
    let source = held_in_a_list("\n  -> with stappen: b, a.bedrag: 5").replace(
        "spec probe\n",
        "spec probe\nuses stap\nuses b: stap\n  -> with bedrag: 2\n",
    );
    let response = evaluate(&load_ok(&source), "probe", data(&[]));
    assert_eq!(value(&response, "uitkomst"), "2");
}

#[test]
fn binding_a_rule_over_the_rows_to_their_instance_is_planning_error() {
    let source = held_in_a_list("\n  -> with a.bedrag: eigen")
        .replace("rule uitkomst", "rule eigen: t.totaal\nrule uitkomst");
    assert_contains(&load_err(&source), "ircular");
}

#[test]
fn binding_a_rule_over_the_rows_to_the_uses_their_list_names_is_planning_error() {
    let source = held_in_a_list("\n  -> with stap.bedrag: eigen")
        .replace("  -> with a\n", "")
        .replace("rule uitkomst", "rule eigen: t.totaal\nrule uitkomst");
    assert_contains(&load_err(&source), "ircular");
}

#[test]
fn run_data_rows_take_a_reference_bound_on_the_uses_their_list_names() {
    let source = held_in_a_list("\n  -> with stap.bedrag: bedrag").replace("  -> with a\n", "");
    let engine = load_ok(&source);
    let rows = list(vec![map(&[]), map(&[])]);
    let response = evaluate(
        &engine,
        "probe",
        data(&[("t.stappen", rows), ("bedrag", lit("5"))]),
    );
    assert_eq!(value(&response, "uitkomst"), "10");
}

#[test]
fn binding_a_key_field_on_the_uses_a_keyed_list_names_is_planning_error() {
    let error = load_err(
        r#"
spec artikel
data code: text
data prijs: number

spec winkel
uses artikel
data artikelen: artikel list
  -> key code

spec probe
uses w: winkel
  -> with artikel.code: "C"
rule aantal: w.artikelen -> count
"#,
    );
    assert_contains(&error, "rows of a list differ in their key");
}
