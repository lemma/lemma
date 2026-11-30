//! `-> with <list>.<row>.<field>` fills a field of one row a spec writes. The field is
//! sealed, and so is the list that holds the filled value.

use crate::lists::{
    assert_contains, data, evaluate, evaluate_err, list, lit, load_err, load_ok, map, missing_data,
    value,
};
use lemma::SourceType;

/// `template` writes two rows of `stap` in `stappen`; `probe` uses it with `binding`.
fn written_rows(binding: &str) -> String {
    format!(
        "
spec deel
data toeslag: number
  -> with 0

spec stap
uses deel
data naam: text
data bedrag: number
rule kosten: bedrag + deel.toeslag

spec template
uses stap
data stappen: stap list
  -> with naam: \"zagen\"
  -> with naam: \"boren\"
rule totaal: stappen -> sum stappen.kosten

spec probe
uses t: template{binding}
data bedrag: number
rule uitkomst: t.totaal
"
    )
}

const NO_BINDING: &str = "";
const FILLS_ROW_TWO: &str = "\n  -> with stappen.2.bedrag: 7";

fn assert_sealed(source: &str, supplied: &[(&str, lemma::EvaluateDataValue)], key: &str) {
    let error = evaluate_err(&load_ok(source), "probe", data(supplied));
    assert_contains(
        &error.to_string(),
        &format!("data '{key}' is sealed by `uses -> with` and cannot be supplied at evaluate"),
    );
}

#[test]
fn row_path_fills_that_row_alone() {
    let engine = load_ok(&written_rows(FILLS_ROW_TWO));
    let response = evaluate(&engine, "probe", data(&[]));
    assert_eq!(
        missing_data(&response, "uitkomst"),
        vec!["t.stappen.1.bedrag"]
    );
    let supplied = data(&[("t.stappen.1.bedrag", lit("5"))]);
    assert_eq!(
        value(&evaluate(&engine, "probe", supplied), "uitkomst"),
        "12"
    );
}

#[test]
fn request_cannot_supply_a_row_field_a_path_fills() {
    let key = "t.stappen.2.bedrag";
    assert_sealed(&written_rows(FILLS_ROW_TWO), &[(key, lit("9"))], key);
}

#[test]
fn request_cannot_replace_a_list_holding_a_filled_value() {
    let rows = list(vec![map(&[("bedrag", lit("9"))])]);
    assert_sealed(
        &written_rows(FILLS_ROW_TWO),
        &[("t.stappen", rows)],
        "t.stappen",
    );
}

#[test]
fn request_replaces_a_declared_list_nothing_fills() {
    let engine = load_ok(&written_rows(NO_BINDING));
    let rows = list(vec![map(&[
        ("naam", lit("\"lakken\"")),
        ("bedrag", lit("9")),
    ])]);
    let response = evaluate(&engine, "probe", data(&[("t.stappen", rows)]));
    assert_eq!(value(&response, "uitkomst"), "9");
}

#[test]
fn row_path_takes_a_reference() {
    let binding = "\n  -> with stappen.1.bedrag: bedrag, stappen.2.bedrag: 7";
    let engine = load_ok(&written_rows(binding));
    let response = evaluate(&engine, "probe", data(&[]));
    assert_eq!(missing_data(&response, "uitkomst"), vec!["bedrag"]);
    let supplied = data(&[("bedrag", lit("5"))]);
    assert_eq!(
        value(&evaluate(&engine, "probe", supplied), "uitkomst"),
        "12"
    );
}

#[test]
fn row_path_steps_through_a_uses_of_the_row() {
    let binding = "\n  -> with stappen.1.bedrag: 5, stappen.2.bedrag: 7, stappen.2.deel.toeslag: 1";
    let response = evaluate(&load_ok(&written_rows(binding)), "probe", data(&[]));
    assert_eq!(value(&response, "uitkomst"), "13");
}

#[test]
fn row_path_steps_into_rows_of_a_row() {
    let engine = load_ok(
        r#"
spec blad
data naam: text
data q: number

spec knoop
uses blad
data naam: text
data bladen: blad list
  -> with naam: "zaag", q: 1
  -> with naam: "boor"
rule som: bladen -> sum bladen.q

spec boom
uses knoop
data knopen: knoop list
  -> with naam: "stam"
rule som: knopen -> sum knopen.som

spec probe
uses b: boom
  -> with knopen.1.bladen.2.q: 4
rule uitkomst: b.som
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "probe", data(&[])), "uitkomst"),
        "5"
    );
}

#[test]
fn row_path_filling_a_key_field_sets_the_row_key() {
    let engine = load_ok(
        r#"
spec artikel
data code: text
  -> with "A"
data prijs: number

spec winkel
uses artikel
data artikelen: artikel list
  -> key code
  -> with prijs: 5

spec probe
uses w: winkel
  -> with artikelen.1.code: "C"
rule prijs_c: (w.artikelen -> find "C").prijs
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "probe", data(&[])), "prijs_c"),
        "5"
    );
}

#[test]
fn row_path_that_duplicates_a_row_key_is_planning_error() {
    let error = load_err(
        r#"
spec artikel
data code: text
  -> with "A"
data prijs: number

spec winkel
uses artikel
data artikelen: artikel list
  -> key code
  -> with prijs: 5
  -> with code: "B", prijs: 7

spec probe
uses w: winkel
  -> with artikelen.1.code: "B"
rule aantal: w.artikelen -> count
"#,
    );
    assert_contains(&error, "Duplicate key");
}

#[test]
fn row_path_over_a_value_the_row_writes_is_planning_error() {
    let error = load_err(&written_rows("\n  -> with stappen.2.naam: \"lakken\""));
    assert_contains(&error, "'t.stappen.2.naam' is already filled");
}

#[test]
fn row_path_over_a_value_the_list_dictates_is_planning_error() {
    let source = written_rows(FILLS_ROW_TWO).replace(
        "uses stap\ndata stappen",
        "uses stap\n  -> with bedrag: 3\ndata stappen",
    );
    assert_contains(&load_err(&source), "'t.stappen.2.bedrag' is already filled");
}

#[test]
fn row_path_naming_a_row_no_spec_writes_is_planning_error() {
    for binding in [
        "\n  -> with stappen.3.bedrag: 7",
        "\n  -> with stappen.0.bedrag: 7",
    ] {
        assert_contains(
            &load_err(&written_rows(binding)),
            "has 2 spec-written row(s)",
        );
    }
}

#[test]
fn row_path_naming_no_field_of_the_row_is_planning_error() {
    let error = load_err(&written_rows("\n  -> with stappen.2.gewicht: 7"));
    assert_contains(&error, "gewicht");
}

#[test]
fn formatting_keeps_a_row_path() {
    let source = written_rows("\n  -> with stappen.1.bedrag: 5, stappen.2.deel.toeslag: 1");
    let formatted = lemma::format_source(&source, SourceType::Volatile).expect("format");
    assert_contains(&formatted, "stappen.1.bedrag: 5");
    assert_contains(&formatted, "stappen.2.deel.toeslag: 1");
    load_ok(&formatted);
}
