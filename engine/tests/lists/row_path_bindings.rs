//! `-> with <list>.<row>.<field>` fills a field of one row a spec writes. The field is
//! sealed, and so is the list that holds the filled value.

use crate::document::assert_contains;
use crate::lists::{assert_sealed, evaluate, evaluate_err, load_err, load_ok, value, Data};
use lemma_engine::{data, formatting::format_source, parsing::source::SourceType};

/// `template` writes two rows of `stap` in `stappen`; `probe` uses it with `binding`.
fn written_rows(binding: &str) -> String {
    format!(
        "
spec deel
data toeslag: number
  -> default 0

spec stap
uses deel
data naam: text
data bedrag: number
rule kosten: bedrag + deel.toeslag

spec template
uses stap
data stappen: stap list
  -> add naam: \"zagen\"
  -> add naam: \"boren\"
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

fn assert_probe_seals(source: &str, supplied: Data, key: &str) {
    assert_sealed(&evaluate_err(&load_ok(source), "probe", supplied), key);
}

#[test]
fn row_path_fills_that_row_alone() {
    let engine = load_ok(written_rows(FILLS_ROW_TWO));
    let response = evaluate(&engine, "probe", data! {});
    assert_eq!(
        response["uitkomst"].open().paths(),
        vec!["t.stappen.1.bedrag"]
    );
    let supplied = data! {"t.stappen.1.bedrag": "5"};
    assert_eq!(
        value(&evaluate(&engine, "probe", supplied), "uitkomst"),
        "12"
    );
}

#[test]
fn request_cannot_supply_a_row_field_a_path_fills() {
    assert_probe_seals(
        &written_rows(FILLS_ROW_TWO),
        data! {"t.stappen.1.bedrag": "5", "t.stappen.2.bedrag": "9"},
        "t.stappen.2.bedrag",
    );
}

#[test]
fn request_cannot_replace_a_list_holding_a_filled_value() {
    let rows = vec![data! {"bedrag": "9"}];
    assert_probe_seals(
        &written_rows(FILLS_ROW_TWO),
        data! {"t.stappen": rows},
        "t.stappen",
    );
}

#[test]
fn request_replaces_a_declared_list_nothing_fills() {
    let engine = load_ok(written_rows(NO_BINDING));
    let rows = vec![data! {"naam": "lakken", "bedrag": "9"}];
    let response = evaluate(&engine, "probe", data! {"t.stappen": rows});
    assert_eq!(value(&response, "uitkomst"), "9");
}

#[test]
fn row_path_takes_a_reference() {
    let binding = "\n  -> with stappen.1.bedrag: bedrag, stappen.2.bedrag: 7";
    let engine = load_ok(written_rows(binding));
    let response = evaluate(&engine, "probe", data! {});
    assert_eq!(response["uitkomst"].open().paths(), vec!["bedrag"]);
    let supplied = data! {"bedrag": "5"};
    assert_eq!(
        value(&evaluate(&engine, "probe", supplied), "uitkomst"),
        "12"
    );
}

#[test]
fn row_path_steps_through_a_uses_of_the_row() {
    let binding = "\n  -> with stappen.1.bedrag: 5, stappen.2.bedrag: 7, stappen.2.deel.toeslag: 1";
    let response = evaluate(&load_ok(written_rows(binding)), "probe", data! {});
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
  -> add naam: "zaag", q: 1
  -> add naam: "boor"
rule som: bladen -> sum bladen.q

spec boom
uses knoop
data knopen: knoop list
  -> add naam: "stam"
rule som: knopen -> sum knopen.som

spec probe
uses b: boom
  -> with knopen.1.bladen.2.q: 4
rule uitkomst: b.som
"#,
    );
    assert_eq!(
        value(&evaluate(&engine, "probe", data! {}), "uitkomst"),
        "5"
    );
}

#[test]
fn row_path_filling_a_key_field_sets_the_row_key() {
    let engine = load_ok(
        r#"
spec artikel
data code: text
  -> default "A"
data prijs: number

spec winkel
uses artikel
data artikelen: artikel list
  -> key code
  -> add prijs: 5

spec probe
uses w: winkel
  -> with artikelen.1.code: "C"
rule prijs_c: (w.artikelen -> find "C").prijs
"#,
    );
    assert_eq!(value(&evaluate(&engine, "probe", data! {}), "prijs_c"), "5");
}

#[test]
fn row_path_that_duplicates_a_row_key_is_planning_error() {
    let error = load_err(
        r#"
spec artikel
data code: text
  -> default "A"
data prijs: number

spec winkel
uses artikel
data artikelen: artikel list
  -> key code
  -> add prijs: 5
  -> add code: "B", prijs: 7

spec probe
uses w: winkel
  -> with artikelen.1.code: "B"
rule aantal: w.artikelen -> count
"#,
    );
    assert_contains(
        &error,
        "source-1.lemma:155..181: duplicate or overlapping literal key",
    );
}

#[test]
fn row_path_replaces_the_written_default_and_seals_only_that_field() {
    let source = written_rows("\n  -> with stappen.2.naam: \"lakken\"")
        + "rule tweede: (t.stappen -> last).naam\nrule eerste: (t.stappen -> first).naam\n";
    let engine = load_ok(&source);
    let answer = evaluate(&engine, "probe", data! {"t.stappen.1.naam":"schuren"});
    assert_eq!(value(&answer, "tweede"), "lakken");
    assert_eq!(value(&answer, "eerste"), "schuren");
    assert_probe_seals(
        &source,
        data! {"t.stappen.2.naam":"schuren"},
        "t.stappen.2.naam",
    );
}

#[test]
fn row_path_over_a_value_the_list_dictates_is_planning_error() {
    let source = written_rows(FILLS_ROW_TWO).replace(
        "uses stap\ndata stappen",
        "uses stap\n  -> with bedrag: 3\ndata stappen",
    );
    assert_contains(
        &load_err(&source),
        "source-1.lemma:331..355: stappen.2.bedrag is already filled",
    );
}

#[test]
fn row_path_naming_a_row_no_spec_writes_is_planning_error() {
    for binding in [
        "\n  -> with stappen.3.bedrag: 7",
        "\n  -> with stappen.0.bedrag: 7",
    ] {
        assert_contains(
            &load_err(written_rows(binding)),
            "has 2 spec-written row(s)",
        );
    }
}

#[test]
fn row_path_naming_no_field_of_the_row_is_planning_error() {
    let error = load_err(written_rows("\n  -> with stappen.2.gewicht: 7"));
    assert_contains(&error, "gewicht");
}

#[test]
fn formatting_keeps_a_row_path() {
    let source = written_rows("\n  -> with stappen.1.bedrag: 5, stappen.2.deel.toeslag: 1");
    let formatted = format_source(&source, SourceType::Volatile).expect("format");
    assert_contains(&formatted, "stappen.1.bedrag: 5");
    assert_contains(&formatted, "stappen.2.deel.toeslag: 1");
    load_ok(&formatted);
}

#[test]
fn a_numbered_binding_replaces_an_imported_default_only_on_its_row() {
    let source = written_rows("\n  -> with stappen.2.deel.toeslag: 9")
        .replace("naam: \"boren\"", "naam: \"boren\", deel.toeslag: 3")
        .replace("naam: \"zagen\"", "naam: \"zagen\", deel.toeslag: 4");
    let engine = load_ok(&source);
    let response = evaluate(
        &engine,
        "probe",
        data! {
            "t.stappen.1.bedrag": 2, "t.stappen.2.bedrag": 5, "t.stappen.1.deel.toeslag": 7
        },
    );
    assert_eq!(value(&response, "uitkomst"), "23");
    let error = evaluate_err(&engine, "probe", data! {"t.stappen.2.deel.toeslag": 6});
    assert!(matches!(
        error,
        lemma_engine::Error::Input(lemma_engine::runtime::RequestError::InvalidPath(_))
    ));
}
