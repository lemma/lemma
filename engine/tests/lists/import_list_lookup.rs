//! A consumer reads an instance list that lives on an imported spec.
//!
//! Source rows on that list are the list. The consumer does not send the list
//! again. `uses name: spec list` stays a parse error.

use crate::document;

use crate::lists::*;

const TABLE: &str = r#"
spec rij
data sleutel: text
data bedrag: number

spec tabel
uses rij
data rijen: rij list
  -> key sleutel
  -> with sleutel: "c", bedrag: 1

spec loon
uses tabellen: tabel
data gekozen: text
data schaal: text
rule bedrag:
  (tabellen.rijen -> find gekozen).bedrag
rule uurloon:
  (tabellen.rijen -> find gekozen).bedrag
  unless schaal is "B" then 2
rule vast:
  2
"#;
#[test]
fn uses_rij_list_is_rejected() {
    let err = document::load_err(
        r#"
spec rij
data sleutel: text
data bedrag: number

spec tabel
uses rijen: rij list
  -> key sleutel
  -> with sleutel: "c", bedrag: 1

spec loon
uses tabellen: tabel
data gekozen: text
rule bedrag:
  (tabellen.rijen -> find gekozen).bedrag
"#,
    );
    assert_eq!(&err, "source-1.lemma:7:17: `uses rijen: rij list` is not valid; `uses` imports one sealed item Write `uses rijen: rij` for one item, or `data rijen: rij list` for a caller-owned list, or a list-valued rule for a sealed catalog");
}

#[test]
fn imported_source_rows_find_returns_bedrag() {
    let engine = load_ok(TABLE);
    let response = evaluate(
        &engine,
        "loon",
        data([
            ("gekozen", InputValue::Text("c".into())),
            ("schaal", InputValue::Text("A".into())),
        ]),
    );
    assert!(response["bedrag"].open().is_empty());
    assert_eq!(value(&response, "bedrag"), "1");
    assert_eq!(value(&response, "uurloon"), "1");
    assert_eq!(value(&response, "vast"), "2");
}

#[test]
fn imported_source_rows_find_miss_is_a_veto() {
    let engine = load_ok(TABLE);
    let response = evaluate(
        &engine,
        "loon",
        data([
            ("gekozen", InputValue::Text("z".into())),
            ("schaal", InputValue::Text("A".into())),
        ]),
    );
    assert!(response["bedrag"].open().is_empty());
    assert_requirement(&response, "bedrag", Requirement::Match);
    assert_requirement(&response, "uurloon", Requirement::Match);
    assert_eq!(value(&response, "vast"), "2");
}

#[test]
fn unbound_find_key_lists_only_that_key() {
    let engine = load_ok(TABLE);
    let response = evaluate(
        &engine,
        "loon",
        data([("schaal", InputValue::Text("A".into()))]),
    );
    let bedrag = response.get("bedrag").expect("bedrag");
    assert!(!bedrag.open().is_empty());
    assert_eq!(
        present_paths(&response, "bedrag"),
        vec!["gekozen".to_string()]
    );
}

#[test]
fn scale_that_skips_the_table_still_answers() {
    let engine = load_ok(TABLE);
    let response = evaluate(
        &engine,
        "loon",
        data([("schaal", InputValue::Text("B".into()))]),
    );
    assert!(response["uurloon"].open().is_empty());
    assert_eq!(value(&response, "uurloon"), "2");
    assert_eq!(value(&response, "vast"), "2");
    let bedrag = response.get("bedrag").expect("bedrag");
    assert!(!bedrag.open().is_empty());
    assert_eq!(
        present_paths(&response, "bedrag"),
        vec!["gekozen".to_string()]
    );
}

#[test]
fn evaluate_data_replaces_imported_source_rows() {
    let engine = load_ok(TABLE);
    let response = evaluate(
        &engine,
        "loon",
        data([
            ("gekozen", InputValue::Text("c".into())),
            ("schaal", InputValue::Text("A".into())),
            (
                "tabellen.rijen",
                InputValue::Rows(vec![data([
                    ("sleutel", InputValue::Text("c".into())),
                    ("bedrag", InputValue::Integer(9)),
                ])]),
            ),
        ]),
    );
    assert_eq!(value(&response, "bedrag"), "9");
}

#[test]
fn imported_list_without_rows_counts_as_zero() {
    let engine = load_ok(
        r#"
spec rij
data sleutel: text
data bedrag: number

spec tabel
uses rij
data rijen: rij list
  -> key sleutel

spec loon
uses tabellen: tabel
rule n:
  tabellen.rijen -> count
"#,
    );
    let response = evaluate(&engine, "loon", Data::new());
    assert!(response["n"].open().is_empty());
    assert_eq!(value(&response, "n"), "0");
}

#[test]
fn unbound_row_reference_asks_the_owner_field() {
    let engine = load_ok(
        r#"
spec rij
data sleutel: text
data bedrag: number

spec tabel
uses rij
data toeslag: number
data rijen: rij list
  -> key sleutel
  -> with sleutel: "c", bedrag: toeslag

spec loon
uses tabellen: tabel
data gekozen: text
rule bedrag:
  (tabellen.rijen -> find gekozen).bedrag
"#,
    );
    let response = evaluate(
        &engine,
        "loon",
        data([("gekozen", InputValue::Text("c".into()))]),
    );
    let bedrag = response.get("bedrag").expect("bedrag");
    assert!(!bedrag.open().is_empty(), "{bedrag:?}");
    assert_eq!(
        present_paths(&response, "bedrag"),
        vec!["tabellen.toeslag".to_string()]
    );
}

#[test]
fn sealed_rule_list_on_an_import_finds_the_row() {
    let engine = load_ok(
        r#"
spec rij
data sleutel: text
data bedrag: number

spec tabel
uses rij
rule rijen:
  rij list
    -> key sleutel
    -> with sleutel: "c", bedrag: 1

spec loon
uses tabellen: tabel
data gekozen: text
rule bedrag:
  (tabellen.rijen -> find gekozen).bedrag
"#,
    );
    let response = evaluate(
        &engine,
        "loon",
        data([("gekozen", InputValue::Text("c".into()))]),
    );
    assert!(response["bedrag"].open().is_empty());
    assert_eq!(value(&response, "bedrag"), "1");
}

#[test]
fn imported_list_find_returns_the_second_row() {
    let engine = load_ok(
        r#"
spec entry
data code: text
data amount: number

spec sheet
uses entry
data rows: entry list
  -> key code
  -> with code: "c", amount: 1
  -> with code: "d", amount: 4

spec reader
uses sheet
data chosen: text
rule amount:
  (sheet.rows -> find chosen).amount
"#,
    );
    let response = evaluate(
        &engine,
        "reader",
        data([("chosen", InputValue::Text("d".into()))]),
    );
    assert!(response["amount"].open().is_empty());
    assert_eq!(value(&response, "amount"), "4");
}

#[test]
fn imported_list_find_uses_both_key_fields() {
    let engine = load_ok(
        r#"
spec entry
data group: text
data code: text
data amount: number

spec sheet
uses entry
data rows: entry list
  -> key group, code
  -> with group: "a", code: "1", amount: 3
  -> with group: "a", code: "2", amount: 8

spec reader
uses sheet
data group: text
data code: text
rule amount:
  (sheet.rows -> find group, code).amount
"#,
    );
    let response = evaluate(
        &engine,
        "reader",
        data([
            ("group", InputValue::Text("a".into())),
            ("code", InputValue::Text("2".into())),
        ]),
    );
    assert!(response["amount"].open().is_empty());
    assert_eq!(value(&response, "amount"), "8");
}

#[test]
fn omitted_imported_cell_is_the_row_field() {
    let engine = load_ok(
        r#"
spec entry
data code: text
data amount: number

spec sheet
uses entry
data rows: entry list
  -> key code
  -> with code: "c"

spec reader
uses sheet
data chosen: text
rule amount:
  (sheet.rows -> find chosen).amount
"#,
    );
    let response = evaluate(
        &engine,
        "reader",
        data([("chosen", InputValue::Text("c".into()))]),
    );
    let amount = response.get("amount").expect("amount");
    assert!(!amount.open().is_empty(), "{amount:?}");
    assert_eq!(
        present_paths(&response, "amount"),
        vec!["sheet.rows.1.amount".to_string()]
    );
}

#[test]
fn owner_seal_fills_an_omitted_imported_cell() {
    let engine = load_ok(
        r#"
spec entry
data code: text
data amount: number

spec sheet
uses entry
  -> with amount: 1
data rows: entry list
  -> key code
  -> with code: "c"

spec reader
uses sheet
data chosen: text
rule amount:
  (sheet.rows -> find chosen).amount
"#,
    );
    let response = evaluate(
        &engine,
        "reader",
        data([("chosen", InputValue::Text("c".into()))]),
    );
    assert!(response["amount"].open().is_empty());
    assert_eq!(response["amount"], 1);
    let err = evaluate_err(
        &engine,
        "reader",
        lemma_engine::data! {"chosen":"c","sheet.rows.1.amount":1},
    );
    assert_eq!(err.to_string(), "unknown input path sheet.rows.1.amount");
}

#[test]
fn consumer_seal_does_not_fill_an_imported_cell() {
    let engine = load_ok(
        r#"
spec entry
data code: text
data amount: number

spec sheet
uses entry
data rows: entry list
  -> key code
  -> with code: "c"

spec reader
uses entry
  -> with amount: 99
uses sheet
data chosen: text
rule amount:
  (sheet.rows -> find chosen).amount
"#,
    );
    let response = evaluate(
        &engine,
        "reader",
        data([("chosen", InputValue::Text("c".into()))]),
    );
    let amount = response.get("amount").expect("amount");
    assert!(!amount.open().is_empty(), "{amount:?}");
    assert_eq!(
        present_paths(&response, "amount"),
        vec!["sheet.rows.1.amount".to_string()]
    );
}

#[test]
fn owner_seal_wins_over_the_consumer_seal() {
    let engine = load_ok(
        r#"
spec entry
data code: text
data amount: number

spec sheet
uses entry
  -> with amount: 1
data rows: entry list
  -> key code
  -> with code: "c"

spec reader
uses entry
  -> with amount: 99
uses sheet
data chosen: text
rule amount:
  (sheet.rows -> find chosen).amount
"#,
    );
    let response = evaluate(
        &engine,
        "reader",
        data([("chosen", InputValue::Text("c".into()))]),
    );
    assert!(response["amount"].open().is_empty());
    assert_eq!(response["amount"], 1);
}

#[test]
fn supplied_imported_reference_is_the_cell_value() {
    let engine = load_ok(
        r#"
spec entry
data code: text
data amount: number

spec sheet
uses entry
data factor: number
data rows: entry list
  -> key code
  -> with code: "c", amount: factor

spec reader
uses sheet
data chosen: text
rule amount:
  (sheet.rows -> find chosen).amount
"#,
    );
    let response = evaluate(
        &engine,
        "reader",
        data([
            ("chosen", InputValue::Text("c".into())),
            ("sheet.factor", InputValue::Integer(6)),
        ]),
    );
    assert!(response["amount"].open().is_empty());
    assert_eq!(value(&response, "amount"), "6");
}

#[test]
fn imported_list_two_hops_finds_the_source_row() {
    let engine = load_ok(
        r#"
spec entry
data code: text
data amount: number

spec inner
uses entry
data rows: entry list
  -> key code
  -> with code: "c", amount: 1

spec sheet
uses inner

spec reader
uses sheet
data chosen: text
rule amount:
  (sheet.inner.rows -> find chosen).amount
"#,
    );
    let response = evaluate(
        &engine,
        "reader",
        data([("chosen", InputValue::Text("c".into()))]),
    );
    assert!(response["amount"].open().is_empty());
    assert_eq!(value(&response, "amount"), "1");
}
const SHEET_ASSIGNED_AMOUNT: &str = r#"
spec entry
data code: text
data amount: number

spec sheet
uses entry
  -> with amount: 1
data rows: entry list
  -> key code
  -> with code: "c"

spec reader
uses entry
  -> with amount: 99
uses sheet
data chosen: text
rule amount:
  (sheet.rows -> find chosen).amount
"#;
#[test]
fn caller_sent_sheet_rows_keep_sheets_assigned_amount() {
    let engine = load_ok(SHEET_ASSIGNED_AMOUNT);
    let response = evaluate(
        &engine,
        "reader",
        data([
            ("chosen", InputValue::Text("d".into())),
            (
                "sheet.rows",
                InputValue::Rows(vec![data([("code", InputValue::Text("d".into()))])]),
            ),
        ]),
    );
    assert!(response["amount"].open().is_empty());
    assert_eq!(response["amount"], 1);
}

#[test]
fn caller_sent_sheet_rows_cannot_supply_sheets_assigned_amount() {
    let engine = load_ok(SHEET_ASSIGNED_AMOUNT);
    let err = evaluate_err(
        &engine,
        "reader",
        data([
            ("chosen", InputValue::Text("d".into())),
            (
                "sheet.rows",
                InputValue::Rows(vec![data([
                    ("code", InputValue::Text("d".into())),
                    ("amount", InputValue::Integer(5)),
                ])]),
            ),
        ]),
    );
    assert_eq!(err.to_string(), "unknown input path sheet.rows.1.amount");
}

#[test]
fn rows_of_a_used_spec_whose_rows_use_a_spec_the_reader_does_not() {
    let engine = load_ok(
        r#"
spec rates
data eur_per_usd: number
data money: measure
  -> unit eur: 1
  -> unit usd: eur_per_usd

spec line
uses rates
data price: rates.money
rule net:
  price * 2

spec order
uses line
data lines: line list
rule total:
  lines -> sum lines.net

spec archive
uses order
rule total:
  order.total
"#,
    );
    let response = evaluate(
        &engine,
        "archive",
        data([(
            "order.lines",
            InputValue::Rows(vec![data([("price", InputValue::Text("10 eur".into()))])]),
        )]),
    );
    assert_eq!(value(&response, "total"), "20 eur");
}

#[test]
fn rows_of_a_used_spec_whose_rows_use_a_spec_the_reader_does_not_keep_their_rates() {
    let source = r#"
spec rates
data eur_per_usd: number
data money: measure
  -> unit eur: 1
  -> unit usd: eur_per_usd

spec line
uses rates
data price: rates.money
rule net:
  price * 2

spec order
uses line
data lines: line list
rule total:
  lines -> sum lines.net

spec archive
uses order
rule total:
  order.total
"#;
    let engine = load_ok(source);
    let rows = || {
        InputValue::Rows(vec![
            data([
                ("price", InputValue::Text("10 usd".into())),
                ("rates.eur_per_usd", InputValue::Integer(2)),
            ]),
            data([
                ("price", InputValue::Text("10 usd".into())),
                ("rates.eur_per_usd", InputValue::Integer(4)),
            ]),
        ])
    };
    let order = evaluate(&engine, "order", data([("lines", rows())]));
    let archive = evaluate(&engine, "archive", data([("order.lines", rows())]));
    assert_eq!(value(&order, "total"), "120 eur");
    assert_eq!(value(&archive, "total"), value(&order, "total"));
}
