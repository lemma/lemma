//! A row filled from a named instance takes that instance's values and bindings. Its
//! own path may replace a value that nothing binds, and nothing flows back to the
//! instance. A row appended inside a rule takes that instance's values.

use crate::lists::{
    assert_contains, data, evaluate, evaluate_err, list, lit, load_err, load_ok, map, missing_data,
    value, veto_reason,
};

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
fn spec_row_salary_is_asked_on_the_named_instance() {
    let engine = load_ok(STAFF);
    let response = evaluate(&engine, "b", data(&[]));
    assert_eq!(missing_data(&response, "pay"), vec!["ada.salary"]);
    assert_eq!(missing_data(&response, "ada_pay"), vec!["ada.salary"]);
}

#[test]
fn spec_row_salary_does_not_fill_the_named_instance() {
    let engine = load_ok(STAFF);
    let response = evaluate(&engine, "b", data(&[("staff.1.salary", lit("100"))]));
    assert_eq!(value(&response, "pay"), "100");
    assert_eq!(missing_data(&response, "ada_pay"), vec!["ada.salary"]);
}

#[test]
fn named_instance_salary_fills_the_spec_row() {
    let engine = load_ok(STAFF);
    let response = evaluate(&engine, "b", data(&[("ada.salary", lit("100"))]));
    assert_eq!(value(&response, "ada_pay"), "100");
    assert_eq!(value(&response, "pay"), "100");
}

#[test]
fn spec_row_copied_binding_cannot_be_set() {
    let engine = load_ok(STAFF);
    let error = evaluate_err(&engine, "b", data(&[("staff.1.name", lit("\"Linus\""))]));
    assert_contains(
        &error.to_string(),
        "data 'staff.1.name' is sealed by `uses -> with` and cannot be supplied at evaluate",
    );
}

#[test]
fn whole_list_and_row_key_in_one_request_is_an_error() {
    let engine = load_ok(STAFF);
    let error = evaluate_err(
        &engine,
        "b",
        data(&[
            ("staff", list(vec![map(&[])])),
            ("staff.1.salary", lit("100")),
        ]),
    );
    assert_contains(
        &error.to_string(),
        "data 'staff': cannot supply both the whole list and dotted row keys such as 'staff.1.salary'",
    );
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
fn appended_instance_row_reads_that_instance_data() {
    let engine = load_ok(ITEMS);
    let response = evaluate(&engine, "c", data(&[]));
    assert_eq!(missing_data(&response, "total"), vec!["kim.salary"]);
    let response = evaluate(&engine, "c", data(&[("kim.salary", lit("100"))]));
    assert_eq!(value(&response, "total"), "100");
}

#[test]
fn appended_instance_binding_cannot_be_set() {
    let engine = load_ok(ITEMS);
    let error = evaluate_err(&engine, "c", data(&[("kim.name", lit("\"Linus\""))]));
    assert_contains(
        &error.to_string(),
        "data 'kim.name' is sealed by `uses -> with` and cannot be supplied at evaluate",
    );
}

const STEP_IN_A_LIST: &str = r#"
spec stap
data bedrag: number
rule kosten: bedrag

spec houder
uses stap
data stappen: stap list
rule totaal: stappen -> sum stappen.kosten
"#;

/// A binding through a path is a binding of that instance, so the row the template
/// fills from the instance has it too.
#[test]
fn row_takes_the_binding_a_consumer_sets_on_its_instance() {
    let engine = load_ok(&format!(
        "{STEP_IN_A_LIST}
spec template
uses a: stap
uses houder
  -> with stappen: a

spec probe
uses t: template
  -> with a.bedrag: 5
rule via_naam: t.a.kosten
rule via_lijst: t.houder.totaal
"
    ));
    let response = evaluate(&engine, "probe", data(&[]));
    assert_eq!(value(&response, "via_naam"), "5");
    assert_eq!(value(&response, "via_lijst"), "5");
}

#[test]
fn row_written_in_the_spec_takes_the_binding_a_consumer_sets_on_its_instance() {
    let engine = load_ok(&format!(
        "{STEP_IN_A_LIST}
spec template
uses stap
uses a: stap
data stappen: stap list
  -> with a
rule totaal: stappen -> sum stappen.kosten

spec probe
uses t: template
  -> with a.bedrag: 5
rule via_lijst: t.totaal
"
    ));
    let response = evaluate(&engine, "probe", data(&[]));
    assert_eq!(value(&response, "via_lijst"), "5");
}

#[test]
fn row_takes_the_binding_set_on_its_instance_two_specs_up() {
    let engine = load_ok(&format!(
        "{STEP_IN_A_LIST}
spec template
uses a: stap
uses houder
  -> with stappen: a

spec middle
uses t: template

spec probe
uses m: middle
  -> with t.a.bedrag: amount
data amount: number
rule via_lijst: m.t.houder.totaal
"
    ));
    let response = evaluate(&engine, "probe", data(&[("amount", lit("5"))]));
    assert_eq!(value(&response, "via_lijst"), "5");
}

/// `probe` reads the instance `t.a` by name and through the list `houder` holds it in.
/// `default` is a constraint chain on `bedrag`, `binding` a `-> with` of `probe`.
fn instance_in_a_list(default: &str, binding: &str) -> String {
    let step = STEP_IN_A_LIST.replace(
        "data bedrag: number",
        &format!("data bedrag: number{default}"),
    );
    format!(
        "{step}
spec template
uses a: stap
uses houder
  -> with stappen: a

spec probe
uses t: template{binding}
rule via_naam: t.a.kosten
rule via_lijst: t.houder.totaal
"
    )
}

const NO_DEFAULT: &str = "";
const DEFAULT_ZERO: &str = "\n  -> with 0";
const NO_BINDING: &str = "";
const BINDS_FIVE: &str = "\n  -> with a.bedrag: 5";

const INSTANCE_KEY: &str = "t.a.bedrag";
const ROW_KEY: &str = "t.houder.stappen.1.bedrag";

/// What `via_naam` and `via_lijst` read for evaluation data `supplied`.
fn by_name_and_by_list(source: &str, supplied: &[(&str, &str)]) -> (String, String) {
    let engine = load_ok(source);
    let supplied: Vec<_> = supplied
        .iter()
        .map(|(key, written)| (*key, lit(*written)))
        .collect();
    let response = evaluate(&engine, "probe", data(&supplied));
    (value(&response, "via_naam"), value(&response, "via_lijst"))
}

fn both(by_name: &str, by_list: &str) -> (String, String) {
    (by_name.to_string(), by_list.to_string())
}

#[test]
fn row_value_replaces_the_instance_value_in_the_list_only() {
    let source = instance_in_a_list(NO_DEFAULT, NO_BINDING);
    let supplied = [(INSTANCE_KEY, "5"), (ROW_KEY, "7")];
    assert_eq!(by_name_and_by_list(&source, &supplied), both("5", "7"));
}

#[test]
fn row_of_an_instance_a_consumer_binds_cannot_be_supplied() {
    let engine = load_ok(&instance_in_a_list(NO_DEFAULT, BINDS_FIVE));
    let error = evaluate_err(&engine, "probe", data(&[(ROW_KEY, lit("7"))]));
    assert_contains(
        &error.to_string(),
        "data 't.houder.stappen.1.bedrag' is sealed by `uses -> with` and cannot be supplied at evaluate",
    );
}

#[test]
fn instance_a_consumer_binds_cannot_be_supplied() {
    let engine = load_ok(&instance_in_a_list(NO_DEFAULT, BINDS_FIVE));
    let error = evaluate_err(&engine, "probe", data(&[(INSTANCE_KEY, lit("9"))]));
    assert_contains(
        &error.to_string(),
        "data 't.a.bedrag' is sealed by `uses -> with` and cannot be supplied at evaluate",
    );
}

#[test]
fn instance_and_row_both_take_the_default() {
    let source = instance_in_a_list(DEFAULT_ZERO, NO_BINDING);
    assert_eq!(by_name_and_by_list(&source, &[]), both("0", "0"));
}

#[test]
fn value_supplied_on_the_instance_replaces_the_row_default() {
    let source = instance_in_a_list(DEFAULT_ZERO, NO_BINDING);
    let supplied = [(INSTANCE_KEY, "5")];
    assert_eq!(by_name_and_by_list(&source, &supplied), both("5", "5"));
}

#[test]
fn value_supplied_on_the_row_leaves_the_instance_default() {
    let source = instance_in_a_list(DEFAULT_ZERO, NO_BINDING);
    let supplied = [(ROW_KEY, "7")];
    assert_eq!(by_name_and_by_list(&source, &supplied), both("0", "7"));
}

#[test]
fn binding_a_consumer_sets_replaces_the_row_default() {
    let source = instance_in_a_list(DEFAULT_ZERO, BINDS_FIVE);
    assert_eq!(by_name_and_by_list(&source, &[]), both("5", "5"));
}

/// `probe` reads `t.a`, whose step takes its amount from a `uses` of its own, by name
/// and through a list.
fn nested_instance_in_a_list(binding: &str) -> String {
    format!(
        "
spec deel
data bedrag: number

spec stap
uses deel
rule kosten: deel.bedrag

spec houder
uses stap
data stappen: stap list
rule totaal: stappen -> sum stappen.kosten

spec template
uses a: stap
uses houder
  -> with stappen: a

spec probe
uses t: template{binding}
rule via_naam: t.a.kosten
rule via_lijst: t.houder.totaal
"
    )
}

const NESTED_INSTANCE_KEY: &str = "t.a.deel.bedrag";
const NESTED_ROW_KEY: &str = "t.houder.stappen.1.deel.bedrag";

#[test]
fn row_reads_the_fields_of_a_uses_below_its_instance() {
    let source = nested_instance_in_a_list(NO_BINDING);
    let engine = load_ok(&source);
    let response = evaluate(&engine, "probe", data(&[]));
    assert_eq!(
        missing_data(&response, "via_lijst"),
        vec![NESTED_INSTANCE_KEY]
    );
    let supplied = [(NESTED_INSTANCE_KEY, "5")];
    assert_eq!(by_name_and_by_list(&source, &supplied), both("5", "5"));
    let supplied = [(NESTED_INSTANCE_KEY, "5"), (NESTED_ROW_KEY, "7")];
    assert_eq!(by_name_and_by_list(&source, &supplied), both("5", "7"));
}

#[test]
fn binding_below_an_instance_reaches_the_row_and_seals_its_key() {
    let source = nested_instance_in_a_list("\n  -> with a.deel.bedrag: 5");
    assert_eq!(by_name_and_by_list(&source, &[]), both("5", "5"));
    let error = evaluate_err(
        &load_ok(&source),
        "probe",
        data(&[(NESTED_ROW_KEY, lit("7"))]),
    );
    assert_contains(
        &error.to_string(),
        "data 't.houder.stappen.1.deel.bedrag' is sealed by `uses -> with` and cannot be supplied at evaluate",
    );
}

/// A spec whose only rule reads the instance through the list.
const ONLY_THROUGH_THE_LIST: &str = r#"
spec employee
data name: text
data salary: number

spec b
uses employee
uses ada: employee -> with name: "Ada"
data staff: employee list -> with ada
rule pay: staff -> sum salary
"#;

#[test]
fn show_lists_the_instance_field_a_row_reads() {
    let engine = load_ok(ONLY_THROUGH_THE_LIST);
    let show = engine.show(None, "b", None).expect("show b");
    let salary = show
        .data
        .get("ada.salary")
        .unwrap_or_else(|| panic!("`ada.salary` in show: {:?}", show.data.keys()));
    assert_eq!(salary.needed_by_rules, ["pay"]);
    assert!(
        !show.data.contains_key("ada.name"),
        "a bound field is no input"
    );
}
/// A list takes the bindings of the `uses` it names, also those a consumer sets.
#[test]
fn rows_take_the_binding_a_consumer_sets_on_the_uses_their_list_names() {
    let engine = load_ok(
        r#"
spec stap
data bedrag: number
rule kosten: bedrag

spec template
uses stap
data stappen: stap list
rule totaal: stappen -> sum stappen.kosten

spec probe
uses t: template
  -> with stap.bedrag: 5
rule via_lijst: t.totaal
"#,
    );
    let rows = list(vec![map(&[])]);
    let response = evaluate(&engine, "probe", data(&[("t.stappen", rows)]));
    assert_eq!(value(&response, "via_lijst"), "5");
}

/// The row's list field is the instance's list, also one a consumer binds.
#[test]
fn row_takes_the_list_a_consumer_binds_on_its_instance() {
    let engine = load_ok(
        r#"
spec leaf
data q: number

spec node
uses leaf
data kinds: leaf list
rule s: kinds -> sum kinds.q

spec template
uses node
uses m: node
data more: node list -> with m
rule by_name: m.s
rule by_list: more -> sum more.s

spec probe
uses leaf
uses one: leaf -> with q: 5
uses t: template -> with m.kinds: one
rule via_naam: t.by_name
rule via_lijst: t.by_list
"#,
    );
    let response = evaluate(&engine, "probe", data(&[]));
    assert_eq!(value(&response, "via_naam"), "5");
    assert_eq!(value(&response, "via_lijst"), "5");
}

/// A field the row spec wires to another of its fields reads the row, so what the row
/// holds, supplied or dictated, goes through the wiring.
#[test]
fn wiring_of_the_row_spec_reads_the_row() {
    let engine = load_ok(
        r#"
spec eenheid
data gewicht: number

spec bewerking
data gewicht: number
uses eenheid
  -> with gewicht: gewicht
rule via_uses: eenheid.gewicht

spec onderdeel
data gewicht: number
uses bewerking
  -> with gewicht: gewicht
data bewerkingen: bewerking list
rule via_uses: bewerkingen -> sum bewerkingen.via_uses

spec own
uses bewerking
uses productie: bewerking
data bewerkingen: bewerking list
  -> with productie
rule via_uses: bewerkingen -> sum bewerkingen.via_uses

spec dictating
uses bewerking
uses productie: bewerking
uses exw: onderdeel
  -> with gewicht: 7
  -> with bewerkingen: productie
rule via_uses: exw.via_uses
"#,
    );
    let response = evaluate(&engine, "dictating", data(&[]));
    assert_eq!(value(&response, "via_uses"), "7");
    let response = evaluate(&engine, "own", data(&[("bewerkingen.1.gewicht", lit("5"))]));
    assert_eq!(value(&response, "via_uses"), "5");
}

/// The list gives the row the size of a unit; the instance filling it holds none.
#[test]
fn row_sizes_a_unit_of_a_value_its_instance_holds() {
    let engine = load_ok(
        r#"
spec bewerking
data gewicht: number
data lading: measure
  -> unit gram: 1
  -> unit stuk: gewicht
rule in_gram: lading as gram as number

spec onderdeel
data gewicht: number
uses bewerking
  -> with gewicht: gewicht
data bewerkingen: bewerking list
rule totaal: bewerkingen -> sum bewerkingen.in_gram

spec probe
uses bewerking
uses productie: bewerking
  -> with lading: 2 stuk
uses exw: onderdeel
  -> with gewicht: 7
  -> with bewerkingen: productie
rule totaal: exw.totaal
"#,
    );
    let response = evaluate(&engine, "probe", data(&[]));
    assert_eq!(value(&response, "totaal"), "14");
}

#[test]
fn row_and_instance_ask_for_the_instance_key() {
    let engine = load_ok(&instance_in_a_list(NO_DEFAULT, NO_BINDING));
    let response = evaluate(&engine, "probe", data(&[]));
    assert_eq!(missing_data(&response, "via_naam"), vec![INSTANCE_KEY]);
    assert_eq!(missing_data(&response, "via_lijst"), vec![INSTANCE_KEY]);
}

#[test]
fn value_supplied_on_the_row_alone_leaves_the_instance_asking() {
    let engine = load_ok(&instance_in_a_list(NO_DEFAULT, NO_BINDING));
    let response = evaluate(&engine, "probe", data(&[(ROW_KEY, lit("7"))]));
    assert_eq!(missing_data(&response, "via_naam"), vec![INSTANCE_KEY]);
    assert_eq!(value(&response, "via_lijst"), "7");
}

#[test]
fn show_omits_a_filled_value_a_row_reads() {
    let engine = load_ok(&instance_in_a_list(NO_DEFAULT, BINDS_FIVE));
    let show = engine.show(None, "probe", None).expect("show probe");
    assert!(
        !show.data.contains_key(INSTANCE_KEY),
        "a filled value is no input: {:?}",
        show.data.keys()
    );
}

#[test]
fn filling_a_row_through_its_instance_and_its_path_is_planning_error() {
    let binding = "\n  -> with a.bedrag: 5, houder.stappen.1.bedrag: 7";
    let error = load_err(&instance_in_a_list(NO_DEFAULT, binding));
    assert_contains(&error, "already filled");
}

#[test]
fn row_takes_the_list_supplied_on_its_instance() {
    let engine = load_ok(
        r#"
spec leaf
data q: number

spec node
uses leaf
data kinds: leaf list
rule s: kinds -> sum kinds.q

spec probe
uses node
uses m: node
data more: node list
  -> with m
rule via_naam: m.s
rule via_lijst: more -> sum more.s
"#,
    );
    let kinds = list(vec![map(&[("q", lit("5"))])]);
    let response = evaluate(&engine, "probe", data(&[("m.kinds", kinds)]));
    assert_eq!(value(&response, "via_naam"), "5");
    assert_eq!(value(&response, "via_lijst"), "5");
}

/// `winkel` puts `a` and the instances `more` names in a list keyed on `code`.
fn keyed_list(more: &str, binding: &str) -> String {
    format!(
        r#"
spec artikel
data code: text
  -> with "A"
data prijs: number

spec winkel
uses artikel
uses a: artikel
  -> with prijs: 5
uses b: artikel
  -> with code: "B", prijs: 7
data artikelen: artikel list
  -> key code
  -> with a{more}
rule prijs_b: (artikelen -> find "B").prijs

spec probe
uses w: winkel{binding}
rule prijs_b: w.prijs_b
"#
    )
}

const BINDS_CODE_B: &str = "\n  -> with a.code: \"B\"";

#[test]
fn key_supplied_on_the_instance_is_the_row_key() {
    let engine = load_ok(&keyed_list("", ""));
    let supplied = data(&[("w.a.code", lit("B"))]);
    let response = evaluate(&engine, "probe", supplied);
    assert_eq!(value(&response, "prijs_b"), "5");
}

#[test]
fn key_bound_on_the_instance_is_the_row_key() {
    let engine = load_ok(&keyed_list("", BINDS_CODE_B));
    let response = evaluate(&engine, "probe", data(&[]));
    assert_eq!(value(&response, "prijs_b"), "5");
}

#[test]
fn binding_that_duplicates_a_row_key_is_planning_error() {
    let error = load_err(&keyed_list(", b", BINDS_CODE_B));
    assert_contains(&error, "Duplicate key");
}

#[test]
fn supplied_value_that_duplicates_a_row_key_vetoes_find() {
    let engine = load_ok(&keyed_list(", b", ""));
    let supplied = data(&[("w.a.code", lit("B"))]);
    let response = evaluate(&engine, "probe", supplied);
    assert_contains(&veto_reason(&response, "prijs_b"), "Duplicate key");
}

/// The list gives each row the size of `stuk`; `a` fills the row and holds its own.
const SIZED_BY_THE_LIST: &str = r#"
spec bewerking
data gewicht: number
data lading: measure
  -> unit gram: 1
  -> unit stuk: gewicht
rule in_gram: lading as gram as number

spec onderdeel
data gewicht: number
uses bewerking
  -> with gewicht: gewicht
data bewerkingen: bewerking list
rule totaal: bewerkingen -> sum bewerkingen.in_gram

spec probe
uses bewerking
uses a: bewerking
uses o: onderdeel
  -> with gewicht: 7
  -> with bewerkingen: a
rule via_naam: a.in_gram
rule via_lijst: o.totaal
"#;

#[test]
fn row_sizes_a_unit_of_a_value_supplied_on_its_instance() {
    let engine = load_ok(SIZED_BY_THE_LIST);
    let response = evaluate(&engine, "probe", data(&[("a.lading", lit("2 stuk"))]));
    assert_eq!(missing_data(&response, "via_naam"), vec!["a.gewicht"]);
    assert_eq!(value(&response, "via_lijst"), "14");
    let source = [("a.lading", "2 stuk"), ("a.gewicht", "10")];
    assert_eq!(
        by_name_and_by_list(SIZED_BY_THE_LIST, &source),
        both("20", "14")
    );
}

/// `probe` reads the total of a list naming `uses stap`: the rows `rows` writes, else
/// the rows evaluation data supplies.
fn list_naming_a_uses(rows: &str, binding: &str) -> String {
    format!(
        "
spec stap
data naam: text
data bedrag: number

spec template
uses stap
data stappen: stap list{rows}
rule totaal: stappen -> sum stappen.bedrag

spec probe
uses t: template{binding}
rule via_lijst: t.totaal
"
    )
}

const ONE_WRITTEN_ROW: &str = "\n  -> with naam: \"zagen\"";
const BINDS_STAP: &str = "\n  -> with stap.bedrag: 5";

#[test]
fn written_row_takes_the_binding_on_the_uses_its_list_names() {
    let source = list_naming_a_uses(ONE_WRITTEN_ROW, BINDS_STAP);
    let engine = load_ok(&source);
    let response = evaluate(&engine, "probe", data(&[]));
    assert_eq!(value(&response, "via_lijst"), "5");
    let error = evaluate_err(&engine, "probe", data(&[("t.stappen.1.bedrag", lit("7"))]));
    assert_contains(
        &error.to_string(),
        "data 't.stappen.1.bedrag' is sealed by `uses -> with` and cannot be supplied at evaluate",
    );
}

#[test]
fn supplied_row_cannot_hold_a_field_bound_on_the_uses_its_list_names() {
    let engine = load_ok(&list_naming_a_uses("", BINDS_STAP));
    let rows = list(vec![map(&[("bedrag", lit("7"))])]);
    let error = evaluate_err(&engine, "probe", data(&[("t.stappen", rows)]));
    assert_contains(&error.to_string(), "sealed");
}

#[test]
fn value_supplied_on_the_uses_a_list_names_does_not_reach_its_rows() {
    let engine = load_ok(&list_naming_a_uses(ONE_WRITTEN_ROW, ""));
    let response = evaluate(&engine, "probe", data(&[("t.stap.bedrag", lit("5"))]));
    assert_eq!(
        missing_data(&response, "via_lijst"),
        vec!["t.stappen.1.bedrag"]
    );
}
