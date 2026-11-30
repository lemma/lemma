//! Filling data: every `uses` and every list row is its own instance of its spec, holding
//! only the values written on it or supplied for it, and a row put in with `-> with a`
//! starts as a copy of `a`. See `plan-filling-data.md`.

use indexmap::IndexMap;
use lemma::{DateTimeValue, Engine, EvaluateDataValue, RuleResult, SourceType};

fn load(code: &str) -> Engine {
    let mut engine = Engine::new();
    engine
        .load([(SourceType::Volatile, code.to_string())])
        .expect("spec must load");
    engine
}

fn load_err(code: &str) -> String {
    let mut engine = Engine::new();
    engine
        .load([(SourceType::Volatile, code.to_string())])
        .expect_err("spec must fail to load")
        .errors
        .iter()
        .map(|e| e.to_string())
        .collect::<Vec<_>>()
        .join("; ")
}

fn data(pairs: &[(&str, &str)]) -> IndexMap<String, EvaluateDataValue> {
    pairs
        .iter()
        .map(|(k, v)| (k.to_string(), EvaluateDataValue::string(*v)))
        .collect()
}

fn run(engine: &Engine, spec: &str, pairs: &[(&str, &str)]) -> lemma::Response {
    let now = DateTimeValue::now();
    engine
        .evaluate(None, spec, Some(&now), data(pairs), None, false)
        .expect("evaluation must succeed")
}

fn run_err(engine: &Engine, spec: &str, pairs: &[(&str, &str)]) -> String {
    let now = DateTimeValue::now();
    engine
        .evaluate(None, spec, Some(&now), data(pairs), None, false)
        .expect_err("evaluation must be rejected")
        .to_string()
}

fn rule<'a>(response: &'a lemma::Response, name: &str) -> &'a RuleResult {
    response
        .results
        .get(name)
        .unwrap_or_else(|| panic!("rule '{name}' missing from results"))
}

/// What rule `name` gives: its number, or `missing <keys>`.
fn read(response: &lemma::Response, name: &str) -> String {
    let result = rule(response, name);
    if result.vetoed {
        return format!("missing {}", result.missing_data().join(", "));
    }
    result
        .result
        .as_ref()
        .expect("value")
        .number
        .expect("number")
        .to_string()
}

// =============================================================================
// A row filled from two instances
// =============================================================================

/// `stappen.1` is a copy of `a`. What the `uses stap` its list names writes is written on
/// it too; a value supplied on `stap` stays on `stap`.
fn two_instances(stap: &str, a: &str) -> String {
    format!(
        r#"
spec stap

data bedrag: number

rule kosten:
  bedrag


spec houder

uses stap{stap}

uses a: stap{a}

data stappen: stap list
  -> with a

rule via_a:
  a.kosten

rule via_rij:
  stappen -> sum stappen.kosten
"#
    )
}

const BINDS_5: &str = "\n  -> with bedrag: 5";
const BINDS_7: &str = "\n  -> with bedrag: 7";

#[test]
fn a_row_holds_what_its_instance_and_its_list_give_it() {
    let missing = "missing a.bedrag";
    for (stap, a, supplied, via_a, via_rij) in [
        ("", "", &[][..], missing, missing),
        ("", "", &[("a.bedrag", "5")][..], "5", "5"),
        ("", "", &[("stap.bedrag", "7")][..], missing, missing),
        (
            "",
            "",
            &[("a.bedrag", "5"), ("stap.bedrag", "7")][..],
            "5",
            "5",
        ),
        (
            "",
            "",
            &[("a.bedrag", "5"), ("stappen.1.bedrag", "9")][..],
            "5",
            "9",
        ),
        (BINDS_7, "", &[][..], missing, "7"),
        (BINDS_7, "", &[("a.bedrag", "5")][..], "5", "7"),
    ] {
        let engine = load(&two_instances(stap, a));
        let response = run(&engine, "houder", supplied);
        assert_eq!(
            (read(&response, "via_a"), read(&response, "via_rij")),
            (via_a.to_string(), via_rij.to_string()),
            "stap {stap:?}, a {a:?}, supplied {supplied:?}"
        );
    }
}

#[test]
fn a_value_the_list_writes_cannot_be_supplied_on_the_row() {
    let engine = load(&two_instances(BINDS_7, ""));
    let error = run_err(&engine, "houder", &[("stappen.1.bedrag", "9")]);
    assert!(
        error.contains(
            "data 'stappen.1.bedrag' is sealed by `uses -> with` and cannot be supplied at evaluate"
        ),
        "got: {error}"
    );
}

#[test]
fn a_row_written_by_its_instance_and_its_list_is_a_planning_error() {
    let message = load_err(&two_instances(BINDS_7, BINDS_5));
    assert!(message.contains("a value is filled once"), "got: {message}");
}

#[test]
fn a_binding_on_an_instance_reaches_its_row_in_a_used_spec() {
    let engine = load(&format!(
        "{}\n\nspec probe\n\nuses t: houder\n  -> with a.bedrag: 5\n\nrule via_naam:\n  t.via_a\n\nrule via_lijst:\n  t.via_rij\n",
        two_instances("", "")
    ));
    let response = run(&engine, "probe", &[]);
    assert_eq!(
        (read(&response, "via_naam"), read(&response, "via_lijst")),
        ("5".to_string(), "5".to_string())
    );
}

// =============================================================================
// Units: a value is taken as written and sized by the type of the field holding it
// =============================================================================

#[test]
fn a_copied_value_is_sized_by_the_instance_it_is_copied_into() {
    let engine = load(
        r#"
spec bron

data per_doos: number
  -> minimum 0

data aantal: measure
  -> unit stuk: 1
  -> unit doos: per_doos
  -> minimum 0 stuk

data hoeveelheid: aantal
  -> with 2 doos

rule stuks:
  hoeveelheid as stuk as number


spec proef

uses a: bron
  -> with per_doos: 10

uses c: bron
  -> with per_doos: 100
  -> with hoeveelheid: a.hoeveelheid

rule bron_stuks:
  a.stuks

rule doel_stuks:
  c.stuks
"#,
    );
    let response = run(&engine, "proef", &[]);
    assert_eq!(read(&response, "bron_stuks"), "20");
    assert_eq!(read(&response, "doel_stuks"), "200");
}

/// `tarief` per stuk is sized by the weight the list writes on every row.
const STAP_PER_STUK: &str = r#"
spec stap

data gewicht: number
  -> minimum 0

data prijs: measure
  -> unit eur_per_kg: 1
  -> unit eur_per_stuk: per_stuk

data tarief: prijs

rule per_stuk:
  1 / gewicht

rule kosten:
  tarief as eur_per_kg as number


spec houder

data gewicht: number

uses stap
  -> with gewicht: gewicht

data stappen: stap list

rule totaal:
  stappen -> sum stappen.kosten
"#;

/// A template input typed by a named step: the value is copied into the row as written
/// and sized there, so the named step needs no weight of its own.
fn template(bound: &str) -> String {
    format!(
        r#"
{STAP_PER_STUK}

spec sjabloon

data uitslagkosten: uitslag.tarief{bound}

uses uitslag: stap
  -> with tarief: uitslagkosten

uses houder
  -> with stappen: uitslag


spec probe

uses s: sjabloon
  -> with houder.gewicht: 0.5

rule totaal:
  s.houder.totaal
"#
    )
}

#[test]
fn a_template_input_is_sized_in_the_row_it_is_copied_into() {
    let engine = load(&template(""));
    let response = run(&engine, "probe", &[("s.uitslagkosten", "2 eur_per_stuk")]);
    assert_eq!(read(&response, "totaal"), "4");
}

/// A bound other than 0 in a dynamic unit is checked with the sizes of the instance the
/// type belongs to: `uitslag`, which has no weight.
#[test]
fn a_bound_in_a_dynamic_unit_needs_the_sizes_of_its_type() {
    let engine = load(&template("\n  -> minimum 1 eur_per_kg"));
    let response = run(&engine, "probe", &[("s.uitslagkosten", "2 eur_per_stuk")]);
    assert_eq!(read(&response, "totaal"), "missing s.uitslag.gewicht");
}

// =============================================================================
// A list passed on
// =============================================================================

/// The rows of `h.stappen` are copies of the rows of `lijst`, and `houder` writes its
/// weight on each of them.
#[test]
fn rows_of_a_list_passed_on_take_what_the_receiving_list_writes() {
    let engine = load(
        r#"
spec stap

data gewicht: number

data tarief: number

rule kosten:
  tarief * gewicht


spec houder

data gewicht: number

uses stap
  -> with gewicht: gewicht

data stappen: stap list

rule totaal:
  stappen -> sum stappen.kosten


spec probe

uses stap

uses haven: stap
  -> with tarief: 4

data lijst: stap list
  -> with haven

uses h: houder
  -> with gewicht: 2
  -> with stappen: lijst

rule totaal:
  h.totaal
"#,
    );
    let response = run(&engine, "probe", &[]);
    assert_eq!(read(&response, "totaal"), "8");
}

// =============================================================================
// Rows a rule writes or appends
// =============================================================================

/// `order` writes `vat` on every row of `lines`, also on the rows a rule appends to it.
fn appended(row: &str) -> String {
    format!(
        r#"
spec line

data vat: number

data price: number

rule gross:
  price * vat


spec order

uses line
  -> with vat: 3

data lines: line list
  -> with price: 10

rule more:
  lines -> with {row}

rule total:
  more -> sum more.gross
"#
    )
}

#[test]
fn an_appended_row_takes_what_the_list_writes() {
    let engine = load(&appended("price: 5"));
    let response = run(&engine, "order", &[]);
    assert_eq!(read(&response, "total"), "45");
}

#[test]
fn an_appended_row_setting_what_the_list_writes_is_a_planning_error() {
    let message = load_err(&appended("price: 5, vat: 4"));
    assert!(message.contains("a value is filled once"), "got: {message}");
}

/// The rows of `catalog.rows` are copies holding `vat: 2`; `order` writes `vat` on every
/// row of `lines` again.
#[test]
fn a_rule_list_passed_into_a_list_that_writes_its_field_is_a_planning_error() {
    let message = load_err(
        r#"
spec line

data vat: number

data price: number

rule gross:
  price * vat


spec catalog

uses line

rule rows:
  line list -> with price: 10, vat: 2


spec order

uses line
  -> with vat: 3

data lines: line list

rule total:
  lines -> sum lines.gross


spec root

uses catalog

uses o: order
  -> with lines: catalog.rows

rule total:
  o.total
"#,
    );
    assert!(message.contains("a value is filled once"), "got: {message}");
}

/// The same for a data list: its rows hold `haven`'s `gewicht`, which `houder` writes too.
#[test]
fn a_list_passed_into_a_list_that_writes_its_field_is_a_planning_error() {
    let message = load_err(
        r#"
spec stap

data gewicht: number

data tarief: number


spec houder

data gewicht: number

uses stap
  -> with gewicht: gewicht

data stappen: stap list


spec probe

uses stap

uses haven: stap
  -> with tarief: 4
  -> with gewicht: 1

data lijst: stap list
  -> with haven

uses h: houder
  -> with gewicht: 2
  -> with stappen: lijst
"#,
    );
    assert!(message.contains("a value is filled once"), "got: {message}");
}

#[test]
fn an_instance_with_a_dynamic_pin_cannot_be_put_in_a_list() {
    let message = load_err(
        r#"
spec tarief 2020-01-01

data btw: number


spec houder 2020-01-01

uses tarief

data lijst: tarief list


spec root 2020-01-01

data peildatum: date

uses t: tarief
  -> effective peildatum

uses h: houder
  -> with lijst: t
"#,
    );
    assert!(
        message.contains("cannot seal `uses t` into a list: it uses `-> effective`"),
        "got: {message}"
    );
}
