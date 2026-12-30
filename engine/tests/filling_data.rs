#![cfg(feature = "compiler")]
//! Named instances, configured rows and unit ownership from 0.11.5.
use lemma_engine::{Answer, Data, Engine};

fn load(code: &str) -> Engine {
    let mut engine = Engine::new();
    engine.load(code).unwrap();
    engine
}
fn load_err(code: &str) -> String {
    load(code)
        .validate()
        .expect_err("invalid composition")
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ")
}
fn data(pairs: &[(&str, &str)]) -> Data {
    let mut data = Data::new();
    for &(k, v) in pairs {
        if let Ok(n) = v.parse::<i64>() {
            data.insert(k, n);
        } else {
            data.insert(k, v.to_owned());
        }
    }
    data
}
fn run(engine: &Engine, spec: &str, pairs: &[(&str, &str)]) -> Answer {
    engine.evaluate(spec, "2026", "2026", data(pairs)).unwrap()
}
fn read(response: &Answer, name: &str) -> String {
    response[name]
        .format()
        .map(str::to_owned)
        .unwrap_or_else(|| format!("missing {}", response[name].open().paths().join(", ")))
}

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
  -> add a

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
    let error = engine
        .evaluate("houder", "2026", "2026", data(&[("stappen.1.bedrag", "9")]))
        .err()
        .expect("sealed field");
    assert!(
        matches!(
            error,
            lemma_engine::Error::Input(_)
                | lemma_engine::Error::UnknownInput {
                    path: _,
                    suggestion: None
                }
        ),
        "{error}"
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
    let code = r#"
spec bron

data per_doos: number
  -> minimum 0

data aantal: measure
  -> unit stuk: 1
  -> unit doos: per_doos
  -> minimum 0 stuk

data hoeveelheid: aantal
  -> default 2 doos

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
"#;
    let engine = load(code);
    let response = run(&engine, "proef", &[("a.hoeveelheid", "3 doos")]);
    assert_eq!(read(&response, "bron_stuks"), "30");
    assert_eq!(read(&response, "doel_stuks"), "300");
    let response = run(&engine, "proef", &[("a.hoeveelheid", "3 stuk")]);
    assert_eq!(read(&response, "doel_stuks"), "3");
    let checked = load(&code.replace(
        "-> default 2 doos",
        "-> minimum 1 stuk\n  -> default 2 doos",
    ));
    let response = run(&checked, "proef", &[]);
    assert_eq!(read(&response, "doel_stuks"), "200");
    for (body, expected) in [
        ("hoeveelheid", "200"),
        ("2 doos", "200"),
        ("2 doos\n  unless per_doos is 10 then 3 doos", "300"),
        ("2 doos\n  unless per_doos is 10 then 3 stuk", "3"),
    ] {
        let rules = code
            .replace("rule stuks:", &format!("rule order: {body}\nrule stuks:"))
            .replace("hoeveelheid: a.hoeveelheid", "hoeveelheid: a.order");
        let answer = run(&load(&rules), "proef", &[]);
        assert_eq!(read(&answer, "doel_stuks"), expected, "{body}");
    }
    let fixed = code.replace(
        "uses a: bron",
        "uses a: bron\n  -> with hoeveelheid: 3 a.doos",
    );
    let reversed=fixed.replace("uses a: bron\n  -> with hoeveelheid: 3 a.doos\n  -> with per_doos: 10","").replace("rule bron_stuks:","uses a: bron\n  -> with hoeveelheid: 3 a.doos\n  -> with per_doos: 10\nrule bron_stuks:");
    for source in [fixed, reversed] {
        let response = run(&load(&source), "proef", &[]);
        assert_eq!(read(&response, "bron_stuks"), "30");
        assert_eq!(read(&response, "doel_stuks"), "300");
    }
    let chained=code.replace("rule doel_stuks:\n  c.stuks","uses d: bron\n  -> with per_doos: 4\n  -> with hoeveelheid: c.hoeveelheid\nrule doel_stuks: d.stuks");
    let response = run(&load(&chained), "proef", &[("a.hoeveelheid", "3 doos")]);
    assert_eq!(read(&response, "doel_stuks"), "12");
    let unscaled = load(&code.replace("-> with per_doos: 100", ""));
    let response = run(&unscaled, "proef", &[]);
    assert_eq!(read(&response, "doel_stuks"), "missing c.per_doos");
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
  -> add haven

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
  -> add price: 10

rule more:
  lines -> add {row}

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
  line list -> add price: 10, vat: 2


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
  -> add haven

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

#[test]
fn a_named_row_passed_to_an_import_inherits_the_source_input() {
    let engine = load(
        "spec employee
data salary: number
spec payroll
uses employee
data staff: employee list
rule total: staff -> sum salary
spec employer
uses ada: employee
uses payroll -> with staff: ada
rule paid: payroll.total",
    );
    let missing = run(&engine, "employer", &[]);
    assert_eq!(read(&missing, "paid"), "missing ada.salary");
    let paid = run(&engine, "employer", &[("ada.salary", "3200")]);
    assert_eq!(read(&paid, "paid"), "3200");
}

#[test]
fn copied_and_inline_rows_size_a_compound_unit_at_the_receiving_rate() {
    let code = r#"
spec line
data exchange: number
data money: measure
  -> unit eur: 1
  -> unit usd: exchange
data mass: measure
  -> unit kilogram: 1
data price: measure
  -> unit eur_per_kg: eur/kilogram
  -> unit usd_per_kg: usd/kilogram
data charge: price
rule cost: charge as eur_per_kg as number

spec order
uses line
  -> with exchange: 2
uses original: line
data items: line list
  -> add original
rule total: items -> sum cost
rule source: original.cost
"#;
    let engine = load(code);
    let response = run(
        &engine,
        "order",
        &[
            ("original.charge", "3 usd_per_kg"),
            ("original.exchange", "4"),
        ],
    );
    assert_eq!(read(&response, "source"), "12");
    assert_eq!(read(&response, "total"), "6");
    let response = run(
        &engine,
        "order",
        &[
            ("original.charge", "3 usd_per_kg"),
            ("items.1.charge", "5 usd_per_kg"),
        ],
    );
    assert_eq!(read(&response, "total"), "10");
    let configured = load(&code.replace(
        "uses line\n  -> with exchange: 2",
        "data rate: number\nuses line\n  -> with exchange: rate",
    ));
    let response = run(
        &configured,
        "order",
        &[("rate", "3"), ("items.1.charge", "5 usd_per_kg")],
    );
    assert_eq!(read(&response, "total"), "15");
    let response = run(
        &configured,
        "order",
        &[("rate", "3"), ("original.charge", "5 usd_per_kg")],
    );
    assert_eq!(read(&response, "total"), "15");
    let response = run(&configured, "order", &[("items.1.charge", "5 usd_per_kg")]);
    assert_eq!(read(&response, "total"), "missing rate");
    let response = run(&configured, "order", &[("items.1.charge", "5 eur_per_kg")]);
    assert_eq!(read(&response, "total"), "5");
    let inline = load(&code.replace("-> with original", "-> with charge: original.charge"));
    let response = run(
        &inline,
        "order",
        &[
            ("original.charge", "3 usd_per_kg"),
            ("original.exchange", "4"),
        ],
    );
    assert_eq!(read(&response, "total"), "6");
}
