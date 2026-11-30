//! `uses global x`: every `uses global x` that specs of one repository write names one
//! instance of `x` in the evaluated spec. `uses global x -> with f: v` writes `f` on that
//! instance, once; a second write is a planning error. Fields nothing writes are supplied
//! as evaluation data under `global.x.<field>`.

use indexmap::IndexMap;
use lemma::{DateTimeValue, Engine, EvaluateDataValue, RuleResult, SourceType};
use rust_decimal::Decimal;
use std::str::FromStr;

const SCALES: &str = r#"
spec scales

uses lemma units

data eur_usd_rate: number
  -> minimum 0

data pack_weight: units.mass
  -> minimum 0 gram

data money: measure
  -> unit eur: 1.00
  -> unit usd: eur_per_usd

data pack_mass: units.mass
  -> unit pack: pack_in_kilogram

data mass_price: measure
  -> unit eur_per_kg: eur/kilogram
  -> unit usd_per_kg: usd/kilogram
  -> unit eur_per_pack: eur/pack

rule eur_per_usd:
  1 / eur_usd_rate
  unless eur_usd_rate is 0
    then veto "The EUR/USD rate must be above 0"

rule pack_in_kilogram:
  pack_weight as kilogram as number
  unless pack_weight is 0 kilogram
    then veto "A pack weighs more than 0"


spec component

uses global scales

data price: scales.mass_price

rule price_per_pack:
  price as eur_per_pack


spec wrapping

uses global scales

data levy: scales.mass_price

rule levy_per_pack:
  levy as eur_per_pack
"#;

const ARTICLE: &str = r#"
spec article

uses global scales

uses filling: component
  -> with price: 3 usd_per_kg

uses box: wrapping
  -> with levy: 0.5 eur_per_kg

rule filling_per_pack:
  filling.price_per_pack

rule box_per_pack:
  box.levy_per_pack

rule pack_price:
  0.8566 eur_per_pack
"#;

const WEIGHT: (&str, &str) = ("global.scales.pack_weight", "260 gram");
const RATE: (&str, &str) = ("global.scales.eur_usd_rate", "1.25");

fn source(consumer: &str) -> String {
    format!("{SCALES}\n\n{consumer}")
}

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

fn measure(response: &lemma::Response, name: &str, unit: &str) -> Decimal {
    let result = rule(response, name);
    assert!(
        !result.vetoed,
        "{name} must not veto, got {:?}",
        result.veto_reason
    );
    *result
        .result
        .as_ref()
        .expect("value")
        .measure
        .as_ref()
        .expect("measure map")
        .get(unit)
        .unwrap_or_else(|| panic!("{name} has no {unit}"))
}

fn number(response: &lemma::Response, name: &str) -> Decimal {
    let result = rule(response, name);
    assert!(
        !result.vetoed,
        "{name} must not veto, got {:?}",
        result.veto_reason
    );
    result
        .result
        .as_ref()
        .expect("value")
        .number
        .expect("number")
}

fn dec(text: &str) -> Decimal {
    Decimal::from_str(text).expect("decimal literal")
}

#[test]
fn one_evaluation_value_reaches_every_global_slot() {
    let engine = load(&source(ARTICLE));
    let response = run(&engine, "article", &[WEIGHT, RATE]);
    assert_eq!(
        measure(&response, "filling_per_pack", "eur_per_pack"),
        dec("0.624")
    );
    assert_eq!(
        measure(&response, "box_per_pack", "eur_per_pack"),
        dec("0.13")
    );
}

#[test]
fn bare_dynamic_unit_resolves_through_the_global() {
    let engine = load(&source(ARTICLE));
    let response = run(&engine, "article", &[WEIGHT, RATE]);
    assert_eq!(
        measure(&response, "pack_price", "eur_per_pack"),
        dec("0.8566")
    );
    assert_eq!(
        measure(&response, "pack_price", "eur_per_kg"),
        dec("3.294615384615384615384615384")
    );
}

#[test]
fn show_lists_global_inputs_once_under_the_global_key() {
    let engine = load(&source(ARTICLE));
    let now = DateTimeValue::now();
    let show = engine.show(None, "article", Some(&now)).expect("show");
    let inputs: Vec<&String> = show.data.keys().collect();
    assert_eq!(
        inputs,
        vec!["global.scales.eur_usd_rate", "global.scales.pack_weight"]
    );
}

#[test]
fn missing_global_data_is_reported_under_the_global_key() {
    let engine = load(&source(ARTICLE));
    let response = run(&engine, "article", &[RATE]);
    let result = rule(&response, "box_per_pack");
    assert!(
        result.vetoed && result.is_missing_data(),
        "got {:?}",
        result.veto_reason
    );
    assert_eq!(
        result.missing_data(),
        vec!["global.scales.pack_weight".to_string()]
    );
}

#[test]
fn global_data_through_a_slot_path_is_rejected() {
    let engine = load(&source(ARTICLE));
    for key in ["filling.scales.eur_usd_rate", "scales.eur_usd_rate"] {
        let error = run_err(&engine, "article", &[(key, "2")]);
        assert!(
            error.contains(&format!(
                "data '{key}' is data of the global instance 'global.scales' (`uses global`)"
            )) && error.contains("supply it as 'global.scales.eur_usd_rate'"),
            "{key}: {error}"
        );
    }
}

/// A path through a global slot names the one global instance, so it writes on it.
#[test]
fn writing_through_a_global_slot_writes_the_one_global() {
    let consumer = ARTICLE.replace(
        "  -> with price: 3 usd_per_kg",
        "  -> with price: 3 usd_per_kg\n  -> with scales.eur_usd_rate: 2",
    );
    let engine = load(&source(&consumer));
    let response = run(&engine, "article", &[WEIGHT]);
    assert_eq!(
        measure(&response, "filling_per_pack", "eur_per_pack"),
        dec("0.39")
    );
    let error = run_err(&engine, "article", &[WEIGHT, RATE]);
    assert!(
        error.contains(
            "data 'global.scales.eur_usd_rate' is sealed by `uses -> with` and cannot be supplied at evaluate"
        ),
        "got: {error}"
    );
}

#[test]
fn a_provider_writes_its_fields_and_leaves_the_rest_to_evaluation_data() {
    let consumer = r#"
spec article

uses global kilo: scales
  -> with pack_weight: 1 kilogram

rule kilo_weight:
  kilo.pack_in_kilogram

rule kilo_price:
  2 kilo.mass_price.usd_per_kg as eur_per_kg
"#;
    let engine = load(&source(consumer));
    let response = run(&engine, "article", &[RATE]);
    assert_eq!(number(&response, "kilo_weight"), dec("1"));
    assert_eq!(measure(&response, "kilo_price", "eur_per_kg"), dec("1.6"));
    let now = DateTimeValue::now();
    let show = engine.show(None, "article", Some(&now)).expect("show");
    let inputs: Vec<&String> = show.data.keys().collect();
    assert_eq!(inputs, vec!["global.scales.eur_usd_rate"]);
    let error = run_err(&engine, "article", &[("kilo.eur_usd_rate", "2")]);
    assert!(
        error.contains("data 'kilo.eur_usd_rate' is data of the global instance 'global.scales' (`uses global`)")
            && error.contains("supply it as 'global.scales.eur_usd_rate'"),
        "got: {error}"
    );
}

/// The test spec pattern: the evaluated spec writes the globals that everything it uses reads.
const ARTICLE_TEST: &str = r#"
spec article_test

uses global scales
  -> with eur_usd_rate: 1.25
  -> with pack_weight: 260 gram

uses article

rule filling:
  article.filling_per_pack

rule box:
  article.box_per_pack

rule pack_price:
  0.8566 eur_per_pack
"#;

fn article_test() -> Engine {
    load(&format!("{}\n\n{ARTICLE}\n\n{ARTICLE_TEST}", SCALES))
}

#[test]
fn every_global_slot_reads_what_a_provider_writes() {
    let engine = article_test();
    let response = run(&engine, "article_test", &[]);
    assert_eq!(measure(&response, "filling", "eur_per_pack"), dec("0.624"));
    assert_eq!(measure(&response, "box", "eur_per_pack"), dec("0.13"));
    assert_eq!(
        measure(&response, "pack_price", "eur_per_kg"),
        dec("3.294615384615384615384615384")
    );
    let now = DateTimeValue::now();
    let show = engine.show(None, "article_test", Some(&now)).expect("show");
    assert!(
        show.data.is_empty(),
        "every global field is written: {:?}",
        show.data.keys().collect::<Vec<_>>()
    );
}

/// Evaluation data names the global by its own path, also for a field a provider writes.
#[test]
fn global_data_through_a_slot_path_is_rejected_when_a_provider_writes_it() {
    let engine = article_test();
    let key = "article.filling.scales.eur_usd_rate";
    let error = run_err(&engine, "article_test", &[(key, "2")]);
    assert!(
        error.contains(&format!(
            "data '{key}' is data of the global instance 'global.scales' (`uses global`)"
        )),
        "got: {error}"
    );
}

#[test]
fn global_key_of_a_written_field_is_sealed() {
    let engine = article_test();
    let error = run_err(
        &engine,
        "article_test",
        &[("global.scales.eur_usd_rate", "2")],
    );
    assert!(
        error.contains(
            "data 'global.scales.eur_usd_rate' is sealed by `uses -> with` and cannot be supplied at evaluate"
        ),
        "got: {error}"
    );
}

#[test]
fn a_provider_bound_to_a_rule_reads_data_its_parent_supplies() {
    let code = format!(
        "{SCALES}\n\n{}",
        r#"
spec box_test

uses lemma units

data piece_weight: units.mass

rule ce_weight:
  piece_weight * 2

uses global scales
  -> with pack_weight: ce_weight

uses box: wrapping
  -> with levy: 0.5 eur_per_kg

rule box_per_ce:
  box.levy_per_pack


spec bestelling

uses box_test
  -> with piece_weight: 130 gram

rule box_per_ce:
  box_test.box_per_ce
"#
    );
    let engine = load(&code);
    let parent = run(&engine, "bestelling", &[]);
    assert_eq!(measure(&parent, "box_per_ce", "eur_per_pack"), dec("0.13"));
    let alone = run(&engine, "box_test", &[("piece_weight", "65 gram")]);
    assert_eq!(measure(&alone, "box_per_ce", "eur_per_pack"), dec("0.065"));
}

const PORTIES: &str = r#"
spec porties

data aantal: number
  -> minimum 1


spec meting

uses global porties

rule n:
  porties.aantal


spec regel

uses global porties
  -> with aantal: 3

uses meting

rule n:
  meting.n
"#;

/// `uses regel` and the row copied from it are two instances of `regel`, and each writes
/// `aantal` on the one global instance: a value is written once.
#[test]
fn a_provider_in_several_instances_is_a_planning_error() {
    let code = format!(
        "{PORTIES}\n\n{}",
        r#"
spec order

uses regel

data lines: regel list
  -> with regel

rule binnen:
  lines -> sum lines.n
"#
    );
    let message = load_err(&code);
    assert!(message.contains("a value is filled once"), "got: {message}");
}

/// `heavy_filling` writes the weight on the one global instance: `box` reads it too, and
/// evaluation data cannot supply it.
#[test]
fn every_reader_reads_what_a_provider_writes() {
    let code = format!(
        "{SCALES}\n\n{}",
        r#"
spec heavy_filling

uses global scales
  -> with pack_weight: 1 kilogram

uses filling: component
  -> with price: 3 usd_per_kg

rule per_ce:
  filling.price_per_pack as eur_per_kg


spec bestelling

uses heavy_filling

uses box: wrapping
  -> with levy: 0.5 eur_per_kg

rule zwaar:
  heavy_filling.per_ce

rule box_per_ce:
  box.levy_per_pack
"#
    );
    let engine = load(&code);
    let response = run(&engine, "bestelling", &[RATE]);
    assert_eq!(measure(&response, "zwaar", "eur_per_kg"), dec("2.4"));
    assert_eq!(measure(&response, "box_per_ce", "eur_per_pack"), dec("0.5"));
    let error = run_err(&engine, "bestelling", &[RATE, WEIGHT]);
    assert!(
        error.contains(
            "data 'global.scales.pack_weight' is sealed by `uses -> with` and cannot be supplied at evaluate"
        ),
        "got: {error}"
    );
}

/// `article_test` writes the rate; writing it again through a path is a second write.
#[test]
fn writing_a_global_field_a_provider_writes_is_a_planning_error() {
    let code = format!(
        "{SCALES}\n\n{ARTICLE}\n\n{}\n\n\nspec buiten\n\nuses article_test\n  -> with scales.eur_usd_rate: 2\n",
        ARTICLE_TEST
    );
    let message = load_err(&code);
    assert!(message.contains("a value is filled once"), "got: {message}");
}

/// `test` and `heavy_filling` both write `pack_weight` on the one global instance.
#[test]
fn two_providers_writing_one_field_are_a_planning_error() {
    let code = format!(
        "{SCALES}\n\n{}",
        r#"
spec heavy_filling

uses global scales
  -> with pack_weight: 1 kilogram

uses filling: component
  -> with price: 3 usd_per_kg

rule per_ce:
  filling.price_per_pack as eur_per_kg


spec test

uses global scales
  -> with eur_usd_rate: 1.25
  -> with pack_weight: 260 gram

uses heavy_filling

rule zwaar:
  heavy_filling.filling.price_per_pack
"#
    );
    let message = load_err(&code);
    assert!(message.contains("a value is filled once"), "got: {message}");
}

/// `test` writes the rate and `heavy_filling` the weight: two fields of the one global
/// instance, each written once, read by every `uses global scales`.
#[test]
fn two_providers_writing_different_fields_fill_the_one_global() {
    let code = format!(
        "{SCALES}\n\n{}",
        r#"
spec heavy_filling

uses global scales
  -> with pack_weight: 1 kilogram

uses filling: component
  -> with price: 3 usd_per_kg

rule per_ce:
  filling.price_per_pack as eur_per_kg


spec test

uses global scales
  -> with eur_usd_rate: 1.25

uses heavy_filling

uses box: wrapping
  -> with levy: 0.5 eur_per_kg

rule zwaar:
  heavy_filling.filling.price_per_pack

rule box_per_ce:
  box.levy_per_pack

rule own_weight:
  scales.pack_in_kilogram
"#
    );
    let engine = load(&code);
    let response = run(&engine, "test", &[]);
    assert_eq!(number(&response, "own_weight"), dec("1"));
    assert_eq!(measure(&response, "zwaar", "eur_per_pack"), dec("2.4"));
    assert_eq!(measure(&response, "box_per_ce", "eur_per_pack"), dec("0.5"));
}
/// `scales` and `kilo` name the one global instance: both read the weight `kilo` writes.
#[test]
fn two_names_of_the_one_global_read_what_either_writes() {
    let consumer = ARTICLE.replace(
        "uses global scales\n",
        "uses global scales\n\nuses global kilo: scales\n  -> with pack_weight: 1 kilogram\n",
    );
    let engine = load(&source(&consumer));
    let response = run(&engine, "article", &[RATE]);
    assert_eq!(
        measure(&response, "filling_per_pack", "eur_per_pack"),
        dec("2.4")
    );
    assert_eq!(
        measure(&response, "box_per_pack", "eur_per_pack"),
        dec("0.5")
    );
}
#[test]
fn plain_uses_next_to_a_global_stays_its_own_instance() {
    let consumer = r#"
spec article

uses filling: component
  -> with price: 2 eur_per_kg

uses own: scales
  -> with pack_weight: 500 gram

rule filling_per_pack:
  filling.price_per_pack

rule own_weight:
  own.pack_in_kilogram
"#;
    let engine = load(&source(consumer));
    let response = run(&engine, "article", &[WEIGHT, RATE]);
    assert_eq!(
        measure(&response, "filling_per_pack", "eur_per_pack"),
        dec("0.52")
    );
    assert_eq!(number(&response, "own_weight"), dec("0.5"));
}

#[test]
fn list_rows_read_the_one_global() {
    let consumer = r#"
spec article

uses component

uses a: component
  -> with price: 2 eur_per_kg

uses b: component
  -> with price: 4 eur_per_kg

data lines: component list
  -> with a, b

rule total:
  lines -> sum lines.price_per_pack
"#;
    let engine = load(&source(consumer));
    let response = run(
        &engine,
        "article",
        &[("global.scales.pack_weight", "250 gram"), RATE],
    );
    assert_eq!(measure(&response, "total", "eur_per_pack"), dec("1.5"));
}

#[test]
fn a_spec_valued_rule_reads_the_one_global() {
    let consumer = r#"
spec bron

uses global scales

rule instantie:
  scales


spec article

uses global scales
  -> with pack_weight: 1 kilogram

uses bron

rule own_weight:
  scales.pack_in_kilogram

rule gekozen:
  bron.instantie

rule source_weight:
  gekozen.pack_in_kilogram
"#;
    let engine = load(&source(consumer));
    let response = run(&engine, "article", &[RATE]);
    assert_eq!(number(&response, "own_weight"), dec("1"));
    assert_eq!(number(&response, "source_weight"), dec("1"));
    let alone = engine
        .evaluate(
            None,
            "bron",
            Some(&DateTimeValue::now()),
            data(&[WEIGHT, RATE]),
            Some(&["instantie".to_string()]),
            false,
        )
        .expect("evaluation must succeed");
    assert!(!rule(&alone, "instantie").vetoed);
}

/// A provider cannot give each instance its own global: `a`, `b` and the rows copied from
/// them are instances of `regel`, and each writes `pack_weight` on the one global instance.
#[test]
fn a_provider_that_differs_per_instance_is_a_planning_error() {
    let code = format!(
        "{SCALES}\n\n{}",
        r#"
spec meting

uses global scales

rule kg:
  scales.pack_in_kilogram


spec regel

uses lemma units

data weight: units.mass

uses global scales
  -> with pack_weight: weight

uses meting

rule kg:
  meting.kg


spec order

uses regel

uses a: regel
  -> with weight: 2 kilogram

uses b: regel
  -> with weight: 500 gram

data lines: regel list
  -> with a, b

rule total:
  lines -> sum lines.kg
"#
    );
    let message = load_err(&code);
    assert!(message.contains("a value is filled once"), "got: {message}");
}
const LIBRARY: &str = r#"
spec rates

data usd_per_eur: number

rule eur_per_usd:
  1 / usd_per_eur


spec invoice

uses global rates

uses conversion: library conversion
  -> with amount_usd: 100

rule own:
  100 * rates.eur_per_usd

rule via_library:
  conversion.amount_eur


repo library

spec rates

data usd_per_eur: number

rule eur_per_usd:
  1 / usd_per_eur


spec conversion

uses global rates

data amount_usd: number

rule amount_eur:
  amount_usd * rates.eur_per_usd
"#;

#[test]
fn a_library_repository_keeps_its_own_global() {
    let engine = load(LIBRARY);
    let now = DateTimeValue::now();
    let show = engine.show(None, "invoice", Some(&now)).expect("show");
    let inputs: Vec<&String> = show.data.keys().collect();
    assert_eq!(
        inputs,
        vec![
            "global.rates.usd_per_eur",
            "library global.rates.usd_per_eur"
        ]
    );
    let response = run(
        &engine,
        "invoice",
        &[
            ("global.rates.usd_per_eur", "1.25"),
            ("library global.rates.usd_per_eur", "2"),
        ],
    );
    assert_eq!(number(&response, "own"), dec("80"));
    assert_eq!(number(&response, "via_library"), dec("50"));
}

#[test]
fn one_repository_naming_two_bodies_for_one_global_is_a_planning_error() {
    let code = LIBRARY.replace(
        "uses conversion: library conversion",
        "uses global library_rates: library rates\n\nuses conversion: library conversion",
    );
    let message = load_err(&code);
    assert!(
        message.contains(
            "`uses global` of 'global.rates' names rates in 'invoice' and library rates in 'invoice'; one global is one spec version"
        ),
        "got: {message}"
    );
}

const VERSIONED: &str = r#"
spec tarief

data btw: ratio


spec tarief 2026-01-01

data btw: ratio


spec regel_a

uses global tarief 2025-06-01

rule a:
  100 * tarief.btw


spec regel_b

uses global tarief PIN_B

rule b:
  100 * tarief.btw


spec bon 2026-06-01

uses regel_a

uses regel_b

rule a:
  regel_a.a

rule b:
  regel_b.b
"#;

#[test]
fn globals_pinned_to_one_version_share_it() {
    let engine = load(&VERSIONED.replace("PIN_B", "2025-01-01"));
    let at = DateTimeValue::from_str("2026-07-01").expect("date");
    let response = engine
        .evaluate(
            None,
            "bon",
            Some(&at),
            data(&[("global.tarief.btw", "21%")]),
            None,
            false,
        )
        .expect("evaluation must succeed");
    assert_eq!(number(&response, "a"), dec("21"));
    assert_eq!(number(&response, "b"), dec("21"));
}

#[test]
fn globals_pinned_to_different_versions_are_a_planning_error() {
    let message = load_err(&VERSIONED.replace("PIN_B", "2026-02-01"));
    assert!(
        message.contains("`uses global` of 'global.tarief' names tarief in")
            && message.contains("tarief 2026-01-01")
            && message.contains("one global is one spec version"),
        "got: {message}"
    );
}

/// Every `uses global x` of a repository names one spec version, so a global has one
/// instance: no pin chooses between versions, with or without a provider.
#[test]
fn a_global_takes_no_effective() {
    for provider in ["", "\n  -> with btw: 21%"] {
        let code = format!(
            "spec tarief 2020-01-01\n\ndata btw: ratio\n\n\nspec tarief 2023-01-01\n\ndata btw: ratio\n\n\nspec regel\n\ndata peildatum: date\n\nuses global tarief\n  -> effective peildatum{provider}\n\nrule btw:\n  tarief.btw\n"
        );
        let message = load_err(&code);
        assert!(
            message.contains("`uses global` takes no `-> effective`"),
            "got: {message}"
        );
    }
}

#[test]
fn global_is_a_reserved_word() {
    let as_data = load_err("spec s\n\ndata global: 5\n");
    assert!(
        as_data.contains("'global' is a reserved keyword"),
        "data: {as_data}"
    );
    let as_alias = load_err("spec t\n\ndata x: 1\n\n\nspec s\n\nuses global: t\n");
    assert!(
        as_alias.contains("'global' is a reserved keyword"),
        "alias: {as_alias}"
    );
}

/// `p` and the `uses global rates` inside `x` name the one global instance, so a bare
/// unit it sizes has one size.
#[test]
fn a_bare_unit_of_the_one_global_resolves() {
    let code = r#"
spec rates

data usd_per_eur: number
  -> minimum 0

data money: measure
  -> unit eur: 1
  -> unit usd: eur_per_usd

rule eur_per_usd:
  1 / usd_per_eur


spec x

uses global rates

data price: rates.money

rule price_usd:
  price as usd


spec s

uses global p: rates
  -> with usd_per_eur: 2

uses global x

rule bare:
  10 eur as usd
"#;
    let engine = load(code);
    let response = run(&engine, "s", &[]);
    assert_eq!(measure(&response, "bare", "usd"), dec("20"));
}

/// The provider fixture of the evaluation hang: `article` provides `scales` with the
/// weight of its `component`, and `component` reads that global for a price per
/// pack. The weight is plain data of `component`: no cycle.
const PROVIDER_FROM_BELOW: &str = r#"
spec scales

uses lemma units

data pack_weight: units.mass

data money: measure
  -> unit eur: 1.00

data pack_mass: units.mass
  -> unit pack: pack_in_kilogram

data mass_price: measure
  -> unit eur_per_kg: eur/kilogram
  -> unit eur_per_pack: eur/pack

rule pack_in_kilogram:
  pack_weight as kilogram as number


spec component

uses lemma units

uses global scales

data pack_net_weight: units.mass

data price: scales.mass_price

rule per_ce:
  price as eur_per_pack


spec article

uses global scales
  -> with pack_weight: component.pack_net_weight

uses component

rule per_ce:
  component.per_ce


spec test_article

uses article
  -> with component.pack_net_weight: 260 gram
  -> with component.price: 3 eur_per_kg

rule per_ce:
  article.per_ce
"#;

/// A provider wired to data of a spec below it, whose template has a unit scale read
/// through that provider, evaluates: entering the row does not depend on the row.
#[test]
fn a_provider_wired_to_data_below_it_evaluates() {
    let (loaded_sender, loaded) = std::sync::mpsc::channel();
    let (result_sender, result) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let engine = load(PROVIDER_FROM_BELOW);
        loaded_sender
            .send(())
            .expect("the test thread waits for the load");
        let response = run(&engine, "test_article", &[]);
        result_sender
            .send(measure(&response, "per_ce", "eur_per_pack"))
            .expect("the test thread waits for the result");
    });
    loaded.recv().expect("the spec loads");
    let per_ce = result
        .recv_timeout(std::time::Duration::from_millis(100))
        .expect("evaluation of test_article must finish");
    assert_eq!(per_ce, dec("0.78"));
}

/// The ambiguity error names each distinct instance of the declaring type once: the
/// routes that reach the one global are one candidate, and a plain `uses scales` (its
/// own instance) is named by its own route.
#[test]
fn an_ambiguous_unit_names_each_instance_once() {
    let code = format!(
        "{SCALES}\n\n{}",
        r#"
spec processing

uses scales

data tarief: scales.mass_price


spec bon

uses global scales

uses filling: component
  -> with price: 3 usd_per_kg

uses box: wrapping
  -> with levy: 0.5 eur_per_kg

uses processing

rule pack_price:
  0.8566 eur_per_pack
"#
    );
    let message = load_err(&code);
    let list = message
        .split("Write one of: ")
        .nth(1)
        .unwrap_or_else(|| panic!("an ambiguity error lists candidates, got: {message}"));
    let candidates: Vec<&str> = list
        .split(" Valid units")
        .next()
        .expect("BUG: split yields a first part")
        .split(" (in spec")
        .next()
        .expect("BUG: split yields a first part")
        .split(", ")
        .map(|candidate| {
            candidate
                .split_whitespace()
                .next()
                .expect("BUG: a listed candidate is not empty")
        })
        .collect();
    assert!(
        candidates
            .iter()
            .any(|candidate| candidate.starts_with("processing.scales.")),
        "the plain `uses scales` in `processing` is its own instance: {candidates:?}"
    );
    assert!(
        candidates
            .iter()
            .any(|candidate| candidate.starts_with("scales.")),
        "the global is named by this spec's own route: {candidates:?}"
    );
    assert!(
        !candidates
            .iter()
            .any(|candidate| candidate.starts_with("filling.") || candidate.starts_with("box.")),
        "`filling` and `box` reach the same global as `scales`: {candidates:?}"
    );
}

/// A provider wired to a slot below it whose own type carries the unit the provided
/// field sizes is a real cycle: reading the slot needs the scale, and the scale reads
/// the slot. Planning rejects it.
#[test]
fn a_provider_wired_to_a_slot_its_unit_sizes_is_a_planning_cycle() {
    let code = PROVIDER_FROM_BELOW.replace(
        "data pack_net_weight: units.mass",
        "data pack_net_weight: scales.pack_mass",
    );
    let message = load_err(&code);
    assert!(
        message.contains("Circular dependency"),
        "a provider wire into the slot its own unit reads is a cycle, got: {message}"
    );
}

/// Rows read a global; whatever reads the rows needs it, once, at the top.
const ROWS_READING_A_GLOBAL: &str = r#"
spec settings

data factor: number


spec line

uses global settings

data amount: number

data parts: line list

rule total:
  amount * settings.factor + (parts -> sum parts.total)


spec sheet

uses line

data lines: line list

rule overall:
  lines -> sum lines.total

rule line_count:
  lines -> count
"#;

fn show_of(code: &str, spec: &str) -> lemma::Show {
    load(code)
        .show(None, spec, Some(&DateTimeValue::now()))
        .expect("show")
}

fn needed_by(show: &lemma::Show, key: &str) -> Vec<String> {
    show.data
        .get(key)
        .unwrap_or_else(|| panic!("'{key}' is not listed: {:?}", show.data.keys()))
        .needed_by_rules
        .clone()
}

#[test]
fn show_lists_a_global_that_only_request_rows_read() {
    let show = show_of(ROWS_READING_A_GLOBAL, "sheet");
    assert_eq!(needed_by(&show, "global.settings.factor"), ["overall"]);
    let inputs: Vec<&String> = show.data.keys().collect();
    assert_eq!(inputs, ["lines", "global.settings.factor"]);
}

#[test]
fn show_lists_a_global_that_rows_of_rows_read() {
    let code = ROWS_READING_A_GLOBAL.to_string()
        + r#"

spec binder

uses sheet

data sheets: sheet list

rule binder_total:
  sheets -> sum sheets.overall
"#;
    assert_eq!(
        needed_by(&show_of(&code, "binder"), "global.settings.factor"),
        ["binder_total"]
    );
}

#[test]
fn show_lists_a_global_read_through_a_rule_of_an_import() {
    let code = ROWS_READING_A_GLOBAL.to_string()
        + r#"

spec report

uses sheet

rule doubled:
  sheet.overall * 2
"#;
    let needed = needed_by(&show_of(&code, "report"), "global.settings.factor");
    assert!(needed.contains(&"doubled".to_string()), "got {needed:?}");
}

#[test]
fn show_lists_a_global_a_member_read_of_a_request_row_needs() {
    let code = ROWS_READING_A_GLOBAL.to_string()
        + r#"

spec opening

uses line

data lines: line list

rule amount:
  (lines -> first).total
"#;
    assert_eq!(
        needed_by(&show_of(&code, "opening"), "global.settings.factor"),
        ["amount"]
    );
}

#[test]
fn show_lists_what_a_provider_reads_for_request_rows() {
    let code = ROWS_READING_A_GLOBAL.to_string()
        + r#"

spec office

uses global settings
  -> with factor: own_factor

uses line

data own_factor: number

data lines: line list

rule overall:
  lines -> sum lines.total
"#;
    let show = show_of(&code, "office");
    assert!(needed_by(&show, "own_factor").contains(&"overall".to_string()));
    assert!(!show.data.contains_key("global.settings.factor"));
}

#[test]
fn show_lists_a_global_scale_of_a_unit_request_rows_read() {
    let code = r#"
spec scales

data laps_per_meter: number

data distance: measure
  -> unit meter: 1
  -> unit lap: meter_per_lap

rule meter_per_lap:
  1 / laps_per_meter


spec line

uses global scales

data amount: scales.distance

rule doubled:
  amount * 2


spec sheet

uses line

data lines: line list

rule overall:
  lines -> sum lines.doubled
"#;
    assert_eq!(
        needed_by(&show_of(code, "sheet"), "global.scales.laps_per_meter"),
        ["overall"]
    );
}

#[test]
fn every_key_missing_data_names_is_listed_in_show() {
    let engine = load(ROWS_READING_A_GLOBAL);
    let now = DateTimeValue::now();
    let rows = EvaluateDataValue::List(vec![EvaluateDataValue::Map(IndexMap::from([(
        "amount".to_string(),
        EvaluateDataValue::string("3"),
    )]))]);
    let response = engine
        .evaluate(
            None,
            "sheet",
            Some(&now),
            IndexMap::from([("lines".to_string(), rows)]),
            None,
            false,
        )
        .expect("evaluation must succeed");
    let show = engine.show(None, "sheet", Some(&now)).expect("show");
    for result in response.results.values() {
        for key in result.missing_data() {
            assert!(show.data.contains_key(key), "'{key}' is not in Show");
        }
    }
    assert!(!rule(&response, "overall").missing_data().is_empty());
}

#[test]
fn the_row_schema_has_no_global_key() {
    let engine = load(ROWS_READING_A_GLOBAL);
    let show = engine
        .show(None, "sheet", Some(&DateTimeValue::now()))
        .expect("show");
    let document = lemma::api::show_document(&engine, &show);
    let text = serde_json::to_string(&document["$defs"]).expect("json");
    assert!(
        !text.contains("global."),
        "a row names a global key: {text}"
    );
    assert!(document["properties"]["global.settings.factor"].is_object());
}

// =============================================================================
// What a provider reads, when rows read the global
// =============================================================================

const PROVIDED: &str = r#"
spec deep

data q: number

rule level:
  q + 1


spec settings

uses deep

data factor: number

data other: number

rule both:
  factor + other

rule level:
  deep.level


spec more

data n: number

rule next:
  n + 1

rule same:
  next + 0


spec line

uses global settings

data amount: number

rule by_factor:
  amount * settings.factor

rule by_both:
  amount * settings.both

rule by_level:
  amount * settings.level


spec sheet

uses line

data lines: line list

rule by_factor:
  lines -> sum lines.by_factor

rule by_both:
  lines -> sum lines.by_both

rule by_level:
  lines -> sum lines.by_level

"#;

/// Evaluation data: one row `lines.1` with `amount` 1.
fn one_line() -> IndexMap<String, EvaluateDataValue> {
    let row = EvaluateDataValue::Map(IndexMap::from([(
        "amount".to_string(),
        EvaluateDataValue::string("1"),
    )]));
    IndexMap::from([("lines".to_string(), EvaluateDataValue::List(vec![row]))])
}

/// `key` is what rule `r` of `main`, with `provider`, misses over one request row, and
/// Show lists it with `r` as its reader.
fn assert_provider_data_is_listed(provider: &str, member: &str, key: &str) {
    for (body, rows) in [
        (
            format!("uses line\n\ndata lines: line list\n\nrule r:\n  lines -> sum lines.{member}\n"),
            one_line(),
        ),
        (
            format!("uses line\n\ndata lines: line list\n\nrule r:\n  (lines -> first).{member}\n"),
            one_line(),
        ),
        (
            format!("uses line\n\ndata lines: line list\n\nrule r:\n  lines -> where {member} > 0 -> count\n"),
            one_line(),
        ),
        (
            format!("uses sheet\n\ndata sheets: sheet list\n\nrule r:\n  sheets -> sum sheets.{member}\n"),
            IndexMap::from([(
                "sheets".to_string(),
                EvaluateDataValue::List(vec![EvaluateDataValue::Map(one_line())]),
            )]),
        ),
    ] {
        let code = format!("{PROVIDED}\nspec main\n\n{provider}\n{body}");
        let engine = load(&code);
        let now = DateTimeValue::now();
        let response = engine
            .evaluate(None, "main", Some(&now), rows, Some(&["r".to_string()]), false)
            .expect("evaluation must succeed");
        assert_eq!(rule(&response, "r").missing_data(), [key], "{body}");
        let readers = needed_by(&show_of(&code, "main"), key);
        assert!(readers.contains(&"r".to_string()), "{body}: {readers:?}");
    }
}

#[test]
fn show_lists_a_provider_field_bound_to_data() {
    assert_provider_data_is_listed(
        "uses global settings\n  -> with factor: own\n  -> with other: 1\n\ndata own: number\n",
        "by_factor",
        "own",
    );
}

#[test]
fn show_lists_a_provider_field_bound_to_a_rule() {
    assert_provider_data_is_listed(
        "uses global settings\n  -> with factor: own_factor\n  -> with other: 1\n\ndata own: number\n\nrule own_factor:\n  own + 1\n",
        "by_both",
        "own",
    );
}

#[test]
fn show_lists_a_provider_field_bound_to_data_of_an_import() {
    assert_provider_data_is_listed(
        "uses more\n\nuses global settings\n  -> with factor: more.n\n  -> with other: 1\n",
        "by_factor",
        "more.n",
    );
}

#[test]
fn show_lists_a_provider_field_bound_to_a_rule_of_an_import() {
    assert_provider_data_is_listed(
        "uses more\n\nuses global settings\n  -> with factor: more.next\n  -> with other: 1\n",
        "by_both",
        "more.n",
    );
}

#[test]
fn show_lists_a_provider_field_bound_to_a_rule_over_rules_of_an_import() {
    assert_provider_data_is_listed(
        "uses more\n\nuses global settings\n  -> with factor: more.same\n  -> with other: 1\n",
        "by_factor",
        "more.n",
    );
}

#[test]
fn show_lists_a_provider_field_bound_to_data_of_another_global() {
    assert_provider_data_is_listed(
        "uses global more\n\nuses global settings\n  -> with factor: more.n\n  -> with other: 1\n",
        "by_factor",
        "global.more.n",
    );
}

#[test]
fn show_lists_a_provider_field_bound_to_a_rule_of_another_global() {
    assert_provider_data_is_listed(
        "uses global more\n\nuses global settings\n  -> with factor: more.next\n  -> with other: 1\n",
        "by_factor",
        "global.more.n",
    );
}

#[test]
fn show_lists_a_provider_field_of_an_import_of_the_global() {
    assert_provider_data_is_listed(
        "uses global settings\n  -> with deep.q: own\n\ndata own: number\n",
        "by_level",
        "own",
    );
}

// =============================================================================
// Missing data of a provider bound to a rule of an import
// =============================================================================

fn assert_missing_through_import(uses: &str, expected: &str) {
    let engine = load(&format!(
        "{PROVIDED}\nspec main\n\n{uses}\nuses line\n  -> with amount: 3\n\nrule r:\n  line.by_factor\n"
    ));
    assert_eq!(
        rule(&run(&engine, "main", &[]), "r").missing_data(),
        [expected]
    );
}

#[test]
fn an_import_reading_a_provider_bound_to_a_rule_of_an_import_misses_its_data() {
    assert_missing_through_import(
        "uses more\n\nuses global settings\n  -> with factor: more.next\n",
        "more.n",
    );
}

#[test]
fn an_import_reading_a_provider_bound_to_a_rule_of_a_global_misses_its_data() {
    assert_missing_through_import(
        "uses global more\n\nuses global settings\n  -> with factor: more.next\n",
        "global.more.n",
    );
}

// =============================================================================
// Rows that read a provided global, as a result
// =============================================================================

/// A rule that yields the rows gives them, with the provided factor in their rules.
fn assert_rows_as_result(provider: &str, pairs: &[(&str, &str)], by_factor: &str) {
    for yields in ["rows", "rows -> first", "rows -> where amount > 0"] {
        let engine = load(&format!(
            "{PROVIDED}\nspec main\n\n{provider}\nuses line\n\ndata rows: line list\n  -> with amount: 3\n\nrule r:\n  {yields}\n"
        ));
        let response = run(&engine, "main", pairs);
        let result = rule(&response, "r");
        assert!(!result.vetoed, "{yields}: {:?}", result.veto_reason);
        let json = serde_json::to_string(&lemma::api::Response::from(&response)).expect("json");
        assert!(
            json.contains(&format!("\"number\":\"{by_factor}\"")),
            "{yields}: {json}"
        );
    }
}

#[test]
fn rows_as_result_with_a_provider_bound_to_a_literal() {
    assert_rows_as_result(
        "uses global settings\n  -> with factor: 2\n  -> with other: 1\n  -> with deep.q: 1\n",
        &[],
        "6",
    );
}

#[test]
fn rows_as_result_with_a_provider_bound_to_data() {
    assert_rows_as_result(
        "uses global settings\n  -> with factor: own\n  -> with other: 1\n  -> with deep.q: 1\n\ndata own: number\n",
        &[("own", "2")],
        "6",
    );
}

#[test]
fn rows_as_result_with_a_provider_bound_to_a_rule() {
    assert_rows_as_result(
        "uses global settings\n  -> with factor: own_factor\n  -> with other: 1\n  -> with deep.q: 1\n\ndata own: number\n\nrule own_factor:\n  own + 1\n",
        &[("own", "1")],
        "6",
    );
}

#[test]
fn rows_as_result_with_a_provider_bound_to_data_of_an_import() {
    assert_rows_as_result(
        "uses more\n\nuses global settings\n  -> with factor: more.n\n  -> with other: 1\n  -> with deep.q: 1\n",
        &[("more.n", "2")],
        "6",
    );
}

#[test]
fn rows_as_result_with_a_provider_bound_to_a_rule_of_an_import() {
    assert_rows_as_result(
        "uses more\n\nuses global settings\n  -> with factor: more.next\n  -> with other: 1\n  -> with deep.q: 1\n",
        &[("more.n", "1")],
        "6",
    );
}

#[test]
fn rows_as_result_with_a_provider_that_leaves_a_field_to_the_global() {
    assert_rows_as_result(
        "uses global settings\n  -> with factor: 2\n",
        &[
            ("global.settings.other", "1"),
            ("global.settings.deep.q", "1"),
        ],
        "6",
    );
}

/// The rules of the rows miss what the provider reads, named in the evaluated spec.
#[test]
fn rows_as_result_with_a_provider_that_misses_data() {
    for (provider, key) in [
        ("uses global settings\n  -> with factor: own\n\ndata own: number\n", "own"),
        (
            "uses global settings\n  -> with factor: own_factor\n\ndata own: number\n\nrule own_factor:\n  own + 1\n",
            "own",
        ),
        ("uses more\n\nuses global settings\n  -> with factor: more.n\n", "more.n"),
        ("uses more\n\nuses global settings\n  -> with factor: more.next\n", "more.n"),
    ] {
        let engine = load(&format!(
            "{PROVIDED}\nspec main\n\n{provider}\nuses line\n\ndata rows: line list\n  -> with amount: 3\n\nrule r:\n  rows\n"
        ));
        let response = run(&engine, "main", &[]);
        let json = serde_json::to_value(lemma::api::Response::from(&response)).expect("json");
        assert_eq!(
            json["results"]["r"]["list"][0]["spec"]["rules"]["by_factor"]["veto_reason"],
            serde_json::json!(format!("Required data '{key}' was not provided.")),
            "{provider}: {json}"
        );
    }
}

/// Rows of the spec's own type: a rule that reads them needs what the rows' rules read
/// outside the rows, and not what the rows hold themselves.
#[test]
fn show_lists_what_rows_of_the_own_spec_read_outside_themselves() {
    let code = r#"
spec settings

data factor: number


spec scale

data size: number


spec main

uses global settings

uses scale

data amount: number

data parts: main list

rule scaled:
  amount * settings.factor

rule sized:
  scale.size

rule by_sum:
  parts -> sum parts.scaled

rule by_member:
  (parts -> first).scaled

rule by_size:
  parts -> sum parts.sized

rule by_import:
  (parts -> first).scale.size
"#;
    let show = show_of(code, "main");
    assert_eq!(
        needed_by(&show, "global.settings.factor"),
        ["by_member", "by_sum", "scaled"]
    );
    assert_eq!(needed_by(&show, "scale.size"), ["sized"]);
    assert_eq!(needed_by(&show, "amount"), ["scaled"]);
}

#[test]
fn a_provider_bound_to_a_rule_over_rows_that_read_it_is_a_planning_cycle() {
    for rule in [
        "lines -> sum lines.by_factor",
        "(lines -> first).by_factor",
        "lines -> where by_factor > 0 -> count",
    ] {
        let message = load_err(&format!(
            "{PROVIDED}\nspec main\n\nuses global settings\n  -> with factor: whole\n\nuses line\n\ndata lines: line list\n\nrule whole:\n  {rule}\n"
        ));
        assert!(
            message.contains("Circular dependency (rules: whole)"),
            "{rule}: {message}"
        );
    }
}
