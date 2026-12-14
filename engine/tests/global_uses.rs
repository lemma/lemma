//! Repository inputs are shared by declaration and version. Bindings belong to a branch.

use lemma_engine::{data, InputValue};

include!("support/unavailable.rs");
#[path = "support/document.rs"]
pub mod document;

unavailable! { fixtures;
use indexmap::IndexMap;
use lemma::{DateTimeValue, Engine, EvaluateDataValue, RuleResult, SourceType};
use rust_decimal::Decimal;
use std::str::FromStr;
}

const SCALES: &str = r#"
global spec scales

uses lemma std

data eur_usd_rate: number
  -> minimum 0

data pack_weight: std.mass
  -> minimum 0 gram

data money: measure
  -> unit eur: 1.00
  -> unit usd: eur_per_usd

data pack_mass: std.mass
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

uses scales

data price: scales.mass_price

rule price_per_pack:
  price as eur_per_pack


spec wrapping

uses scales

data levy: scales.mass_price

rule levy_per_pack:
  levy as eur_per_pack
"#;

const ARTICLE: &str = r#"
spec article

uses scales

uses filling: component
  -> with price: 3 scales.mass_price.usd_per_kg

uses box: wrapping
  -> with levy: 0.5 scales.mass_price.eur_per_kg

rule filling_per_pack:
  filling.price_per_pack

rule box_per_pack:
  box.levy_per_pack

rule pack_price:
  0.8566 scales.mass_price.eur_per_pack
"#;

unavailable! { fixtures;
const WEIGHT: (&str, &str) = ("scales.pack_weight", "260 gram");
const RATE: (&str, &str) = ("scales.eur_usd_rate", "1.25");
}

fn source(consumer: &str) -> String {
    format!("{SCALES}\n\n{consumer}")
}

unavailable! { fixtures;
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
}
unavailable! { "Formatted rule result strings";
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
}

unavailable! { "Formatted rule result strings";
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
}

unavailable! { "Resolved spec, dependency and constraint inspection";
#[test]
fn show_lists_global_inputs_once_under_the_global_key() {
    let engine = load(&source(ARTICLE));
    let now = DateTimeValue::now();
    let show = engine.show(None, "article", Some(&now)).expect("show");
    let inputs: Vec<&String> = show.data.keys().collect();
    assert_eq!(
        inputs,
        vec!["scales.eur_usd_rate", "scales.pack_weight"]
    );
}
}

unavailable! { "Per-rule missing input enumeration";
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
        vec!["scales.pack_weight".to_string()]
    );
}
}

#[test]
fn global_data_through_a_slot_path_is_rejected() {
    let engine = document::load_ok(source(ARTICLE));
    let plan = engine.plan("article", "2026").unwrap();
    for key in ["filling.scales.eur_usd_rate", "box.scales.eur_usd_rate"] {
        let mut inputs = lemma_engine::Data::new();
        inputs.insert(key, 2);
        assert!(
            matches!(
                plan.evaluate(inputs),
                Err(lemma_engine::Error::Input(_) | lemma_engine::Error::InvalidPath(_))
            ),
            "{key}"
        );
    }
    let a = plan.evaluate(data! {"scales.eur_usd_rate":2}).unwrap();
    assert!(!a["filling_per_pack"]
        .needed()
        .contains("scales.eur_usd_rate"));
}

#[test]
fn binding_through_a_global_slot_is_local() {
    let consumer = ARTICLE.replace(
        "  -> with price: 3 scales.mass_price.usd_per_kg",
        "  -> with price: 3 scales.mass_price.usd_per_kg\n  -> with scales.eur_usd_rate: 2",
    );
    let engine = document::load_ok(source(&consumer));
    let a = engine.evaluate("article", "2026", data! {}).unwrap();
    assert_eq!(a.get("filling.scales.eur_usd_rate").unwrap(), 2);
    assert!(a
        .get("box.scales.eur_usd_rate")
        .unwrap()
        .needed()
        .contains("scales.eur_usd_rate"));
}

unavailable! { "Resolved spec, dependency and constraint inspection";
#[test]
fn a_provider_binds_its_own_data_and_reads_the_rest_from_the_global() {
    let consumer = r#"
spec article

uses kilo: scales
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
    assert_eq!(inputs, vec!["scales.eur_usd_rate"]);
    let error = run_err(&engine, "article", &[("kilo.eur_usd_rate", "2")]);
    assert!(
        error.contains("data 'kilo.eur_usd_rate' is sealed by `uses -> with`"),
        "got: {error}"
    );
}
}

// Forward the test values to each branch that participates in the calculation.

const ARTICLE_TEST: &str = r#"
spec article_test

uses lemma std
uses scales
  -> with eur_usd_rate: 1.25
  -> with pack_weight: 260 std.mass.gram

uses article
  -> with scales.eur_usd_rate: scales.eur_usd_rate
  -> with scales.pack_weight: scales.pack_weight
  -> with filling.scales.eur_usd_rate: scales.eur_usd_rate
  -> with filling.scales.pack_weight: scales.pack_weight
  -> with box.scales.eur_usd_rate: scales.eur_usd_rate
  -> with box.scales.pack_weight: scales.pack_weight

rule filling:
  article.filling_per_pack

rule box:
  article.box_per_pack

rule pack_price:
  0.8566 scales.mass_price.eur_per_pack
"#;

unavailable! { fixtures;
fn article_test() -> Engine {
    load(&format!("{}\n\n{ARTICLE}\n\n{ARTICLE_TEST}", SCALES))
}
}
unavailable! { "Per-document planning and dependency sources";
#[test]
fn a_provider_reaches_every_global_slot_below_it() {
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
        "every global field is provided: {:?}",
        show.data.keys().collect::<Vec<_>>()
    );
}
}

unavailable! { "Per-document planning and dependency sources";
#[test]
fn global_data_through_a_slot_under_a_provider_is_sealed() {
    let engine = article_test();
    let error = run_err(
        &engine,
        "article_test",
        &[("article.filling.scales.eur_usd_rate", "2")],
    );
    assert!(
        error.contains(
            "data 'article.filling.scales.eur_usd_rate' is sealed: `uses scales -> with` in 'article_test' provides the global it names"
        ),
        "got: {error}"
    );
}
}

unavailable! { "Per-document planning and dependency sources";
#[test]
fn global_key_of_a_field_every_route_has_provided_is_sealed() {
    let engine = article_test();
    let error = run_err(
        &engine,
        "article_test",
        &[("scales.eur_usd_rate", "2")],
    );
    assert!(
        error.contains(
            "data 'scales.eur_usd_rate' is sealed: `uses scales -> with` in 'article_test' provides the global it names"
        ),
        "got: {error}"
    );
}
}

unavailable! { "Formatted rule result strings";
#[test]
fn a_provider_bound_to_a_rule_reads_data_its_parent_supplies() {
    let code = format!(
        "{SCALES}\n\n{}",
        r#"
spec box_test

uses lemma std

data piece_weight: std.mass

rule ce_weight:
  piece_weight * 2

uses scales
  -> with pack_weight: ce_weight

uses box: wrapping
  -> with scales.pack_weight: scales.pack_weight
  -> with levy: 0.5 scales.mass_price.eur_per_kg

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
}
const PORTIES: &str = r#"
global spec porties

data aantal: number
  -> minimum 1


spec meting

uses porties

rule n:
  porties.aantal


spec regel

uses porties
  -> with aantal: 3

uses meting
  -> with porties.aantal: porties.aantal

rule n:
  meting.n
"#;
#[test]
fn global_key_of_a_field_a_nested_provider_binds_is_sealed() {
    let code = format!(
        "{PORTIES}\n\n{}",
        r#"
spec feest

uses regel

rule n:
  regel.n
"#
    );
    let engine = document::load_ok(&code);
    let plan = engine.plan("feest", "2026").unwrap();
    assert!(
        matches!(plan.evaluate(data!{"porties.aantal":20}),Err(lemma_engine::Error::InvalidPath(path)) if path=="porties.aantal")
    );
    assert_eq!(plan.evaluate(data! {}).unwrap()["n"], 3);
}

#[test]
fn global_key_reaches_list_rows_outside_a_row_provider() {
    let code = format!(
        "{PORTIES}\n\n{}",
        r#"
spec order

uses regel

uses meting

data lines: regel list
  -> with regel

data metingen: meting list
  -> with meting

rule binnen:
  lines -> sum lines.n

rule buiten:
  metingen -> sum metingen.n
"#
    );
    let engine = document::load_ok(&code);
    let answer = engine
        .evaluate("order", "2026", data! {"porties.aantal":5})
        .unwrap();
    assert_eq!(answer["binnen"], 3);
    assert_eq!(answer["buiten"], 5);
}

unavailable! { "Formatted rule result strings";
#[test]
fn global_key_reaches_a_reader_outside_every_provider() {
    let code = format!(
        "{SCALES}\n\n{}",
        r#"
spec heavy_filling

uses scales
  -> with pack_weight: 1 kilogram

uses filling: component
  -> with scales.pack_weight: scales.pack_weight
  -> with price: 3 scales.mass_price.usd_per_kg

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
    let response = run(&engine, "bestelling", &[RATE, WEIGHT]);
    assert_eq!(measure(&response, "zwaar", "eur_per_kg"), dec("2.4"));
    assert_eq!(
        measure(&response, "box_per_ce", "eur_per_pack"),
        dec("0.13")
    );
}
}

#[test]
fn binding_into_a_provided_global_is_a_planning_error() {
    let code = format!(
        "{SCALES}\n\n{ARTICLE}\n\n{}\n\n\nspec buiten\n\nuses article_test\n  -> with scales.eur_usd_rate: 2\n",
        ARTICLE_TEST
    );
    let message = document::load_err(&code);
    assert!(
        message.contains("duplicate binding for eur_usd_rate"),
        "got: {message}"
    );
}

unavailable! { "Formatted rule result strings";
#[test]
fn a_nested_provider_wins_in_its_subtree_and_reads_the_rest_outside() {
    let code = format!(
        "{SCALES}\n\n{}",
        r#"
spec heavy_filling

uses scales
  -> with pack_weight: 1 kilogram

uses filling: component
  -> with scales.pack_weight: scales.pack_weight
  -> with price: 3 scales.mass_price.usd_per_kg

rule per_ce:
  filling.price_per_pack as eur_per_kg


spec test

uses scales
  -> with eur_usd_rate: 1.25
  -> with pack_weight: 260 gram

uses heavy_filling
  -> with scales.eur_usd_rate: scales.eur_usd_rate
  -> with filling.scales.eur_usd_rate: scales.eur_usd_rate

uses box: wrapping
  -> with scales.pack_weight: scales.pack_weight
  -> with scales.eur_usd_rate: scales.eur_usd_rate
  -> with levy: 0.5 scales.mass_price.eur_per_kg

rule zwaar:
  heavy_filling.filling.price_per_pack

rule box_per_ce:
  box.levy_per_pack

rule heavy_weight:
  heavy_filling.scales.pack_in_kilogram

rule own_weight:
  scales.pack_in_kilogram
"#
    );
    let engine = load(&code);
    let response = run(&engine, "test", &[]);
    assert_eq!(number(&response, "heavy_weight"), dec("1"));
    assert_eq!(number(&response, "own_weight"), dec("0.26"));
    assert_eq!(
        measure(&response, "box_per_ce", "eur_per_pack"),
        dec("0.13")
    );
    // `heavy_filling` leaves the rate unbound: it reads the outer provider's 1.25.
    assert_eq!(measure(&response, "zwaar", "eur_per_pack"), dec("2.4"));
    let alone = run(&engine, "heavy_filling", &[RATE]);
    assert_eq!(measure(&alone, "per_ce", "eur_per_kg"), dec("2.4"));
}
}
#[test]
fn an_override_next_to_another_global_slot_leaves_it_open() {
    let consumer = ARTICLE.replace(
        "uses scales\n",
        "uses scales\n\nuses kilo: scales\n  -> with pack_weight: 1 scales.std.mass.kilogram\n\nrule fixed_weight: kilo.pack_in_kilogram\nrule shared_weight: scales.pack_in_kilogram\n",
    );
    let engine = document::load_ok(source(&consumer));
    let a = engine.evaluate("article", "2026", data! {}).unwrap();
    assert_eq!(a["fixed_weight"], 1);
    assert!(a["shared_weight"].needed().contains("scales.pack_weight"));
}
unavailable! { "Formatted rule result strings";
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
}

unavailable! { "Formatted rule result strings";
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
        &[("scales.pack_weight", "250 gram"), RATE],
    );
    assert_eq!(measure(&response, "total", "eur_per_pack"), dec("1.5"));
}
}

unavailable! { "Veto status and formatted veto reasons";
#[test]
fn a_spec_valued_rule_reads_the_provider_around_it() {
    let consumer = r#"
spec bron

uses scales

rule instantie:
  scales


spec article

uses scales
  -> with pack_weight: 1 kilogram

uses bron
  -> with scales.pack_weight: scales.pack_weight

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
}

#[test]
fn a_provider_in_a_list_row_is_per_row() {
    let code = format!(
        "{SCALES}\n\n{}",
        r#"
spec meting

uses scales

rule kg:
  scales.pack_in_kilogram


spec regel

uses lemma std

data weight: std.mass

uses scales
  -> with pack_weight: weight

uses meting
  -> with scales.pack_weight: scales.pack_weight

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
    let engine = document::load_ok(code);
    let response = engine
        .evaluate(
            "order",
            "2026",
            data! {"scales.eur_usd_rate":rust_decimal::Decimal::new(125,2)},
        )
        .expect("evaluate");
    assert!(response["total"].value().expect("total") == rust_decimal::Decimal::new(25, 1));
}

const LIBRARY: &str = r#"
global spec rates

data usd_per_eur: number

rule eur_per_usd:
  1 / usd_per_eur


spec invoice

uses rates

uses conversion: library conversion
  -> with amount_usd: 100

rule own:
  100 * rates.eur_per_usd

rule via_library:
  conversion.amount_eur


repo library

global spec rates

data usd_per_eur: number

rule eur_per_usd:
  1 / usd_per_eur


spec conversion

uses rates

data amount_usd: number

rule amount_eur:
  amount_usd * rates.eur_per_usd
"#;

unavailable! { "Resolved spec, dependency and constraint inspection";
#[test]
fn a_library_repository_keeps_its_own_global() {
    let engine = load(LIBRARY);
    let now = DateTimeValue::now();
    let show = engine.show(None, "invoice", Some(&now)).expect("show");
    let inputs: Vec<&String> = show.data.keys().collect();
    assert_eq!(
        inputs,
        vec![
            "rates.usd_per_eur",
            "library.rates.usd_per_eur"
        ]
    );
    let response = run(
        &engine,
        "invoice",
        &[
            ("rates.usd_per_eur", "1.25"),
            ("library.rates.usd_per_eur", "2"),
        ],
    );
    assert_eq!(number(&response, "own"), dec("80"));
    assert_eq!(number(&response, "via_library"), dec("50"));
}
}

#[test]
fn one_repository_naming_two_bodies_for_one_global_is_a_planning_error() {
    let code = LIBRARY.replace(
        "uses conversion: library conversion",
        "uses library_rates: library rates\n\nuses conversion: library conversion",
    );
    let message = document::load_err(&code);
    assert!(
        message.contains("ambiguous repository input rates.usd_per_eur"),
        "got: {message}"
    );
}

const VERSIONED: &str = r#"
global spec tarief

data btw: ratio


global spec tarief 2026-01-01

data btw: ratio


spec regel_a

uses tarief 2025-06-01

rule a:
  100 * tarief.btw


spec regel_b

uses tarief PIN_B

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
    let engine = document::load_ok(VERSIONED.replace("PIN_B", "2025-01-01"));
    let a = engine
        .evaluate(
            "bon",
            "2026-07-01",
            data! {"tarief.btw":InputValue::Percent(21.into())},
        )
        .unwrap();
    assert_eq!(a["a"], 21);
    assert_eq!(a["b"], 21);
}

#[test]
fn globals_pinned_to_different_versions_request_distinct_inputs() {
    let engine = document::load_ok(VERSIONED.replace("PIN_B", "2026-02-01"));
    let plan = engine.plan("bon", "2026-07-01").unwrap();
    let open = plan.evaluate(data! {}).unwrap();
    let newer = &open["b"].violations()[0].path;
    assert!(open["a"].needed().contains("tarief.btw"));
    assert!(!open["a"].needed().contains(newer));
    assert!(open["b"].needed().contains(newer));
    assert!(!open["b"].needed().contains("tarief.btw"));
    let mut inputs = data! {"tarief.btw":InputValue::Percent(21.into())};
    inputs.insert(newer, InputValue::Percent(9.into()));
    let a = plan.evaluate(inputs).unwrap();
    assert_eq!(a["a"], 21);
    assert_eq!(a["b"], 9);
}

#[test]
fn global_is_a_reserved_word() {
    let as_data = document::load_err("spec s\n\ndata global: 5\n");
    assert!(
        as_data.contains("'global' is a reserved keyword"),
        "data: {as_data}"
    );
    let as_alias = document::load_err("spec t\n\ndata x: 1\n\n\nspec s\n\nuses global: t\n");
    assert!(
        as_alias.contains("'global' is a reserved keyword"),
        "alias: {as_alias}"
    );
}

const PINNED_GLOBAL: &str = r#"
global spec tarief 2020-01-01

data btw: ratio

rule bedrag:
  100 * btw


global spec tarief 2023-01-01

data btw_laag: ratio

rule bedrag:
  100 * btw_laag


spec regel

data peildatum: date

uses tarief
  -> effective peildatum

rule bedrag:
  tarief.bedrag


spec bon 2026-01-01

uses vroeg: regel
  -> with peildatum: 2021-01-01

uses laat: regel
  -> with peildatum: 2024-01-01

uses open: regel

uses vast: tarief 2024-01-01

rule vroeg_bedrag:
  vroeg.bedrag

rule laat_bedrag:
  laat.bedrag

rule open_bedrag:
  open.bedrag

rule vast_bedrag:
  vast.bedrag
"#;

unavailable! { fixtures;
fn run_bon(engine: &Engine, pairs: &[(&str, &str)]) -> lemma::Response {
    let at = DateTimeValue::from_str("2026-06-01").expect("date");
    engine
        .evaluate(None, "bon", Some(&at), data(pairs), None, false)
        .expect("evaluation must succeed")
}

}
#[test]
fn pinned_global_slots_read_the_version_their_pin_selects() {
    let engine = document::load_ok(PINNED_GLOBAL);
    let plan = engine.plan("bon", "2026-06-01").unwrap();
    let open = plan.evaluate(data! {}).unwrap();
    let earlier = &open["vroeg_bedrag"].violations()[0].path;
    let later = &open["laat_bedrag"].violations()[0].path;
    assert!(earlier.ends_with(".btw"));
    assert!(later.ends_with(".btw_laag"));
    let mut inputs = data! {"open.peildatum":InputValue::Date("2020-06-01".into())};
    inputs.insert(earlier, InputValue::Percent(21.into()));
    inputs.insert(later, InputValue::Percent(9.into()));
    let response = plan.evaluate(inputs).unwrap();
    assert_eq!(response["vroeg_bedrag"], 21);
    assert_eq!(response["laat_bedrag"], 9);
    assert_eq!(response["vast_bedrag"], 9);
    assert_eq!(response["open_bedrag"], 21);
}

unavailable! { "Per-rule missing input enumeration";
#[test]
fn pinned_global_lists_every_version_and_each_unset_pin() {
    let engine = load(PINNED_GLOBAL);
    let at = DateTimeValue::from_str("2026-06-01").expect("date");
    let show = engine.show(None, "bon", Some(&at)).expect("show");
    for input in [
        "tarief@63713433600000000.btw",
        "tarief@63808128000000000.btw_laag",
        "open.peildatum",
    ] {
        assert!(
            show.data.contains_key(input),
            "Show must list {input}: {:?}",
            show.data.keys().collect::<Vec<_>>()
        );
    }
    let response = run_bon(&engine, &[("tarief@63808128000000000.btw_laag", "9%")]);
    let vroeg = rule(&response, "vroeg_bedrag");
    assert_eq!(vroeg.missing_data(), ["tarief@63713433600000000.btw".to_string()]);
    let open = rule(&response, "open_bedrag");
    assert_eq!(open.missing_data(), ["open.peildatum".to_string()]);
}
}

#[test]
fn an_effective_binding_must_exist_in_every_selected_version() {
    let code = PINNED_GLOBAL.replace(
        "uses tarief\n  -> effective peildatum",
        "uses tarief\n  -> effective peildatum\n  -> with btw: 21%",
    );
    let message = document::load_planning_err(&code);
    assert!(message.contains("btw"), "{message}");
}

#[test]
fn a_fixed_override_leaves_dynamic_consumers_independent() {
    let code = PINNED_GLOBAL.replace(
        "uses vast: tarief 2024-01-01\n",
        "uses vast: tarief 2024-01-01\n  -> with btw_laag: 9%\n",
    );
    let engine = document::load_ok(code);
    let a = engine.evaluate("bon", "2026-06-01", data! {}).unwrap();
    assert_eq!(a["vast_bedrag"], 9);
    assert!(a["open_bedrag"].needed().contains("open.peildatum"));
    assert!(a["laat_bedrag"].violations()[0].path.ends_with(".btw_laag"));
}

// A provider of one body of a global binds nothing of another body: a key for a field
// only that other body declares is not sealed by it.
unavailable! { "Formatted rule result strings";
#[test]
fn a_provider_of_one_version_does_not_seal_a_field_of_another() {
    let code = r#"
global spec tarief 2020-01-01

data btw: ratio

rule bedrag:
  100 * btw


global spec tarief 2023-01-01

data btw_laag: ratio

rule bedrag:
  100 * btw_laag


spec regel

data peildatum: date

uses tarief
  -> effective peildatum

rule bedrag:
  tarief.bedrag


spec vast

uses tarief 2024-01-01
  -> with btw_laag: 9%

rule bedrag:
  tarief.bedrag


spec bon 2026-01-01

uses laat: regel
  -> with peildatum: 2024-01-01

uses vast

rule laat_peildatum:
  laat.peildatum

rule vast_bedrag:
  vast.bedrag
"#;
    let engine = load(code);
    let at = DateTimeValue::from_str("2026-06-01").expect("date");
    let evaluate =
        |pairs: &[(&str, &str)]| engine.evaluate(None, "bon", Some(&at), data(pairs), None, false);
    let response = evaluate(&[("tarief@63713433600000000.btw", "21%")]).expect("btw is not provided");
    assert_eq!(number(&response, "vast_bedrag"), dec("9"));
    let error = evaluate(&[("tarief@63808128000000000.btw_laag", "6%")])
        .expect_err("btw_laag is provided by 'vast'")
        .to_string();
    assert!(
        error.contains(
            "data 'tarief@63808128000000000.btw_laag' is sealed: `uses tarief -> with` in 'vast' provides the global it names"
        ),
        "got: {error}"
    );
}
}

// A unit sized by a global, reached through a provider of this spec and through a
// consumer slot `uses x` whose instance is outside every provider: two instances,
// so a bare unit is ambiguous.
#[test]
fn a_bare_unit_of_a_provider_and_a_global_instance_is_ambiguous() {
    let code = r#"
global spec rates

data usd_per_eur: number
  -> minimum 0

data money: measure
  -> unit eur: 1
  -> unit usd: eur_per_usd

rule eur_per_usd:
  1 / usd_per_eur


global spec x

uses rates

data price: rates.money

rule price_usd:
  price as usd


spec s

uses p: rates
  -> with usd_per_eur: 2

uses x

rule bare:
  10 eur as usd
"#;
    let message = document::load_err(code);
    assert!(
        message.contains("ambiguous unit usd, use p.money.usd or x.rates.money.usd"),
        "got: {message}"
    );
}

// A consumer slot `uses x` reads the global's instance, outside every provider:
// an `-> effective` slot inside it does not read this spec's provider.
#[test]
fn an_effective_global_inside_a_global_instance_is_not_under_the_provider() {
    let code = r#"
global spec tarief 2020-01-01

data btw: ratio

rule bedrag:
  100 * btw


global spec tarief 2023-01-01

data btw_laag: ratio

rule bedrag:
  100 * btw_laag


global spec x

data peildatum: date

uses tarief
  -> effective peildatum

rule bedrag:
  tarief.bedrag


spec s 2026-01-01

uses p: tarief 2023-01-01
  -> with btw_laag: 9%

uses x

rule own:
  p.bedrag

rule via_x:
  x.bedrag
"#;
    let engine = document::load_ok(code);
    let inputs = data! {
      "tarief@63713433600000000.btw": InputValue::Percent(21.into()),
      "x.peildatum": InputValue::Date("2021-01-01".into())
    };
    let response = engine
        .evaluate("s", "2026-06-01", inputs)
        .expect("evaluation must succeed");
    assert_eq!(response["own"], 9);
    assert_eq!(response["via_x"], 21);
}

// A member chain through an `-> effective` global slot of a used spec needs that slot's
// pin, read on the used instance.
unavailable! { "Resolved spec, dependency and constraint inspection";
#[test]
fn show_lists_the_pin_of_an_effective_global_in_a_used_spec() {
    let code = r#"
global spec tarief 2020-01-01

data btw: ratio

rule bedrag:
  100 * btw


global spec tarief 2023-01-01

data btw_laag: ratio

rule bedrag:
  100 * btw_laag


spec regel

data peildatum: date

uses tarief
  -> effective peildatum

rule bedrag:
  tarief.bedrag


spec bon 2026-01-01

uses open: regel

rule direct:
  open.tarief.bedrag
"#;
    let engine = load(code);
    let at = DateTimeValue::from_str("2026-06-01").expect("date");
    let show = engine.show(None, "bon", Some(&at)).expect("show");
    let inputs: Vec<&String> = show.data.keys().collect();
    assert_eq!(
        inputs,
        vec![
            "tarief@63713433600000000.btw",
            "tarief@63808128000000000.btw_laag",
            "open.peildatum"
        ]
    );
    let response = engine
        .evaluate(
            None,
            "bon",
            Some(&at),
            data(&[
                ("tarief@63713433600000000.btw", "21%"),
                ("tarief@63808128000000000.btw_laag", "6%"),
                ("open.peildatum", "2021-01-01"),
            ]),
            None,
            false,
        )
        .expect("evaluation must succeed");
    assert_eq!(number(&response, "direct"), dec("21"));
}
}

// The provider fixture of the evaluation hang: `article` provides `scales` with the
// weight of its `component`, and `component` reads that global for a price per
// pack. The weight is plain data of `component`: no cycle.

const PROVIDER_FROM_BELOW: &str = r#"
global spec scales

uses lemma std

data pack_weight: std.mass

data money: measure
  -> unit eur: 1.00

data pack_mass: std.mass
  -> unit pack: pack_in_kilogram

data mass_price: measure
  -> unit eur_per_kg: eur/kilogram
  -> unit eur_per_pack: eur/pack

rule pack_in_kilogram:
  pack_weight as kilogram as number


spec component

uses lemma std

uses scales

data pack_net_weight: std.mass

data price: scales.mass_price

rule per_ce:
  price as eur_per_pack


spec article

uses scales
  -> with pack_weight: component.pack_net_weight

uses component
  -> with scales.pack_weight: scales.pack_weight

rule per_ce:
  component.per_ce


spec test_article

uses article
  -> with component.pack_net_weight: 260 gram
  -> with component.price: 3 eur_per_kg

rule per_ce:
  article.per_ce
"#;

// A provider wired to data of a spec below it, whose template has a unit scale read
// through that provider, evaluates: entering the row does not depend on the row.
unavailable! { "Formatted rule result strings";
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
}

// The ambiguity error names each distinct instance of the declaring type once: the
// routes that reach the one global are one candidate, and a plain `uses scales` (its
// own instance) is named by its own route.
unavailable! { "Literal and nested input bindings";
#[test]
fn an_ambiguous_unit_names_each_instance_once() {
    let code = format!(
        "{SCALES}\n\n{}",
        r#"
spec processing

uses scales

data tarief: scales.mass_price


spec bon

uses scales

uses filling: component
  -> with price: 3 usd_per_kg

uses box: wrapping
  -> with levy: 0.5 eur_per_kg

uses processing

rule pack_price:
  0.8566 scales.mass_price.eur_per_pack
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
}

// A provider wired to a slot below it whose own type carries the unit the provided
// field sizes is a real cycle: reading the slot needs the scale, and the scale reads
// the slot. Planning rejects it.
#[test]
fn a_provider_wired_to_a_slot_its_unit_sizes_is_a_planning_cycle() {
    let code = PROVIDER_FROM_BELOW.replace(
        "data pack_net_weight: std.mass",
        "data pack_net_weight: scales.pack_mass",
    );
    let message = document::load_err(&code);
    assert!(
        message.contains("Circular dependency"),
        "a provider wire into the slot its own unit reads is a cycle, got: {message}"
    );
}
