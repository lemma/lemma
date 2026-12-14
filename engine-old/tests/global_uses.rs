//! `uses global x`: every `uses global x` that specs of one repository write reads one
//! instance of `x` per evaluation. Its data comes from evaluation data under
//! `global.x.<field>`. `uses global x -> with f: v` in spec S provides the instance every
//! `uses global x` below S reads; fields it leaves unbound read the global outside S.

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

#[test]
fn binding_through_a_global_slot_is_a_planning_error() {
    let consumer = ARTICLE.replace(
        "  -> with price: 3 usd_per_kg",
        "  -> with price: 3 usd_per_kg\n  -> with scales.eur_usd_rate: 2",
    );
    let message = load_err(&source(&consumer));
    assert!(
        message.contains(
            "binding `filling.scales.eur_usd_rate` writes into `scales`, which `component` imports with `uses global`: a global instance takes only evaluation data"
        ),
        "got: {message}"
    );
}

#[test]
fn a_provider_binds_its_own_data_and_reads_the_rest_from_the_global() {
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
        error.contains("data 'kilo.eur_usd_rate' is sealed by `uses -> with`"),
        "got: {error}"
    );
}

/// The test spec pattern: a provider in the evaluated spec pins every global slot below it.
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
            "data 'article.filling.scales.eur_usd_rate' is sealed: `uses global scales -> with` in 'article_test' provides the global it names"
        ),
        "got: {error}"
    );
}

#[test]
fn global_key_of_a_field_every_route_has_provided_is_sealed() {
    let engine = article_test();
    let error = run_err(
        &engine,
        "article_test",
        &[("global.scales.eur_usd_rate", "2")],
    );
    assert!(
        error.contains(
            "data 'global.scales.eur_usd_rate' is sealed: `uses global scales -> with` in 'article_test' provides the global it names"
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
    let engine = load(&code);
    let error = run_err(&engine, "feest", &[("global.porties.aantal", "20")]);
    assert!(
        error.contains(
            "data 'global.porties.aantal' is sealed: `uses global porties -> with` in 'regel' provides the global it names"
        ),
        "got: {error}"
    );
    assert_eq!(number(&run(&engine, "feest", &[]), "n"), dec("3"));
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
    let engine = load(&code);
    let response = run(&engine, "order", &[("global.porties.aantal", "5")]);
    assert_eq!(number(&response, "binnen"), dec("3"));
    assert_eq!(number(&response, "buiten"), dec("5"));
}

#[test]
fn global_key_reaches_a_reader_outside_every_provider() {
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
    let response = run(&engine, "bestelling", &[RATE, WEIGHT]);
    assert_eq!(measure(&response, "zwaar", "eur_per_kg"), dec("2.4"));
    assert_eq!(
        measure(&response, "box_per_ce", "eur_per_pack"),
        dec("0.13")
    );
}

#[test]
fn binding_into_a_provided_global_is_a_planning_error() {
    let code = format!(
        "{SCALES}\n\n{ARTICLE}\n\n{}\n\n\nspec buiten\n\nuses article_test\n  -> with scales.eur_usd_rate: 2\n",
        ARTICLE_TEST
    );
    let message = load_err(&code);
    assert!(
        message.contains(
            "binding `article_test.scales.eur_usd_rate` writes into `scales`, which `article_test` provides with `uses global scales -> with`: a provided global is sealed"
        ),
        "got: {message}"
    );
}

#[test]
fn a_nested_provider_wins_in_its_subtree_and_reads_the_rest_outside() {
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

uses box: wrapping
  -> with levy: 0.5 eur_per_kg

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
#[test]
fn a_provider_next_to_another_global_slot_is_a_planning_error() {
    let consumer = ARTICLE.replace(
        "uses global scales\n",
        "uses global scales\n\nuses global kilo: scales\n  -> with pack_weight: 1 kilogram\n",
    );
    let message = load_err(&source(&consumer));
    assert!(
        message.contains(
            "'article' writes `uses global` `scales` and `kilo` for 'global.scales' and provides it with `-> with`; the spec and every spec below it read one instance of a global"
        ),
        "got: {message}"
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
fn a_spec_valued_rule_reads_the_provider_around_it() {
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

#[test]
fn a_provider_in_a_list_row_is_per_row() {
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
    let engine = load(&code);
    let response = run(&engine, "order", &[RATE]);
    assert_eq!(number(&response, "total"), dec("2.5"));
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

const PINNED_GLOBAL: &str = r#"
spec tarief 2020-01-01

data btw: ratio

rule bedrag:
  100 * btw


spec tarief 2023-01-01

data btw_laag: ratio

rule bedrag:
  100 * btw_laag


spec regel

data peildatum: date

uses global tarief
  -> effective peildatum

rule bedrag:
  tarief.bedrag


spec bon 2026-01-01

uses vroeg: regel
  -> with peildatum: 2021-01-01

uses laat: regel
  -> with peildatum: 2024-01-01

uses open: regel

uses global vast: tarief 2024-01-01

rule vroeg_bedrag:
  vroeg.bedrag

rule laat_bedrag:
  laat.bedrag

rule open_bedrag:
  open.bedrag

rule vast_bedrag:
  vast.bedrag
"#;

fn run_bon(engine: &Engine, pairs: &[(&str, &str)]) -> lemma::Response {
    let at = DateTimeValue::from_str("2026-06-01").expect("date");
    engine
        .evaluate(None, "bon", Some(&at), data(pairs), None, false)
        .expect("evaluation must succeed")
}

/// `uses global x -> effective d`: each slot reads the global instance of the version
/// its own pin selects; every version takes data under the same `global.x.f` keys.
#[test]
fn pinned_global_slots_read_the_version_their_pin_selects() {
    let engine = load(PINNED_GLOBAL);
    let response = run_bon(
        &engine,
        &[
            ("global.tarief.btw", "21%"),
            ("global.tarief.btw_laag", "9%"),
            ("open.peildatum", "2020-06-01"),
        ],
    );
    assert_eq!(number(&response, "vroeg_bedrag"), dec("21"));
    assert_eq!(number(&response, "laat_bedrag"), dec("9"));
    assert_eq!(number(&response, "vast_bedrag"), dec("9"));
    assert_eq!(number(&response, "open_bedrag"), dec("21"));
}

#[test]
fn pinned_global_lists_every_version_and_each_unset_pin() {
    let engine = load(PINNED_GLOBAL);
    let at = DateTimeValue::from_str("2026-06-01").expect("date");
    let show = engine.show(None, "bon", Some(&at)).expect("show");
    for input in [
        "global.tarief.btw",
        "global.tarief.btw_laag",
        "open.peildatum",
    ] {
        assert!(
            show.data.contains_key(input),
            "Show must list {input}: {:?}",
            show.data.keys().collect::<Vec<_>>()
        );
    }
    let response = run_bon(&engine, &[("global.tarief.btw_laag", "9%")]);
    let vroeg = rule(&response, "vroeg_bedrag");
    assert_eq!(vroeg.missing_data(), ["global.tarief.btw".to_string()]);
    let open = rule(&response, "open_bedrag");
    assert_eq!(open.missing_data(), ["open.peildatum".to_string()]);
}

#[test]
fn a_provider_cannot_use_effective() {
    let code = PINNED_GLOBAL.replace(
        "uses global tarief\n  -> effective peildatum",
        "uses global tarief\n  -> effective peildatum\n  -> with btw: 21%",
    );
    let message = load_err(&code);
    assert!(
        message.contains(
            "`uses global tarief` with `-> with` provides one spec version; it cannot use `-> effective`"
        ),
        "got: {message}"
    );
}

#[test]
fn a_provider_above_an_effective_global_is_a_planning_error() {
    let code = PINNED_GLOBAL.replace(
        "uses global vast: tarief 2024-01-01\n",
        "uses global vast: tarief 2024-01-01\n  -> with btw_laag: 9%\n",
    );
    let message = load_err(&code);
    assert!(
        message
            .contains("`uses global vast` in 'bon' provides tarief 2023-01-01 of 'global.tarief'")
            && message.contains(
                "reads 'global.tarief' with `-> effective`; a provider serves one spec version"
            ),
        "got: {message}"
    );
}

/// A provider of one body of a global binds nothing of another body: a key for a field
/// only that other body declares is not sealed by it.
#[test]
fn a_provider_of_one_version_does_not_seal_a_field_of_another() {
    let code = r#"
spec tarief 2020-01-01

data btw: ratio

rule bedrag:
  100 * btw


spec tarief 2023-01-01

data btw_laag: ratio

rule bedrag:
  100 * btw_laag


spec regel

data peildatum: date

uses global tarief
  -> effective peildatum

rule bedrag:
  tarief.bedrag


spec vast

uses global tarief 2024-01-01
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
    let response = evaluate(&[("global.tarief.btw", "21%")]).expect("btw is not provided");
    assert_eq!(number(&response, "vast_bedrag"), dec("9"));
    let error = evaluate(&[("global.tarief.btw_laag", "6%")])
        .expect_err("btw_laag is provided by 'vast'")
        .to_string();
    assert!(
        error.contains(
            "data 'global.tarief.btw_laag' is sealed: `uses global tarief -> with` in 'vast' provides the global it names"
        ),
        "got: {error}"
    );
}

/// A unit sized by a global, reached through a provider of this spec and through a
/// consumer slot `uses global x` whose instance is outside every provider: two instances,
/// so a bare unit is ambiguous.
#[test]
fn a_bare_unit_of_a_provider_and_a_global_instance_is_ambiguous() {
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
    let message = load_err(code);
    assert!(
        message.contains(
            "Unit 'usd' matches more than one type. Write one of: p.money.usd, x.rates.money.usd"
        ),
        "got: {message}"
    );
}

/// A consumer slot `uses global x` reads the global's instance, outside every provider:
/// an `-> effective` slot inside it does not read this spec's provider.
#[test]
fn an_effective_global_inside_a_global_instance_is_not_under_the_provider() {
    let code = r#"
spec tarief 2020-01-01

data btw: ratio

rule bedrag:
  100 * btw


spec tarief 2023-01-01

data btw_laag: ratio

rule bedrag:
  100 * btw_laag


spec x

data peildatum: date

uses global tarief
  -> effective peildatum

rule bedrag:
  tarief.bedrag


spec s 2026-01-01

uses global p: tarief 2023-01-01
  -> with btw_laag: 9%

uses global x

rule own:
  p.bedrag

rule via_x:
  x.bedrag
"#;
    let engine = load(code);
    let at = DateTimeValue::from_str("2026-06-01").expect("date");
    let response = engine
        .evaluate(
            None,
            "s",
            Some(&at),
            data(&[
                ("global.tarief.btw", "21%"),
                ("global.x.peildatum", "2021-01-01"),
            ]),
            None,
            false,
        )
        .expect("evaluation must succeed");
    assert_eq!(number(&response, "own"), dec("9"));
    assert_eq!(number(&response, "via_x"), dec("21"));
}

/// A member chain through an `-> effective` global slot of a used spec needs that slot's
/// pin, read on the used instance.
#[test]
fn show_lists_the_pin_of_an_effective_global_in_a_used_spec() {
    let code = r#"
spec tarief 2020-01-01

data btw: ratio

rule bedrag:
  100 * btw


spec tarief 2023-01-01

data btw_laag: ratio

rule bedrag:
  100 * btw_laag


spec regel

data peildatum: date

uses global tarief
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
            "global.tarief.btw",
            "global.tarief.btw_laag",
            "open.peildatum"
        ]
    );
    let response = engine
        .evaluate(
            None,
            "bon",
            Some(&at),
            data(&[
                ("global.tarief.btw", "21%"),
                ("global.tarief.btw_laag", "6%"),
                ("open.peildatum", "2021-01-01"),
            ]),
            None,
            false,
        )
        .expect("evaluation must succeed");
    assert_eq!(number(&response, "direct"), dec("21"));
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
