#![cfg(feature = "compiler")]

//! Repository inputs are shared by declaration and version. Bindings belong to a branch.

use lemma_engine::{data, InputValue};

#[path = "support/document.rs"]
pub mod document;

use lemma_engine::{Answer, Engine, Outcome, Requirement, Value};
fn load(source: impl AsRef<str>) -> Engine {
    let mut engine = Engine::new();
    engine.load(source.as_ref()).unwrap();
    engine
}

fn assert_converted(outcome: &Outcome, unit: &str, numerator: u32, denominator: u32) {
    let exact = outcome
        .amount_in(unit)
        .unwrap_or_else(|| panic!("expected {unit}: {outcome:?}"));
    assert!(!exact.is_negative());
    assert_eq!(exact.numerator().limbs, [numerator]);
    assert_eq!(exact.denominator().limbs, [denominator]);
}

fn missing(answer: &Answer, name: &str) -> Vec<String> {
    answer[name]
        .violations()
        .into_iter()
        .map(|cause| {
            assert_eq!(cause.requirement, Requirement::Present);
            cause.path
        })
        .collect()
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

fn source(consumer: &str) -> String {
    format!("{SCALES}\n\n{consumer}")
}

#[test]
fn one_evaluation_value_reaches_every_global_slot() {
    let engine = load(source(ARTICLE));
    let response = engine.evaluate("article","2026","2026", data!{"scales.pack_weight":InputValue::Amount(260.into(),"gram".into()),"scales.eur_usd_rate":InputValue::Decimal("1.25".parse().unwrap())}).unwrap();
    assert_converted(&response["filling_per_pack"], "eur_per_pack", 78, 125);
    assert_converted(&response["box_per_pack"], "eur_per_pack", 13, 100);
}

#[test]
fn bare_dynamic_unit_resolves_through_the_global() {
    let engine = load(source(ARTICLE));
    let response = engine.evaluate("article","2026","2026", data!{"scales.pack_weight":InputValue::Amount(260.into(),"gram".into()),"scales.eur_usd_rate":InputValue::Decimal("1.25".parse().unwrap())}).unwrap();
    assert_converted(&response["pack_price"], "eur_per_pack", 4283, 5000);
    assert_converted(&response["pack_price"], "eur_per_kg", 4283, 1300);
}

#[test]
fn show_lists_global_inputs_once_under_the_global_key() {
    let engine = load(source(ARTICLE));
    let answer = engine
        .evaluate("article", "2026", "2026", data! {})
        .unwrap();
    assert_eq!(
        missing(&answer, "filling_per_pack"),
        ["scales.eur_usd_rate"]
    );
    assert_eq!(missing(&answer, "pack_price"), ["scales.pack_weight"]);
}

#[test]
fn missing_global_data_is_reported_under_the_global_key() {
    let engine = load(source(ARTICLE));
    let response = engine
        .evaluate(
            "article",
            "2026",
            "2026",
            data! {"scales.eur_usd_rate":InputValue::Decimal("1.25".parse().unwrap())},
        )
        .unwrap();
    assert_eq!(missing(&response, "pack_price"), ["scales.pack_weight"]);
    assert!(response["box_per_pack"].amount_in("eur_per_pack").is_none());
    assert_converted(&response["box_per_pack"], "eur_per_kg", 1, 2);
}

#[test]
fn global_data_through_a_slot_path_is_rejected() {
    let engine = load(source(ARTICLE));
    let plan = engine.plan("article").unwrap();
    for key in ["filling.scales.eur_usd_rate", "box.scales.eur_usd_rate"] {
        let mut inputs = lemma_engine::Data::new();
        inputs.insert(key, 2);
        assert!(
            matches!(
                plan.evaluate("2026", "2026", inputs),
                Err(lemma_engine::Error::Input(_) | lemma_engine::Error::InvalidPath(_))
            ),
            "{key}"
        );
    }
    let a = plan
        .evaluate("2026", "2026", data! {"scales.eur_usd_rate":2})
        .unwrap();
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
    let engine = load(source(&consumer));
    let a = engine
        .evaluate("article", "2026", "2026", data! {})
        .unwrap();
    assert_eq!(a.get("filling.scales.eur_usd_rate").unwrap(), 2);
    assert!(a
        .get("box.scales.eur_usd_rate")
        .unwrap()
        .needed()
        .contains("scales.eur_usd_rate"));
}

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
    let engine = load(source(consumer));
    let response = engine
        .evaluate(
            "article",
            "2026",
            "2026",
            data! {"scales.eur_usd_rate":InputValue::Decimal("1.25".parse().unwrap())},
        )
        .unwrap();
    assert_eq!(response["kilo_weight"].format(), Some("1"));
    assert_converted(&response["kilo_price"], "eur_per_kg", 8, 5);
    let open = engine
        .evaluate("article", "2026", "2026", data! {})
        .unwrap();
    assert_eq!(missing(&open, "kilo_price"), ["scales.eur_usd_rate"]);
    let error = engine
        .evaluate("article", "2026", "2026", data! {"kilo.eur_usd_rate":2})
        .err()
        .expect("sealed input")
        .to_string();
    assert_eq!(error, "invalid request: Intake");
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

fn article_test() -> Engine {
    load(format!("{}\n\n{ARTICLE}\n\n{ARTICLE_TEST}", SCALES))
}

#[test]
fn a_provider_reaches_every_global_slot_below_it() {
    let engine = article_test();
    let response = engine
        .evaluate("article_test", "2026", "2026", data! {})
        .unwrap();
    assert_converted(&response["filling"], "eur_per_pack", 78, 125);
    assert_converted(&response["box"], "eur_per_pack", 13, 100);
    assert_converted(&response["pack_price"], "eur_per_kg", 4283, 1300);
    assert!(response.iter().all(|(_, rule)| rule.needed().is_empty()));
}

#[test]
fn global_data_through_a_slot_under_a_provider_is_sealed() {
    let engine = article_test();
    let error = engine
        .evaluate(
            "article_test",
            "2026",
            "2026",
            data! {"article.filling.scales.eur_usd_rate":2},
        )
        .err()
        .expect("sealed input")
        .to_string();
    assert_eq!(error, "invalid request: Intake");
}

#[test]
fn global_key_of_a_field_every_route_has_provided_is_sealed() {
    let engine = article_test();
    let error = engine
        .evaluate(
            "article_test",
            "2026",
            "2026",
            data! {"scales.eur_usd_rate":2},
        )
        .err()
        .expect("sealed input")
        .to_string();
    assert_eq!(error, "invalid request: Intake");
}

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
    let parent = engine
        .evaluate("bestelling", "2026", "2026", data! {})
        .unwrap();
    assert_converted(&parent["box_per_ce"], "eur_per_pack", 13, 100);
    let alone = engine
        .evaluate(
            "box_test",
            "2026",
            "2026",
            data! {"piece_weight":InputValue::Amount(65.into(),"gram".into())},
        )
        .unwrap();
    assert_converted(&alone["box_per_ce"], "eur_per_pack", 13, 200);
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
    let engine = load(&code);
    let plan = engine.plan("feest").unwrap();
    assert!(
        matches!(plan.evaluate("2026","2026",data!{"porties.aantal":20}),Err(lemma_engine::Error::InvalidPath(path)) if path=="porties.aantal")
    );
    assert_eq!(plan.evaluate("2026", "2026", data! {}).unwrap()["n"], 3);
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
    let answer = engine
        .evaluate("order", "2026", "2026", data! {"porties.aantal":5})
        .unwrap();
    assert_eq!(answer["binnen"], 3);
    assert_eq!(answer["buiten"], 5);
}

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
    let response = engine.evaluate("bestelling","2026","2026", data!{"scales.eur_usd_rate":InputValue::Decimal("1.25".parse().unwrap()),"scales.pack_weight":InputValue::Amount(260.into(),"gram".into())}).unwrap();
    assert_converted(&response["zwaar"], "eur_per_kg", 12, 5);
    assert_converted(&response["box_per_ce"], "eur_per_pack", 13, 100);
}

#[test]
fn binding_into_a_provided_global_is_a_planning_error() {
    let code = format!(
        "{SCALES}\n\n{ARTICLE}\n\n{}\n\n\nspec buiten\n\nuses article_test\n  -> with scales.eur_usd_rate: 2\n",
        ARTICLE_TEST
    );
    let message = document::load_err(&code);
    assert_eq!(
        message,
        "source-1.lemma:1215..1238: duplicate binding for eur_usd_rate"
    );
}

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
    let response = engine.evaluate("test", "2026", "2026", data! {}).unwrap();
    assert_eq!(response["heavy_weight"].format(), Some("1"));
    assert_eq!(response["own_weight"].format(), Some("0.26"));
    assert_converted(&response["box_per_ce"], "eur_per_pack", 13, 100);
    // `heavy_filling` leaves the rate unbound: it reads the outer provider's 1.25.
    assert_converted(&response["zwaar"], "eur_per_pack", 12, 5);
    let alone = engine
        .evaluate(
            "heavy_filling",
            "2026",
            "2026",
            data! {"scales.eur_usd_rate":InputValue::Decimal("1.25".parse().unwrap())},
        )
        .unwrap();
    assert_converted(&alone["per_ce"], "eur_per_kg", 12, 5);
}

#[test]
fn an_override_next_to_another_global_slot_leaves_it_open() {
    let consumer = ARTICLE.replace(
        "uses scales\n",
        "uses scales\n\nuses kilo: scales\n  -> with pack_weight: 1 scales.std.mass.kilogram\n\nrule fixed_weight: kilo.pack_in_kilogram\nrule shared_weight: scales.pack_in_kilogram\n",
    );
    let engine = load(source(&consumer));
    let a = engine
        .evaluate("article", "2026", "2026", data! {})
        .unwrap();
    assert_eq!(a["fixed_weight"], 1);
    assert!(a["shared_weight"].needed().contains("scales.pack_weight"));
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
    let engine = load(source(consumer));
    let response = engine.evaluate("article","2026","2026", data!{"scales.pack_weight":InputValue::Amount(260.into(),"gram".into()),"scales.eur_usd_rate":InputValue::Decimal("1.25".parse().unwrap())}).unwrap();
    assert_converted(&response["filling_per_pack"], "eur_per_pack", 13, 25);
    assert_eq!(response["own_weight"].format(), Some("0.5"));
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
    let engine = load(source(consumer));
    let response = engine.evaluate("article","2026","2026", data!{"scales.pack_weight":InputValue::Amount(250.into(),"gram".into()),"scales.eur_usd_rate":InputValue::Decimal("1.25".parse().unwrap())}).unwrap();
    assert_converted(&response["total"], "eur_per_pack", 3, 2);
}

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
    let engine = load(source(consumer));
    let response = engine
        .evaluate(
            "article",
            "2026",
            "2026",
            data! {"scales.eur_usd_rate":InputValue::Decimal("1.25".parse().unwrap())},
        )
        .unwrap();
    assert_eq!(response["own_weight"].format(), Some("1"));
    assert_eq!(response["source_weight"].format(), Some("1"));
    let alone=engine.evaluate("bron","2026","2026", data!{"scales.pack_weight":InputValue::Amount(260.into(),"gram".into()),"scales.eur_usd_rate":InputValue::Decimal("1.25".parse().unwrap())}).unwrap();
    assert!(matches!(alone["instantie"].value(), Some(Value::Instance)));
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
    let engine = load(code);
    let response = engine
        .evaluate(
            "order",
            "2026",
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

#[test]
fn a_library_repository_keeps_its_own_global() {
    let engine = load(LIBRARY);
    let open = engine
        .evaluate("invoice", "2026", "2026", data! {})
        .unwrap();
    assert_eq!(missing(&open, "own"), ["rates.usd_per_eur"]);
    assert_eq!(missing(&open, "via_library"), ["library.rates.usd_per_eur"]);
    let response = engine.evaluate("invoice","2026","2026", data!{"rates.usd_per_eur":InputValue::Decimal("1.25".parse().unwrap()),"library.rates.usd_per_eur":2}).unwrap();
    assert_eq!(response["own"].format(), Some("80"));
    assert_eq!(response["via_library"].format(), Some("50"));
}

#[test]
fn one_repository_naming_two_bodies_for_one_global_is_a_planning_error() {
    let code = LIBRARY.replace(
        "uses conversion: library conversion",
        "uses library_rates: library rates\n\nuses conversion: library conversion",
    );
    let message = document::load_err(&code);
    assert_eq!(
        message,
        "source-1.lemma:322..346: ambiguous repository input rates.usd_per_eur"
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
    let engine = load(VERSIONED.replace("PIN_B", "2025-01-01"));
    let a = engine
        .evaluate(
            "bon",
            "2026-07-01",
            "2026-07-01",
            data! {"tarief.btw":InputValue::Percent(21.into())},
        )
        .unwrap();
    assert_eq!(a["a"], 21);
    assert_eq!(a["b"], 21);
}

#[test]
fn globals_pinned_to_different_versions_request_distinct_inputs() {
    let engine = load(VERSIONED.replace("PIN_B", "2026-02-01"));
    let plan = engine.plan("bon").unwrap();
    let open = plan.evaluate("2026-07-01", "2026-07-01", data! {}).unwrap();
    let newer = &open["b"].violations()[0].path;
    assert!(open["a"].needed().contains("tarief.btw"));
    assert!(!open["a"].needed().contains(newer));
    assert!(open["b"].needed().contains(newer));
    assert!(!open["b"].needed().contains("tarief.btw"));
    let mut inputs = data! {"tarief.btw":InputValue::Percent(21.into())};
    inputs.insert(newer, InputValue::Percent(9.into()));
    let a = plan.evaluate("2026-07-01", "2026-07-01", inputs).unwrap();
    assert_eq!(a["a"], 21);
    assert_eq!(a["b"], 9);
}

#[test]
fn global_is_a_reserved_word() {
    let as_data = document::load_err("spec s\n\ndata global: 5\n");
    assert_eq!(as_data,"source-1.lemma:3:6: 'global' is a reserved keyword and cannot be used as a name Choose a different name that is not a reserved keyword");
    let as_alias = document::load_err("spec t\n\ndata x: 1\n\n\nspec s\n\nuses global: t\n");
    assert_eq!(as_alias,"source-1.lemma:8:6: 'global' is a reserved keyword and cannot be used after 'uses' Declare 'global spec' at the definition and import it with 'uses'");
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

#[test]
fn pinned_global_slots_read_the_version_their_pin_selects() {
    let engine = load(PINNED_GLOBAL);
    let plan = engine.plan("bon").unwrap();
    let open = plan.evaluate("2026-06-01", "2026-06-01", data! {}).unwrap();
    let earlier = &open["vroeg_bedrag"].violations()[0].path;
    let later = &open["laat_bedrag"].violations()[0].path;
    assert_eq!(earlier, "tarief@63713433600000000.btw");
    assert_eq!(later, "tarief@63808128000000000.btw_laag");
    let mut inputs = data! {"open.peildatum":InputValue::Date("2020-06-01".into())};
    inputs.insert(earlier, InputValue::Percent(21.into()));
    inputs.insert(later, InputValue::Percent(9.into()));
    let response = plan.evaluate("2026-06-01", "2026-06-01", inputs).unwrap();
    assert_eq!(response["vroeg_bedrag"], 21);
    assert_eq!(response["laat_bedrag"], 9);
    assert_eq!(response["vast_bedrag"], 9);
    assert_eq!(response["open_bedrag"], 21);
}

#[test]
fn pinned_global_lists_every_version_and_each_unset_pin() {
    let engine = load(PINNED_GLOBAL);
    let plan = engine.plan("bon").unwrap();
    let open = plan.evaluate("2026-06-01", "2026-06-01", data! {}).unwrap();
    assert_eq!(
        missing(&open, "vroeg_bedrag"),
        ["tarief@63713433600000000.btw"]
    );
    assert_eq!(
        missing(&open, "laat_bedrag"),
        ["tarief@63808128000000000.btw_laag"]
    );
    assert_eq!(missing(&open, "open_bedrag"), ["open.peildatum"]);
    let answer = plan
        .evaluate(
            "2026-06-01",
            "2026-06-01",
            data! {"tarief@63808128000000000.btw_laag":InputValue::Percent(9.into())},
        )
        .unwrap();
    assert_eq!(
        missing(&answer, "vroeg_bedrag"),
        ["tarief@63713433600000000.btw"]
    );
    assert_eq!(missing(&answer, "open_bedrag"), ["open.peildatum"]);
    assert_eq!(answer["laat_bedrag"], 9);
}

#[test]
fn an_effective_binding_must_exist_in_every_selected_version() {
    let code = PINNED_GLOBAL.replace(
        "uses tarief\n  -> effective peildatum",
        "uses tarief\n  -> effective peildatum\n  -> with btw: 21%",
    );
    let message = document::load_planning_err(&code);
    assert_eq!(
        message,
        "source-1.lemma:237..250: unknown input btw on tarief effective 2023-01-01T00:00:00Z"
    );
}

#[test]
fn a_fixed_override_leaves_dynamic_consumers_independent() {
    let code = PINNED_GLOBAL.replace(
        "uses vast: tarief 2024-01-01\n",
        "uses vast: tarief 2024-01-01\n  -> with btw_laag: 9%\n",
    );
    let engine = load(code);
    let a = engine
        .evaluate("bon", "2026-06-01", "2026-06-01", data! {})
        .unwrap();
    assert_eq!(a["vast_bedrag"], 9);
    assert!(a["open_bedrag"].needed().contains("open.peildatum"));
    assert_eq!(
        missing(&a, "laat_bedrag"),
        ["tarief@63808128000000000.btw_laag"]
    );
}

// A provider of one body of a global binds nothing of another body: a key for a field
// only that other body declares is not sealed by it.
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
    let plan = engine.plan("bon").unwrap();
    let response = plan
        .evaluate(
            "2026-06-01",
            "2026-06-01",
            data! {"tarief@63713433600000000.btw":InputValue::Percent(21.into())},
        )
        .unwrap();
    assert_eq!(response["vast_bedrag"], 9);
    let supplied = plan
        .evaluate(
            "2026-06-01",
            "2026-06-01",
            data! {"tarief@63808128000000000.btw_laag":InputValue::Percent(6.into())},
        )
        .unwrap();
    assert_eq!(supplied.get("laat.bedrag").unwrap(), 6);
    assert_eq!(supplied["vast_bedrag"], 9);
    let sealed = plan
        .evaluate(
            "2026-06-01",
            "2026-06-01",
            data! {"vast.tarief.btw_laag":InputValue::Percent(6.into())},
        )
        .err()
        .expect("the local binding is sealed");
    assert_eq!(sealed.to_string(), "invalid request: Intake");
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
    assert_eq!(
        message,
        "source-1.lemma:318..331: ambiguous unit usd, use p.money.usd or x.rates.money.usd"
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
    let engine = load(code);
    let inputs = data! {
      "tarief@63713433600000000.btw": InputValue::Percent(21.into()),
      "x.peildatum": InputValue::Date("2021-01-01".into())
    };
    let response = engine
        .evaluate("s", "2026-06-01", "2026-06-01", inputs)
        .expect("evaluation must succeed");
    assert_eq!(response["own"], 9);
    assert_eq!(response["via_x"], 21);
}

// A member chain through an `-> effective` global slot of a used spec needs that slot's
// pin, read on the used instance.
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
    let plan = engine.plan("bon").unwrap();
    assert_eq!(
        missing(
            &plan.evaluate("2026-06-01", "2026-06-01", data! {}).unwrap(),
            "direct"
        ),
        ["open.peildatum"]
    );
    let response=plan.evaluate("2026-06-01", "2026-06-01", data!{"tarief@63713433600000000.btw":InputValue::Percent(21.into()),"tarief@63808128000000000.btw_laag":InputValue::Percent(6.into()),"open.peildatum":InputValue::Date("2021-01-01".into())}).unwrap();
    assert_eq!(response["direct"], 21);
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
#[test]
fn a_provider_wired_to_data_below_it_evaluates() {
    let engine = load(PROVIDER_FROM_BELOW);
    let (loaded_sender, loaded) = std::sync::mpsc::channel();
    let (result_sender, result) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let plan = engine.plan("test_article").unwrap();
        loaded_sender
            .send(())
            .expect("the test thread waits for the load");
        let response = plan.evaluate("2026", "2026", data! {}).unwrap();
        result_sender
            .send(response["per_ce"].amount_in("eur_per_pack").unwrap())
            .expect("the test thread waits for the result");
    });
    loaded.recv().expect("the spec loads");
    let per_ce = result
        .recv_timeout(std::time::Duration::from_millis(100))
        .expect("evaluation of test_article must finish");
    assert!(!per_ce.is_negative());
    assert_eq!(per_ce.numerator().limbs, [39]);
    assert_eq!(per_ce.denominator().limbs, [50]);
}

// Each use owns its unit table, including instances with shared inputs.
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
    let message = document::load_err(code);
    assert_eq!(message,"source-1.lemma:961..985: ambiguous unit usd_per_kg, use scales.mass_price.usd_per_kg or filling.scales.mass_price.usd_per_kg");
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
    assert_eq!(message,"Circular dependency (data: component, scales.pack_weight) at source-1.lemma:37..63 at source-1.lemma:506..549 at source-1.lemma:506..549 at source-1.lemma:551..614 at source-1.lemma:571..614");
}
