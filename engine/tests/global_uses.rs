#![cfg(feature = "compiler")]

//! Book inputs are shared by alias and version. Bindings belong to a branch.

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
                Err(lemma_engine::Error::Input(_)
                    | lemma_engine::Error::UnknownInput {
                        path: _,
                        suggestion: None
                    })
            ),
            "{key}"
        );
    }
    let a = plan
        .evaluate("2026", "2026", data! {"scales.eur_usd_rate":2})
        .unwrap();
    assert!(!a["filling_per_pack"].open().contains("scales.eur_usd_rate"));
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
        .open()
        .contains("scales.eur_usd_rate"));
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
    let engine = load(source(consumer));
    let response = engine
        .evaluate(
            "article",
            "2026",
            "2026",
            data! {"kilo.eur_usd_rate":InputValue::Decimal("1.25".parse().unwrap())},
        )
        .unwrap();
    assert_eq!(response["kilo_weight"].format(), Some("1"));
    assert_converted(&response["kilo_price"], "eur_per_kg", 8, 5);
    let open = engine
        .evaluate("article", "2026", "2026", data! {})
        .unwrap();
    assert_eq!(missing(&open, "kilo_price"), ["kilo.eur_usd_rate"]);
    let error = engine
        .evaluate("article", "2026", "2026", data! {"kilo.pack_weight":2})
        .err()
        .expect("sealed input")
        .to_string();
    assert_eq!(error, "The request could not be processed.");
}

// Forward the test values to each branch that participates in the calculation.

const ARTICLE_TEST: &str = r#"
spec article_test

uses lemma units
uses global scales
  -> with eur_usd_rate: 1.25
  -> with pack_weight: 260 units.mass.gram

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
    assert!(response.iter().all(|(_, rule)| rule.open().is_empty()));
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
    assert_eq!(error, "The request could not be processed.");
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
    assert_eq!(error, "The request could not be processed.");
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
        matches!(plan.evaluate("2026","2026",data!{"porties.aantal":20}),Err(lemma_engine::Error::UnknownInput{path,suggestion:None}) if path=="porties.aantal")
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
  -> add regel

data metingen: meting list
  -> add meting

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

uses global scales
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
        "source-1.lemma:1244..1267: duplicate binding for eur_usd_rate"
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
  -> with scales.pack_weight: scales.pack_weight
  -> with price: 3 scales.mass_price.usd_per_kg

rule per_ce:
  filling.price_per_pack as eur_per_kg


spec test

uses global scales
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
        "uses global scales\n",
        "uses global scales\n\nuses global kilo: scales\n  -> with pack_weight: 1 scales.units.mass.kilogram\n\nrule fixed_weight: kilo.pack_in_kilogram\nrule shared_weight: scales.pack_in_kilogram\n",
    );
    let engine = load(source(&consumer));
    let a = engine
        .evaluate("article", "2026", "2026", data! {})
        .unwrap();
    assert_eq!(a["fixed_weight"], 1);
    assert!(a["shared_weight"].open().contains("scales.pack_weight"));
}
#[test]
fn plain_uses_next_to_a_global_stays_its_own_instance() {
    let consumer = r#"
spec article

uses filling: component
  -> with price: 2 eur_per_kg

uses global own: scales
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
  -> add a, b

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

uses global scales

rule instantie:
  scales


spec article

uses global scales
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

uses global scales

rule kg:
  scales.pack_in_kilogram


spec regel

uses lemma units

data weight: units.mass

uses global scales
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
  -> add a, b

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


book library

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
fn a_library_book_keeps_its_own_global() {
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
fn one_book_naming_two_bodies_for_one_global_is_a_planning_error() {
    let code = LIBRARY.replace(
        "uses conversion: library conversion",
        "uses exchange\n\nuses conversion: library conversion\n",
    );
    let code = code.replace(
        "book library",
        "spec exchange\nuses global library rates\n\nbook library",
    );
    let message = document::load_err(&code);
    assert_eq!(
        message,
        "source-1.lemma:325..335: global alias rates refers to different specs in the same book"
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
    assert!(open["a"].open().contains("tarief.btw"));
    assert!(!open["a"].open().contains(newer));
    assert!(open["b"].open().contains(newer));
    assert!(!open["b"].open().contains("tarief.btw"));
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
    assert_eq!(as_alias, "source-1.lemma:8:12: Expected a name, found ':'");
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
    assert_eq!(
        missing(&open, "vast_bedrag"),
        ["vast@63808128000000000.btw_laag"]
    );
    inputs.insert(
        "vast@63808128000000000.btw_laag",
        InputValue::Percent(9.into()),
    );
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
        "uses global tarief\n  -> effective peildatum",
        "uses global tarief\n  -> effective peildatum\n  -> with btw: 21%",
    );
    let message = document::load_planning_err(&code);
    assert_eq!(
        message,
        "source-1.lemma:230..243: Unknown input 'btw' on tarief effective 2023-01-01T00:00:00Z."
    );
}

#[test]
fn a_fixed_override_leaves_dynamic_consumers_independent() {
    let code = PINNED_GLOBAL.replace(
        "uses global vast: tarief 2024-01-01\n",
        "uses global vast: tarief 2024-01-01\n  -> with btw_laag: 9%\n",
    );
    let engine = load(code);
    let a = engine
        .evaluate("bon", "2026-06-01", "2026-06-01", data! {})
        .unwrap();
    assert_eq!(a["vast_bedrag"], 9);
    assert!(a["open_bedrag"].open().contains("open.peildatum"));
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
    assert_eq!(sealed.to_string(), "The request could not be processed.");
}

// A unit sized by a global, reached through a provider of this spec and through a
// consumer slot `uses global x` whose instance is outside every provider: two instances,
// so a bare unit is ambiguous.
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
    let message = document::load_err(code);
    assert_eq!(
        message,
        "source-1.lemma:325..338: ambiguous unit usd, use p.money.usd or x.rates.money.usd"
    );
}

// A consumer slot `uses global x` reads the global's instance, outside every provider:
// an `-> effective` slot inside it does not read this spec's provider.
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

uses global scales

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
    let message = document::load_err(code);
    assert_eq!(message,"source-1.lemma:1101..1120: ambiguous unit eur_per_pack, use scales.mass_price.eur_per_pack or filling.scales.mass_price.eur_per_pack");
}

// A provider wired to a slot below it whose own type carries the unit the provided
// field sizes is a real cycle: reading the slot needs the scale, and the scale reads
// the slot. Planning rejects it.
#[test]
fn a_provider_wired_to_a_slot_its_unit_sizes_is_a_planning_cycle() {
    let code = PROVIDER_FROM_BELOW.replace(
        "data pack_net_weight: units.mass",
        "data pack_net_weight: scales.pack_mass",
    );
    let message = document::load_err(&code);
    assert_eq!(message,"source-1.lemma:32..60: Circular dependency (data: component, scales.pack_weight)\nsource-1.lemma:521..564: Related dependency\nsource-1.lemma:566..629: Related dependency\nsource-1.lemma:586..629: Related dependency");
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

fn needed_by(code: &str, spec: &str, key: &str) -> Vec<String> {
    let engine = document::load_ok(code);
    let plan = engine.plan(spec).unwrap();
    let schema = plan.input_schema("2026").expect("schema");
    plan.needed_by("2026", key)
        .unwrap_or_else(|| panic!("'{key}' is not listed: {}", schema["properties"]))
        .into_iter()
        .map(str::to_string)
        .collect()
}

/// The inputs of the evaluated spec that some rule reads.
fn listed_inputs(code: &str, spec: &str) -> Vec<String> {
    let engine = document::load_ok(code);
    let schema = engine
        .plan(spec)
        .unwrap()
        .input_schema("2026")
        .expect("schema");
    schema["properties"]
        .as_object()
        .expect("properties")
        .iter()
        .filter(|(_, property)| {
            property["x-lemma-needed-by-rules"]
                .as_array()
                .is_some_and(|rules| !rules.is_empty())
        })
        .map(|(key, _)| key.clone())
        .collect()
}

#[test]
fn show_lists_a_global_that_only_request_rows_read() {
    assert_eq!(
        needed_by(ROWS_READING_A_GLOBAL, "sheet", "settings.factor"),
        ["overall"]
    );
    assert_eq!(
        listed_inputs(ROWS_READING_A_GLOBAL, "sheet"),
        ["lines", "settings.factor"]
    );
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
        needed_by(&code, "binder", "settings.factor"),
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
    assert_eq!(needed_by(&code, "report", "settings.factor"), ["doubled"]);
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
    assert_eq!(needed_by(&code, "opening", "settings.factor"), ["amount"]);
}

#[test]
fn show_lists_what_a_provider_reads_for_request_rows() {
    let code = ROWS_READING_A_GLOBAL.to_string()
        + r#"

spec office

uses global settings
  -> with factor: own_factor

uses line
  -> with settings.factor: settings.factor

data own_factor: number

data lines: line list

rule overall:
  lines -> sum lines.total
"#;
    assert_eq!(needed_by(&code, "office", "own_factor"), ["overall"]);
    // The binding fills the settings of `line`. The rows of its own `parts` read the
    // shared input, because a binding on one import does not fill its siblings.
    assert_eq!(
        listed_inputs(&code, "office"),
        ["own_factor", "lines", "settings.factor"]
    );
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
        needed_by(code, "sheet", "scales.laps_per_meter"),
        ["overall"]
    );
}

#[test]
fn every_key_missing_data_names_is_listed_in_show() {
    let engine = document::load_ok(ROWS_READING_A_GLOBAL);
    let plan = engine.plan("sheet").unwrap();
    let answer = plan
        .evaluate("2026", "2026", data! {"lines":[{"amount":3}]})
        .unwrap();
    for (name, outcome) in answer.iter() {
        for cause in outcome.violations() {
            assert!(outcome.open().contains(&cause.path), "{name}: {cause:?}");
            assert!(
                plan.needed_by("2026", &cause.path).is_some(),
                "'{}' is not in Show",
                cause.path
            );
        }
    }
    assert_eq!(missing(&answer, "overall"), ["settings.factor"]);
}

#[test]
fn the_row_schema_has_no_global_key() {
    let engine = document::load_ok(ROWS_READING_A_GLOBAL);
    let schema = engine.plan("sheet").unwrap().input_schema("2026").unwrap();
    let definitions = schema["$defs"].as_object().expect("$defs");
    assert!(!definitions.is_empty());
    for (name, definition) in definitions {
        let Some(properties) = definition["properties"].as_object() else {
            continue;
        };
        assert!(
            !properties.keys().any(|key| key.starts_with("settings")),
            "the row {name} names a global key: {properties:?}"
        );
    }
    assert!(schema["properties"]["settings.factor"].is_object());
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

/// The provider's fields, passed on to an import that reads the global.
fn forwarded(prefix: &str) -> String {
    ["factor", "other", "deep.q"]
        .map(|field| format!("\n  -> with {prefix}settings.{field}: settings.{field}"))
        .concat()
}

/// `key` is what rule `r` of `main`, with `provider`, misses over one request row, and
/// Show lists it with `r` as its reader.
fn assert_provider_data_is_listed(provided: &str, provider: &str, member: &str, key: &str) {
    let line = format!("uses line{}\n\ndata lines: line list", forwarded(""));
    let sheet = format!(
        "uses sheet{}\n\ndata sheets: sheet list",
        forwarded("line.")
    );
    for (body, rows) in [
        (
            format!("{line}\n\nrule r:\n  lines -> sum lines.{member}\n"),
            data! {"lines":[{"amount":1}]},
        ),
        (
            format!("{line}\n\nrule r:\n  (lines -> first).{member}\n"),
            data! {"lines":[{"amount":1}]},
        ),
        (
            format!("{line}\n\nrule r:\n  lines -> where {member} > 0 -> count\n"),
            data! {"lines":[{"amount":1}]},
        ),
        (
            format!("{sheet}\n\nrule r:\n  sheets -> sum sheets.{member}\n"),
            data! {"sheets":InputValue::Rows(vec![data! {"lines":[{"amount":1}]}])},
        ),
    ] {
        let code = format!("{provided}\nspec main\n\n{provider}\n{body}");
        let answer = document::load_ok(&code)
            .evaluate("main", "2026", "2026", rows)
            .expect("evaluation must succeed");
        assert_eq!(missing(&answer, "r"), [key], "{body}");
        let readers = needed_by(&code, "main", key);
        assert!(readers.contains(&"r".to_string()), "{body}: {readers:?}");
    }
}

#[test]
fn show_lists_a_provider_field_bound_to_data() {
    assert_provider_data_is_listed(
        PROVIDED,
        "uses global settings\n  -> with factor: own\n  -> with other: 1\n\ndata own: number\n",
        "by_factor",
        "own",
    );
}

#[test]
fn show_lists_a_provider_field_bound_to_a_rule() {
    assert_provider_data_is_listed(
        PROVIDED,
        "uses global settings\n  -> with factor: own_factor\n  -> with other: 1\n\ndata own: number\n\nrule own_factor:\n  own + 1\n",
        "by_both",
        "own",
    );
}

#[test]
fn show_lists_a_provider_field_bound_to_data_of_an_import() {
    assert_provider_data_is_listed(
        PROVIDED,
        "uses more\n\nuses global settings\n  -> with factor: more.n\n  -> with other: 1\n",
        "by_factor",
        "more.n",
    );
}

#[test]
fn show_lists_a_provider_field_bound_to_a_rule_of_an_import() {
    assert_provider_data_is_listed(
        PROVIDED,
        "uses more\n\nuses global settings\n  -> with factor: more.next\n  -> with other: 1\n",
        "by_both",
        "more.n",
    );
}

#[test]
fn show_lists_a_provider_field_bound_to_a_rule_over_rules_of_an_import() {
    assert_provider_data_is_listed(
        PROVIDED,
        "uses more\n\nuses global settings\n  -> with factor: more.same\n  -> with other: 1\n",
        "by_factor",
        "more.n",
    );
}

#[test]
fn show_lists_a_provider_field_bound_to_data_of_another_global() {
    assert_provider_data_is_listed(
        PROVIDED,
        "uses global more\n\nuses global settings\n  -> with factor: more.n\n  -> with other: 1\n",
        "by_factor",
        "more.n",
    );
}

#[test]
fn show_lists_a_provider_field_bound_to_a_rule_of_another_global() {
    assert_provider_data_is_listed(
        PROVIDED,
        "uses global more\n\nuses global settings\n  -> with factor: more.next\n  -> with other: 1\n",
        "by_factor",
        "more.n",
    );
}

#[test]
fn show_lists_a_provider_field_of_an_import_of_the_global() {
    assert_provider_data_is_listed(
        PROVIDED,
        "uses global settings\n  -> with deep.q: own\n\ndata own: number\n",
        "by_level",
        "own",
    );
}

// =============================================================================
// Missing data of a provider bound to a rule of an import
// =============================================================================

fn assert_missing_through_import(provided: &str, uses: &str, expected: &str) {
    let engine = document::load_ok(format!(
        "{provided}\nspec main\n\n{uses}\nuses line\n  -> with amount: 3{}\n\nrule r:\n  line.by_factor\n",
        forwarded("")
    ));
    let answer = engine.evaluate("main", "2026", "2026", data! {}).unwrap();
    assert_eq!(missing(&answer, "r"), [expected]);
}

#[test]
fn an_import_reading_a_provider_bound_to_a_rule_of_an_import_misses_its_data() {
    assert_missing_through_import(
        PROVIDED,
        "uses more\n\nuses global settings\n  -> with factor: more.next\n",
        "more.n",
    );
}

#[test]
fn an_import_reading_a_provider_bound_to_a_rule_of_a_global_misses_its_data() {
    assert_missing_through_import(
        PROVIDED,
        "uses global more\n\nuses global settings\n  -> with factor: more.next\n",
        "more.n",
    );
}

// =============================================================================
// Rows that read a provided global, as a result
// =============================================================================

/// `main` with a rule that yields rows, and the path of its first row.
fn rows_as_result(provider: &str) -> [(String, &'static str); 3] {
    [
        ("rows", "r.1"),
        ("rows -> first", "r"),
        ("rows -> where amount > 0", "r.1"),
    ]
    .map(|(yields, row)| {
        (
            format!(
                "{PROVIDED}\nspec main\n\n{provider}\nuses line{}\n\ndata rows: line list\n  -> add amount: 3\n\nrule r:\n  {yields}\n",
                forwarded("")
            ),
            row,
        )
    })
}

/// A rule that yields the rows gives them, with the provided factor in their rules.
fn assert_rows_as_result(provider: &str, inputs: &[(&str, i64)], by_factor: i64) {
    for (code, row) in rows_as_result(provider) {
        let mut supplied = lemma_engine::Data::new();
        for &(key, value) in inputs {
            supplied.insert(key, value);
        }
        let answer = document::load_ok(&code)
            .evaluate("main", "2026", "2026", supplied)
            .expect("evaluation must succeed");
        assert!(answer["r"].value().is_some(), "{code}: {:?}", answer["r"]);
        let member = answer
            .get(&format!("{row}.by_factor"))
            .unwrap_or_else(|| panic!("{row}.by_factor is missing: {code}"));
        assert_eq!(member, by_factor, "{code}");
    }
}

#[test]
fn rows_as_result_with_a_provider_bound_to_a_literal() {
    assert_rows_as_result(
        "uses global settings\n  -> with factor: 2\n  -> with other: 1\n  -> with deep.q: 1\n",
        &[],
        6,
    );
}

#[test]
fn rows_as_result_with_a_provider_bound_to_data() {
    assert_rows_as_result(
        "uses global settings\n  -> with factor: own\n  -> with other: 1\n  -> with deep.q: 1\n\ndata own: number\n",
        &[("own", 2)],
        6,
    );
}

#[test]
fn rows_as_result_with_a_provider_bound_to_a_rule() {
    assert_rows_as_result(
        "uses global settings\n  -> with factor: own_factor\n  -> with other: 1\n  -> with deep.q: 1\n\ndata own: number\n\nrule own_factor:\n  own + 1\n",
        &[("own", 1)],
        6,
    );
}

#[test]
fn rows_as_result_with_a_provider_bound_to_data_of_an_import() {
    assert_rows_as_result(
        "uses more\n\nuses global settings\n  -> with factor: more.n\n  -> with other: 1\n  -> with deep.q: 1\n",
        &[("more.n", 2)],
        6,
    );
}

#[test]
fn rows_as_result_with_a_provider_bound_to_a_rule_of_an_import() {
    assert_rows_as_result(
        "uses more\n\nuses global settings\n  -> with factor: more.next\n  -> with other: 1\n  -> with deep.q: 1\n",
        &[("more.n", 1)],
        6,
    );
}

#[test]
fn rows_as_result_with_a_provider_that_leaves_a_field_to_the_global() {
    assert_rows_as_result(
        "uses global settings\n  -> with factor: 2\n",
        &[("settings.other", 1), ("settings.deep.q", 1)],
        6,
    );
}

/// The rules of the rows miss what the provider reads, named in the evaluated spec.
#[test]
fn rows_as_result_with_a_provider_that_misses_data() {
    for (provider, key) in [
        (
            "uses global settings\n  -> with factor: own\n\ndata own: number\n",
            "own",
        ),
        (
            "uses global settings\n  -> with factor: own_factor\n\ndata own: number\n\nrule own_factor:\n  own + 1\n",
            "own",
        ),
        (
            "uses more\n\nuses global settings\n  -> with factor: more.n\n",
            "more.n",
        ),
        (
            "uses more\n\nuses global settings\n  -> with factor: more.next\n",
            "more.n",
        ),
    ] {
        let [(code, row), ..] = rows_as_result(provider);
        let answer = document::load_ok(&code)
            .evaluate("main", "2026", "2026", data! {})
            .expect("evaluation must succeed");
        let causes = answer
            .get(&format!("{row}.by_factor"))
            .unwrap_or_else(|| panic!("{row}.by_factor is missing: {code}"))
            .violations();
        assert_eq!(causes.len(), 1, "{provider}: {causes:?}");
        assert_eq!(causes[0].requirement, Requirement::Present);
        assert_eq!(causes[0].path, key, "{provider}");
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
    assert_eq!(
        needed_by(code, "main", "settings.factor"),
        ["by_member", "by_sum", "scaled"]
    );
    assert_eq!(needed_by(code, "main", "scale.size"), ["sized"]);
    assert_eq!(needed_by(code, "main", "amount"), ["scaled"]);
}

#[test]
fn a_provider_bound_to_a_rule_over_rows_that_read_it_is_a_planning_cycle() {
    for rule in [
        "lines -> sum lines.by_factor",
        "(lines -> first).by_factor",
        "lines -> where by_factor > 0 -> count",
    ] {
        let message = document::load_planning_err(&format!(
            "{PROVIDED}\nspec main\n\nuses global settings\n  -> with factor: whole\n\nuses line\n  -> with settings.factor: settings.factor\n\ndata lines: line list\n\nrule whole:\n  {rule}\n"
        ));
        assert!(
            message.contains("Circular dependency (rules: whole"),
            "{rule}: {message}"
        );
    }
}

/// A written row fills a global of its own, whichever version of its spec is selected.
#[test]
fn a_written_row_fills_a_global_in_the_selected_version() {
    let component = "uses global scales\ndata price: number\nrule scaled: price * scales.factor\n";
    for (uses, list) in [
        ("uses c: component\n", "c"),
        ("uses component\n", "component"),
    ] {
        let code = format!(
            "spec scales\ndata factor: number\n\nspec component\n{component}\nspec component 2025-01-01\n{component}\nspec article\n{uses}data parts: {list} list\n  -> add scales.factor: 4, price: 5\n  -> add price: 5\nrule total: parts -> sum scaled\n"
        );
        let answer = document::load_ok(&code)
            .evaluate("article", "2026", "2026", data! {"scales.factor": 2})
            .expect("evaluate");
        assert_eq!(answer["total"].format(), Some("30"), "{code}");
    }
}

/// Rows of a recursive list read the shared input, also in an import of a row and in
/// rows that a request writes below it.
#[test]
fn rows_of_a_recursive_list_read_the_shared_input() {
    let written = "data sheets: sheet list\n  -> add line.amount: 1\n  -> add line.amount: 2\n";
    for (tail, mut input, expected) in [
        (
            "uses global settings\nuses line\n  -> with settings.factor: 3\ndata lines: line list\nrule total: lines -> sum lines.total\n",
            data! {"lines":[{"amount":1,"parts":[{"amount":2,"parts":[{"amount":1}]}]}]},
            "33",
        ),
        (
            "uses sheet\ndata sheets: sheet list\nrule total: sheets -> sum sheets.overall\n",
            data! {"sheets":[{"lines":[{"amount":1,"parts":[{"amount":2,"parts":[{"amount":1}]}]}]}]},
            "40",
        ),
        (
            "uses sheet\ndata sheets: sheet list\nrule total: sheets -> sum (sheets.line.total)\n",
            data! {"sheets":[{"line.amount":1,"line.parts":[{"amount":2,"parts":[{"amount":1}]}]}]},
            "40",
        ),
        (
            &format!("uses sheet\n{written}rule total: sheets -> sum (sheets.line.total)\n"),
            data! {},
            "30",
        ),
    ] {
        input.insert("settings.factor", 10);
        let answer = document::load_ok(format!("{ROWS_READING_A_GLOBAL}\nspec binder\n{tail}"))
            .evaluate("binder", "2026", "2026", input)
            .expect("evaluate");
        assert_eq!(answer["total"].format(), Some(expected), "{tail}");
    }
}
