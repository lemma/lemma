#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn extension_with_no_new_units_uses_the_imported_parent_table() {
    let source = "spec exchange
data money: measure -> unit eur: 1 -> unit cent: 0.01

spec payroll
uses market: exchange
data salary: market.money -> minimum 0 market.eur
data wage: salary -> minimum 1 market.cent
rule payment: 125 wage.cent as salary.eur as number";
    assert_eq!(document::formatted(source, "payroll", "payment"), "1.25");
}

#[test]
fn reordered_factors_share_a_signature_after_qualification() {
    let message = document::load_planning_err(
        "spec shipping
data length: measure -> unit meter: 1
data mass: measure -> unit kilogram: 1
data moment: measure -> unit load_moment: meter * kilogram
data torque_mass: measure -> unit counterweight_moment: mass.kilogram * length.meter",
    );
    assert!(message.contains("ambiguous unit signature"), "{message}");
    assert!(message.contains("load_moment"), "{message}");
    assert!(message.contains("counterweight_moment"), "{message}");
}

#[test]
fn unknown_factor_names_its_compound_and_the_full_reference() {
    let message = document::load_planning_err(
        "spec rates
data money: measure -> unit eur: 1
data price: measure -> unit eur_per_tonne: eur / money.tonne",
    );
    assert!(message.contains("Unknown unit 'money.tonne'"), "{message}");
    assert!(message.contains("eur_per_tonne"), "{message}");
}

#[test]
fn range_suggestion_checks_both_unit_names_before_reporting_an_unnamed_type() {
    let message = document::load_planning_err(
        "spec freight
data mass: measure -> unit kilogram: 1
data band: measure range -> suggest 1 kilogram...3 tonne",
    );
    assert!(message.contains("Unknown unit 'tonne'"), "{message}");
}

#[test]
fn direct_import_exposes_declared_units_only() {
    let source = "spec scoring
data rating: ratio -> unit point: 1000
data money: measure -> unit eur: 100 -> unit cent: 1
spec middle
uses scoring
data own: ratio -> unit point: 100
spec outer
uses middle
rule score: 50 point as number";
    assert_eq!(document::formatted(source, "outer", "score"), "0.5");
    let private = format!("{source}\nrule price: 3 eur as cent as number");
    assert!(document::load_err(&private).contains("Unknown unit 'eur'"));
    for ty in ["money", "money list", "money range", "money range list"] {
        let public = private.replace(
            "spec outer",
            &format!("data prices: scoring.{ty}\nspec outer"),
        );
        assert_eq!(document::formatted(&public, "outer", "price"), "300");
    }
    let ambiguous = source.replace("uses middle", "uses middle\nuses scoring");
    assert!(document::load_err(&ambiguous).contains("point"));
}

#[test]
fn unrelated_currency_versions_leave_mass_unchanged() {
    let source = "spec fx
data money: measure
  -> unit eur: 1

spec fx 2026-01-01
data money: measure
  -> unit eur: 2

spec invoice
data booking_date: date
data mass: measure
  -> unit kg: 1
uses fx
  -> effective booking_date
rule weight: 5 kg";
    let engine = document::load_ok(source);
    let plan = engine.plan("invoice").unwrap();
    for date in ["2025-03-01", "2026-03-01"] {
        let result = plan
            .evaluate(
                "2026",
                "2026",
                lemma_engine::data! {"booking_date":lemma_engine::InputValue::Date(date.into())},
            )
            .unwrap();
        document::assert_amount(&result["weight"], "kg", 5, 1);
    }
    let result = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert!(result["weight"].needed().is_empty());
    let invalid = source.replace("5 kg", "5 eur");
    assert!(document::load_err(&invalid).contains("different measures"));
}

#[test]
fn each_row_sizes_the_callers_amount_in_its_own_currency() {
    let source = "spec line
data base: number
data money: measure
  -> unit eur: 1
  -> unit usd: eur_per_usd
rule eur_per_usd:
  base / 10

spec probe
uses line
data lines: line list
data total: line.money
rule literal:
  lines -> sum((1 lines.money.usd) as eur)
rule out:
  lines -> sum(total as lines.money.usd as number)";
    let plan = document::load_ok(source).plan("probe").unwrap();
    let a = plan
        .evaluate(
            "2026",
            "2026",
            lemma_engine::data! {"total":"4 eur","lines":[{"base":5}]},
        )
        .unwrap();
    assert_eq!(a["out"], 8);
    let b = plan
        .evaluate(
            "2026",
            "2026",
            lemma_engine::data! {"total":"10 eur","lines":[{"base":20},{"base":50}]},
        )
        .unwrap();
    assert_eq!(b["out"], 7);
    document::assert_amount(&b["literal"], "eur", 7, 1);
    assert!(
        document::load_err(format!("{source}\nrule invalid: total as lines.money.usd"))
            .contains("lines")
    );
}

#[test]
fn receiving_row_sizes_a_tariff_using_a_computed_scale() {
    let source = "spec stap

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
  stappen -> sum stappen.kosten";
    let plan = document::load_ok(source).plan("houder").unwrap();
    let a = plan
        .evaluate(
            "2026",
            "2026",
            lemma_engine::data! {"gewicht":2,"stappen":[{"tarief":"2 eur_per_stuk"}]},
        )
        .unwrap();
    assert_eq!(a["totaal"], 1);
    let missing = plan
        .evaluate(
            "2026",
            "2026",
            lemma_engine::data! {"stappen":[{"tarief":"2 eur_per_stuk"}]},
        )
        .unwrap();
    assert!(missing["totaal"].needed().contains("gewicht"));
}

#[test]
fn extension_arithmetic_keeps_the_same_scale_in_either_import_order() {
    let source = "spec base
data energy: measure
    -> unit kcal: 1
data distance: measure
    -> unit meter: 1
data burn: measure
    -> unit kcal_per_meter: kcal/meter

spec tracks
uses base
data burn: base.burn
    -> unit kcal_per_lap: 0.02 kcal/meter

spec node
uses base
uses tracks
data rate: tracks.burn
rule plain:
    10 kcal / (2 meter)
rule total:
    plain + rate
rule difference:
    plain - rate
rule per_meter: total as kcal_per_meter
rule per_lap: total as kcal_per_lap";
    for imports in ["uses base\nuses tracks", "uses tracks\nuses base"] {
        let text = source.replace("uses base\nuses tracks", imports);
        let plan = document::load_ok(&text).plan("node").unwrap();
        let a = plan
            .evaluate(
                "2026",
                "2026",
                lemma_engine::data! {"rate":"3 kcal_per_lap"},
            )
            .unwrap();
        assert!(plan
            .units("2026", "plain")
            .unwrap()
            .contains(&"kcal_per_lap"));
        let laps = a["plain"]
            .amount_in("kcal_per_lap")
            .expect("fixed conversion");
        assert_eq!(laps.numerator().limbs, [250]);
        assert_eq!(laps.denominator().limbs, [1]);
        document::assert_amount(&a["per_meter"], "kcal_per_meter", 253, 50);
        document::assert_amount(&a["per_lap"], "kcal_per_lap", 253, 1);
    }
}

#[test]
fn actual_storage_units_follow_the_supplied_pallet_weight() {
    let source = "spec currencies

uses units: lemma std

data money: measure
    -> unit eur: 1

data weight_price: measure
    -> unit eur_per_kg: eur/units.kilogram

spec storage

uses units: lemma std

uses currencies

data pallet_weight: units.mass

data weight: units.mass
    -> unit pallet: pallet_in_kilogram

data price: currencies.weight_price
    -> unit eur_per_pallet: eur/pallet

data weekly_price: measure
    -> unit eur_per_pallet_per_week: eur_per_pallet/units.week

data term: units.duration

data weekly: weekly_price

rule pallet_in_kilogram:
    pallet_weight as units.kilogram as number

rule storage_cost:
    term * weekly";
    let a=document::load_ok(source).evaluate("storage","2026","2026", lemma_engine::data!{"pallet_weight":"100 kilogram","term":"2 week","weekly":"1 eur_per_pallet_per_week"}).unwrap();
    document::assert_amount(&a["storage_cost"], "eur_per_kg", 1, 50);
}

#[test]
fn copied_row_applies_a_named_local_unit_in_the_receiving_row() {
    let source = "spec bewerking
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
rule totaal: exw.totaal";
    assert_eq!(document::formatted(source, "probe", "totaal"), "14");
}

#[test]
fn reexported_dynamic_units_use_the_declaring_instance() {
    let source = "spec tracks
data track_length: number
data rate: number
data energy: measure
    -> unit kcal: 1
    -> unit snack: rate
data distance: measure
    -> unit meter: 1
    -> unit lap: track_length
data burn: measure
    -> unit snack_per_meter: snack/meter
    -> unit kcal_per_lap: kcal/lap

spec part
uses tracks
    -> with track_length: track_length
data track_length: number
data burn: tracks.burn
rule effort:
    burn

spec node
uses part
    -> with track_length: track_length
data segments: number
rule track_length:
    segments * 10
rule total:
    part.effort";
    let a = document::load_ok(source)
        .evaluate(
            "node",
            "2026",
            "2026",
            lemma_engine::data! {"segments":5,"part.burn":"100 kcal_per_lap","part.tracks.rate":2},
        )
        .unwrap();
    document::assert_amount(&a["total"], "kcal_per_lap", 100, 1);
    let snack = a["total"]
        .amount_in("snack_per_meter")
        .expect("energy rate");
    assert_eq!(snack.numerator().limbs, [1]);
    assert_eq!(snack.denominator().limbs, [1]);
}

#[test]
fn nested_sums_expose_fixed_units_without_borrowing_a_row_rate() {
    let source = "spec article
data rate: number
data money: measure -> unit eur: 1 -> unit usd: rate
data price: money
spec line
uses article
rule cost: article.price
spec basket
uses line
data lines: line list
  -> with article.price: 12 eur, article.rate: 2
  -> with article.price: 20 eur, article.rate: 4
rule total: lines -> sum cost";
    let p = document::load_ok(source).plan("basket").unwrap();
    let a = p.evaluate("2026", "2026", lemma_engine::data! {}).unwrap();
    assert_eq!(p.units("2026", "total").unwrap(), ["eur"]);
    document::assert_amount(&a["total"], "eur", 32, 1);
    assert!(a["total"].amount_in("usd").is_none());
}

#[test]
fn amount_projected_from_a_rule_has_a_unit_before_the_row_is_selected() {
    let source = "spec holder
data money: measure -> unit eur: 1
data amount: money
spec wrapper
uses holder -> with amount: 5 eur
spec line
uses wrapper
data quantity: number
spec order
uses line
data lines: line list -> with quantity: 1
rule first_holder: (lines -> first).wrapper.holder
rule first_amount: first_holder.amount";
    let p = document::load_ok(source).plan("order").unwrap();
    assert_eq!(p.units("2026", "first_amount").unwrap(), ["eur"]);
    let a = p.evaluate("2026", "2026", lemma_engine::data! {}).unwrap();
    document::assert_amount(&a["first_amount"], "eur", 5, 1);
}
