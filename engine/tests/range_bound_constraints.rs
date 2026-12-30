#![cfg(feature = "compiler")]

//! Range endpoint (`lower`/`upper`) and width (`minimum`/`maximum`) constraints.

#[path = "support/document.rs"]
pub mod document;
use lemma_engine::parsing::{CommandArg, PrimitiveKind as Kind, TypeConstraintCommand as Bound};

fn assert_bounds(code: &str, field: &str, kind: Kind, expected: &[(Bound, &str)]) {
    let plan = document::load_ok(code).plan("s").expect("plan");
    assert_eq!(plan.primitive("2026-03-07", field), Some(kind));
    let bounds = plan
        .bounds("2026-03-07", field)
        .expect("static input bounds");
    assert_eq!(bounds.len(), expected.len());
    for (row, (command, value)) in bounds.iter().zip(expected) {
        assert_eq!(row.command, *command);
        assert_eq!(row.value.to_string(), *value);
    }
}

fn cargo_mass_shipment_ok() -> &'static str {
    r#"
spec s
data cargo_mass: measure
  -> unit kilogram: 1
  -> unit tonne: 1000

data shipment: cargo_mass range
  -> lower 100 kilogram
  -> upper 50 tonne
  -> minimum 500 kilogram
  -> maximum 2 tonne
  -> suggest 1 tonne...3 tonne

rule out: shipment
"#
}

// ─── A. Custom multi-unit measure ───────────────────────────────────────────
#[test]
fn custom_measure_range_accepts_cross_unit_bounds() {
    assert_bounds(
        cargo_mass_shipment_ok(),
        "shipment",
        Kind::MeasureRange,
        &[
            (Bound::Lower, "100 kilogram"),
            (Bound::Upper, "50 tonne"),
            (Bound::Minimum, "500 kilogram"),
            (Bound::Maximum, "2 tonne"),
        ],
    );
}

#[test]
fn custom_measure_range_rejects_lower_above_upper_across_units() {
    let code = r#"
spec s
data cargo_mass: measure
  -> unit kilogram: 1
  -> unit tonne: 1000

data shipment: cargo_mass range
  -> lower 3 tonne
  -> upper 1000 kilogram

rule out: shipment
"#;
    let err = document::load_err(code);
    assert!(
        err.to_lowercase().contains("lower") || err.to_lowercase().contains("invalid"),
        "expected lower>upper planning error, got: {err}"
    );
}

#[test]
fn custom_measure_range_rejects_width_minimum_above_maximum_across_units() {
    let code = r#"
spec s
data cargo_mass: measure
  -> unit kilogram: 1
  -> unit tonne: 1000

data shipment: cargo_mass range
  -> lower 100 kilogram
  -> upper 50 tonne
  -> minimum 3 tonne
  -> maximum 500 kilogram

rule out: shipment
"#;
    let err = document::load_err(code);
    assert!(
        err.to_lowercase().contains("minimum") || err.to_lowercase().contains("invalid"),
        "expected width minimum>maximum planning error, got: {err}"
    );
}

#[test]
fn custom_measure_range_default_fails_endpoint() {
    let code = r#"
spec s
data cargo_mass: measure
  -> unit kilogram: 1
  -> unit tonne: 1000

data shipment: cargo_mass range
  -> lower 100 kilogram
  -> upper 50 tonne
  -> minimum 500 kilogram
  -> maximum 2 tonne
  -> suggest 50 kilogram...1 tonne

rule out: shipment
"#;
    let err = document::load_err(code);
    assert!(
        err.to_lowercase().contains("below")
            || err.to_lowercase().contains("minimum")
            || err.to_lowercase().contains("lower")
            || err.to_lowercase().contains("suggest")
            || err.to_lowercase().contains("suggestion"),
        "expected suggestion endpoint failure, got: {err}"
    );
}

#[test]
fn custom_measure_range_default_fails_width() {
    let code = r#"
spec s
data cargo_mass: measure
  -> unit kilogram: 1
  -> unit tonne: 1000

data shipment: cargo_mass range
  -> lower 100 kilogram
  -> upper 50 tonne
  -> minimum 500 kilogram
  -> maximum 2 tonne
  -> suggest 1 tonne...1.1 tonne

rule out: shipment
"#;
    let err = document::load_err(code);
    assert!(
        err.to_lowercase().contains("span")
            || err.to_lowercase().contains("minimum")
            || err.to_lowercase().contains("width")
            || err.to_lowercase().contains("suggest")
            || err.to_lowercase().contains("suggestion"),
        "expected suggestion width failure (100kg span < 500kg minimum), got: {err}"
    );
}

#[test]
fn custom_measure_range_overlay_vetoes_endpoint() {
    use lemma_engine::InputValue::Amount;
    let code = cargo_mass_shipment_ok();
    let answer = document::load_ok(code).evaluate("s","2026-03-07","2026-03-07", lemma_engine::data!{"shipment":Amount(50.into(),"kilogram".into())..Amount(1.into(),"tonne".into())}).expect("evaluate");
    let violations = answer["out"].violations();
    assert_eq!(violations.len(), 1);
    assert_eq!(violations[0].path, "shipment");
    assert_eq!(violations[0].requirement, lemma_engine::Requirement::Lower);
    assert_eq!(
        violations[0].message.as_deref(),
        Some("The lower endpoint is below the minimum")
    );
}

#[test]
fn custom_measure_range_overlay_vetoes_width() {
    use lemma_engine::InputValue::Amount;
    let code = cargo_mass_shipment_ok();
    let answer = document::load_ok(code).evaluate("s","2026-03-07","2026-03-07", lemma_engine::data!{"shipment":Amount(1.into(),"tonne".into())..Amount(rust_decimal::Decimal::new(11,1).into(),"tonne".into())}).expect("evaluate");
    let violations = answer["out"].violations();
    assert_eq!(violations.len(), 1);
    assert_eq!(violations[0].path, "shipment");
    assert_eq!(
        violations[0].requirement,
        lemma_engine::Requirement::Minimum
    );
    assert_eq!(
        violations[0].message.as_deref(),
        Some("The span is below the minimum width")
    );
}

#[test]
fn custom_measure_range_rejects_foreign_unit() {
    let code = r#"
spec s
data cargo_mass: measure
  -> unit kilogram: 1
  -> unit tonne: 1000

data shipment: cargo_mass range
  -> lower 10 eur

rule out: shipment
"#;
    let err = document::load_err(code);
    assert!(
        err.to_lowercase().contains("eur") || err.to_lowercase().contains("unit"),
        "expected foreign unit error, got: {err}"
    );
}

#[test]
fn money_range_cross_unit_bounds() {
    let code = r#"
spec s
data money: measure
  -> unit eur: 1
  -> unit usd: 0.92

data band: money range
  -> lower 0 eur
  -> upper 100000 usd
  -> minimum 100 eur
  -> maximum 10000 usd
  -> suggest 1000 eur...5000 eur

rule out: band
"#;
    assert_bounds(
        code,
        "band",
        Kind::MeasureRange,
        &[
            (Bound::Lower, "0 eur"),
            (Bound::Upper, "100000 usd"),
            (Bound::Minimum, "100 eur"),
            (Bound::Maximum, "10000 usd"),
        ],
    );
}

#[test]
fn measure_range_cross_unit_bounds_over_named_type() {
    let code = r#"
spec s
data mass: measure
  -> unit kilogram: 1
  -> unit tonne: 1000
data band: mass range
  -> lower 100 kilogram
  -> upper 50 tonne
  -> minimum 500 kilogram
  -> maximum 2 tonne
  -> suggest 1 tonne...3 tonne

rule out: band
"#;
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(&mut engine, ("anon_measure_range.lemma", code)).expect("plan");
}

// ─── B. Accept / reject by range kind ───────────────────────────────────────

#[test]
fn number_range_accepts_all_four_commands() {
    let code = r#"
spec s
data tier: number range
  -> lower 0
  -> upper 100
  -> minimum 10
  -> maximum 50
  -> suggest 20...40

rule out: tier
"#;
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(&mut engine, ("number_range_ok.lemma", code)).expect("plan");
}

#[test]
fn ratio_range_accepts_all_four_commands() {
    let code = r#"
spec s
data band: ratio range
  -> lower 0%
  -> upper 100%
  -> minimum 10%
  -> maximum 50%
  -> suggest 20%...40%

rule out: band
"#;
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(&mut engine, ("ratio_range_ok.lemma", code)).expect("plan");
}

#[test]
fn date_range_accepts_all_four_commands() {
    let code = r#"
spec s
uses lemma units
data window: date range
  -> lower 2020-01-01
  -> upper 2030-12-31
  -> minimum 1 day
  -> maximum 90 day
  -> suggest 2024-01-01...2024-01-31

rule out: window
"#;
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(&mut engine, ("date_range_ok.lemma", code)).expect("plan");
}

#[test]
fn time_range_accepts_duration_width() {
    let code = r#"
spec s
uses lemma units
data shift: time range
  -> lower 09:00
  -> upper 17:00
  -> minimum 1 hour
  -> maximum 8 hour
  -> suggest 09:00...12:00

rule out: shift
"#;
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(&mut engine, ("time_range_ok.lemma", code)).expect("plan");
}

#[test]
fn scalar_rejects_lower_upper() {
    for ty in ["number", "measure", "date", "time", "ratio"] {
        let unit_line = if ty == "measure" {
            "  -> unit kilogram: 1\n"
        } else if ty == "ratio" {
            "  -> unit percent: 100\n"
        } else {
            ""
        };
        let arg = match ty {
            "number" => "0",
            "measure" => "0 kilogram",
            "date" => "2020-01-01",
            "time" => "09:00",
            "ratio" => "0%",
            _ => unreachable!(),
        };
        let code = format!(
            r#"
spec s
data x: {ty}
{unit_line}  -> lower {arg}
rule out: x
"#
        );
        let err = document::load_err(&code);
        assert!(
            err.to_lowercase().contains("lower") || err.to_lowercase().contains("invalid"),
            "scalar {ty} must reject lower, got: {err}"
        );
    }
}

#[test]
fn date_range_rejects_date_as_width() {
    let code = r#"
spec s
data window: date range
  -> minimum 2020-01-01

rule out: window
"#;
    let err = document::load_err(code);
    assert!(
        err.to_lowercase().contains("minimum") || err.to_lowercase().contains("invalid"),
        "expected reject date as width, got: {err}"
    );
}

#[test]
fn time_range_rejects_calendar_width() {
    let code = r#"
spec s
uses lemma units
data shift: time range
  -> minimum 1 month

rule out: shift
"#;
    let err = document::load_err(code);
    assert!(
        err.to_lowercase().contains("month")
            || err.to_lowercase().contains("calendar")
            || err.to_lowercase().contains("invalid")
            || err.to_lowercase().contains("duration"),
        "expected reject calendar on time range width, got: {err}"
    );
}

#[test]
fn number_range_rejects_negative_width() {
    let code = r#"
spec s
data tier: number range
  -> minimum -1

rule out: tier
"#;
    let err = document::load_err(code);
    assert!(
        err.to_lowercase().contains("negative")
            || err.to_lowercase().contains("minimum")
            || err.to_lowercase().contains("invalid"),
        "expected reject negative width, got: {err}"
    );
}

#[test]
fn number_range_rejects_lower_above_upper() {
    let code = r#"
spec s
data tier: number range
  -> lower 100
  -> upper 0

rule out: tier
"#;
    let err = document::load_err(code);
    assert!(
        err.to_lowercase().contains("lower") || err.to_lowercase().contains("invalid"),
        "expected lower>upper error, got: {err}"
    );
}

#[test]
fn number_range_rejects_width_minimum_above_maximum() {
    let code = r#"
spec s
data tier: number range
  -> minimum 50
  -> maximum 10

rule out: tier
"#;
    let err = document::load_err(code);
    assert!(
        err.to_lowercase().contains("minimum") || err.to_lowercase().contains("invalid"),
        "expected width min>max error, got: {err}"
    );
}

// ─── C. Date / time width fork ──────────────────────────────────────────────

#[test]
fn date_range_calendar_width_minimum() {
    let code = r#"
spec s
uses lemma units
data window: date range
  -> minimum 1 month
  -> suggest 2024-01-01...2024-03-01

rule out: window
"#;
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(&mut engine, ("date_calendar_width.lemma", code)).expect("plan");
}

#[test]
fn date_range_duration_width_minimum() {
    let code = r#"
spec s
uses lemma units
data window: date range
  -> minimum 7 day
  -> suggest 2024-01-01...2024-01-15

rule out: window
"#;
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(&mut engine, ("date_duration_width.lemma", code)).expect("plan");
}

#[test]
fn date_range_rejects_mixed_calendar_and_duration_width() {
    let code = r#"
spec s
uses lemma units
data window: date range
  -> minimum 1 month
  -> maximum 90 day

rule out: window
"#;
    let err = document::load_err(code);
    assert!(
        err.to_lowercase().contains("calendar")
            || err.to_lowercase().contains("duration")
            || err.to_lowercase().contains("mixed")
            || err.to_lowercase().contains("incompatible")
            || err.to_lowercase().contains("invalid"),
        "expected reject mixed calendar/duration width, got: {err}"
    );
}

#[test]
fn date_range_calendar_vs_duration_not_interchangeable() {
    // Two full calendar months can be a short duration in days for Feb–Mar;
    // with only calendar minimum, this must load; with only day minimum that
    // exceeds the actual second-span it must fail as default width.
    let calendar_ok = r#"
spec s
uses lemma units
data window: date range
  -> minimum 2 month
  -> suggest 2024-01-15...2024-03-15

rule out: window
"#;
    let mut engine = lemma_engine::Engine::new();
    document::plan_all(&mut engine, ("cal_ok.lemma", calendar_ok)).expect("plan");

    // Same endpoints: ~60 days. Require 90 day minimum → default must fail.
    let duration_fail = r#"
spec s
uses lemma units
data window: date range
  -> minimum 90 day
  -> suggest 2024-01-15...2024-03-15

rule out: window
"#;
    let err = document::load_err(duration_fail);
    assert!(
        err.to_lowercase().contains("span")
            || err.to_lowercase().contains("minimum")
            || err.to_lowercase().contains("suggest")
            || err.to_lowercase().contains("suggestion")
            || err.to_lowercase().contains("below"),
        "90 day minimum must reject ~60 day span, got: {err}"
    );
}

// ─── D. Defaults, overlays, coercion ────────────────────────────────────────

#[test]
fn number_range_bad_default_is_planning_error() {
    let code = r#"
spec s
data tier: number range
  -> lower 0
  -> upper 100
  -> minimum 10
  -> suggest 0...5

rule out: tier
"#;
    let err = document::load_err(code);
    assert!(!err.is_empty(), "bad default must be planning error");
}

#[test]
fn number_range_overlay_vetoes_not_errors() {
    let code = r#"
spec s
data tier: number range
  -> lower 0
  -> upper 100
  -> minimum 10
  -> maximum 50

rule out: tier
"#;
    let answer = document::load_ok(code)
        .evaluate(
            "s",
            "2026-03-07",
            "2026-03-07",
            lemma_engine::data! {"tier":0..5},
        )
        .expect("evaluate");
    let violations = answer["out"].violations();
    assert_eq!(violations.len(), 1);
    assert_eq!(violations[0].path, "tier");
    assert_eq!(
        violations[0].requirement,
        lemma_engine::Requirement::Minimum
    );
    assert_eq!(
        violations[0].message.as_deref(),
        Some("The span is below the minimum width")
    );
}

// ─── E. Named inheritance ───────────────────────────────────────────────────

#[test]
fn named_number_range_inherits_endpoint_bounds_not_width() {
    let code = r#"
spec s
data score: number
  -> minimum 0
  -> maximum 100

data window: score range
  -> minimum 10

rule out: window
"#;
    assert_bounds(
        code,
        "window",
        Kind::NumberRange,
        &[
            (Bound::Lower, "0"),
            (Bound::Upper, "100"),
            (Bound::Minimum, "10"),
        ],
    );
}

#[test]
fn named_money_range_inherits_endpoint_bounds_only() {
    let code = r#"
spec s
data money: measure
  -> unit eur: 1
  -> unit usd: 0.92
  -> minimum 0 eur
  -> maximum 1000000 eur

data band: money range

rule out: band
"#;
    assert_bounds(
        code,
        "band",
        Kind::MeasureRange,
        &[(Bound::Lower, "0 eur"), (Bound::Upper, "1000000 eur")],
    );
}

// ─── F. Show / detail lines ─────────────────────────────────────────────────

#[test]
fn type_detail_lines_emit_range_bounds() {
    let plan = document::load_ok(cargo_mass_shipment_ok())
        .plan("s")
        .expect("plan");
    let lines = plan
        .bounds("2026", "shipment")
        .expect("shipment bounds")
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>();
    assert_eq!(
        lines,
        [
            "lower: 100 kilogram",
            "upper: 50 tonne",
            "minimum: 500 kilogram",
            "maximum: 2 tonne"
        ]
    );
}

#[test]
fn measure_range_units_do_not_gain_lower_upper_fields() {
    use lemma_engine::parsing::{DataValue, UnitArg};
    let plan = document::load_ok(cargo_mass_shipment_ok())
        .plan("s")
        .expect("plan");
    assert_eq!(plan.primitive("2026", "shipment"), Some(Kind::MeasureRange));
    assert_eq!(
        plan.bounds("2026", "shipment")
            .expect("shipment bounds")
            .len(),
        4
    );
    assert_eq!(plan.bounds("2026", "cargo_mass"), Some([].as_slice()));
    let mass = plan
        .show("2026")
        .unwrap()
        .declaration
        .data
        .iter()
        .find(|d| d.reference.name == "cargo_mass")
        .expect("cargo_mass");
    let DataValue::Definition {
        constraints: Some(rows),
        ..
    } = &mass.value
    else {
        panic!("expected a measure declaration")
    };
    assert_eq!(rows.len(), 2);
    for (row, (name, scale)) in rows.iter().zip([("kilogram", 1), ("tonne", 1000)]) {
        assert_eq!(row.command, Bound::Unit);
        assert_eq!(
            row.args,
            [
                CommandArg::Label(name.into()),
                CommandArg::UnitExpr(UnitArg::Factor(scale.into()))
            ]
        );
    }
}

#[test]
fn date_range_temporal_width_uses_exact_rational_path() {
    // Regression: temporal width bounds must not require Decimal conversion for RuleResultValue.
    let code = r#"
spec s
uses lemma units
data window: date range
  -> minimum 7 day
  -> maximum 90 day
  -> suggest 2024-01-01...2024-01-15

rule out: window
"#;
    assert_bounds(
        code,
        "window",
        Kind::DateRange,
        &[(Bound::Minimum, "7 day"), (Bound::Maximum, "90 day")],
    );
}

#[test]
fn generic_measure_range_suggest_without_units_is_planning_error() {
    let code = r#"
spec s
data band: measure range
  -> suggest 1 kilogram...5 kilogram

rule out: band
"#;
    let err = document::load_err(code);
    assert!(
        err.contains("Unknown unit") && err.contains("kilogram"),
        "generic measure range suggest without units must planning Error, not panic or Ok: {err}"
    );
}

fn evaluate_data(code: &str, data: lemma_engine::Data) -> lemma_engine::Answer {
    document::load_ok(code)
        .evaluate("s", "2026", "2026", data)
        .expect("evaluate")
}

fn shown(answer: &lemma_engine::Answer, rule: &str) -> String {
    answer[rule]
        .format()
        .unwrap_or_else(|| panic!("rule {rule}: {:?}", answer[rule].violations()))
        .to_owned()
}

fn assert_too_wide(answer: &lemma_engine::Answer, rule: &str) {
    let causes = answer[rule].violations();
    assert_eq!(causes.len(), 1, "{causes:?}");
    assert_eq!(causes[0].requirement, lemma_engine::Requirement::Maximum);
    assert_eq!(
        causes[0].message.as_deref(),
        Some("The span is above the maximum width")
    );
}

const WAGE_BAND: &str = r#"
uses lemma units

data money: measure
  -> unit eur: 1

data rate: measure
  -> unit eur_per_hour: eur/units.hour

data wage_band: rate range
"#;

#[test]
fn type_of_a_named_range_over_a_compound_measure_evaluates() {
    let code = format!(
        "spec s\n{WAGE_BAND}\ndata band: wage_band\ndata wage: rate\nrule inside: wage in band\n"
    );
    let response = evaluate_data(
        &code,
        lemma_engine::data! {
        "band": "10 eur_per_hour".."100 eur_per_hour",
        "wage": "60 eur_per_hour"},
    );
    assert_eq!(shown(&response, "inside"), "true");
}

#[test]
fn imported_named_range_over_a_compound_measure_evaluates() {
    let code = format!(
        "spec base\n{WAGE_BAND}\n\nspec s\nuses b: base\ndata band: b.wage_band\ndata wage: b.rate\nrule inside: wage in band\n"
    );
    let response = evaluate_data(
        &code,
        lemma_engine::data! {
        "band": "10 eur_per_hour".."100 eur_per_hour",
        "wage": "60 eur_per_hour"},
    );
    assert_eq!(shown(&response, "inside"), "true");
}

#[test]
fn type_of_a_named_range_takes_its_own_value_in_a_compound_unit() {
    let code = format!(
        "spec s\n{WAGE_BAND}\ndata band: wage_band\n  -> default 10 eur_per_hour...100 eur_per_hour\ndata wage: 60 eur_per_hour\nrule inside: wage in band\n"
    );
    let response = evaluate_data(&code, lemma_engine::data! {});
    assert_eq!(shown(&response, "inside"), "true");
}

const AMOUNT_BAND: &str = r#"
uses lemma units

data money: measure
  -> unit eur: 1

data amount_band: money range
"#;

#[test]
fn type_of_a_named_range_keeps_its_width_maximum() {
    let code = format!(
        "spec s\n{AMOUNT_BAND}  -> maximum 10 eur\n\ndata narrow: amount_band\ndata band: narrow\nrule out: band\n"
    );
    let response = evaluate_data(&code, lemma_engine::data! {"band": "0 eur".."100 eur"});
    assert_too_wide(&response, "out");
}

#[test]
fn imported_type_of_a_named_range_keeps_its_width_maximum() {
    let code = format!(
        "spec base\n{AMOUNT_BAND}  -> maximum 10 eur\n\ndata band: amount_band\n\nspec s\nuses b: base\ndata band: b.band\nrule out: band\n"
    );
    let response = evaluate_data(&code, lemma_engine::data! {"band": "0 eur".."100 eur"});
    assert_too_wide(&response, "out");
}

#[test]
fn type_of_a_named_range_keeps_its_value() {
    let code = format!(
        "spec s\n{AMOUNT_BAND}  -> default 1 eur...5 eur\n\ndata band: amount_band\nrule out: band\n"
    );
    let response = evaluate_data(&code, lemma_engine::data! {});
    assert_eq!(shown(&response, "out"), "1 eur...5 eur");
}

#[test]
fn imported_named_range_keeps_its_value() {
    let code = format!(
        "spec base\n{AMOUNT_BAND}  -> default 1 eur...5 eur\n\nspec s\nuses b: base\ndata band: b.amount_band\nrule out: band\n"
    );
    let response = evaluate_data(&code, lemma_engine::data! {});
    assert_eq!(shown(&response, "out"), "1 eur...5 eur");
}

/// 24 eur per day is 1 eur per hour, also in the value a derived range declares.
#[test]
fn type_of_a_named_range_converts_its_value_from_a_compound_unit() {
    let code = r#"spec s

uses lemma units

data money: measure
  -> unit eur: 1

data rate: measure
  -> unit eur_per_hour: eur/units.hour
  -> unit eur_per_day: eur/units.day

data wage_band: rate range

data band: wage_band
  -> default 24 eur_per_day...48 eur_per_day

rule hourly: band as eur_per_hour
"#;
    let response = evaluate_data(code, lemma_engine::data! {});
    assert_eq!(shown(&response, "hourly"), "1 eur_per_hour");
}
