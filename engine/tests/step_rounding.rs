#![cfg(feature = "compiler")]

//! Postfix rounding: `x -> round`, `x -> floor <step>`, `x -> ceil <step>`.

#[path = "support/document.rs"]
pub mod document;

const RECIPE: &str = r#"spec recipe
uses lemma units
data money: measure -> unit eur: 1
data weight_price: measure -> unit eur_per_kg: eur/kilogram
data material_cost: 10 eur
data process_cost: 2.5 eur
data mix_cost: 0.3 eur
data desired_out_weight: 3 kilogram
rule price_per_kg:
  (material_cost + process_cost + mix_cost) / desired_out_weight -> round 0.001 eur_per_kg
rule price_per_kg_number:
  ((material_cost + process_cost + mix_cost) / desired_out_weight -> round 0.001 eur_per_kg) as number
rule price_per_kg_down:
  (material_cost + process_cost + mix_cost) / desired_out_weight -> floor 0.01 eur_per_kg
"#;
#[test]
fn round_a_quotient_to_a_step_in_the_step_unit() {
    assert_eq!(
        document::formatted(RECIPE, "recipe", "price_per_kg"),
        "4.267 eur_per_kg"
    );
}

#[test]
fn floor_a_quotient_to_a_step_in_the_step_unit() {
    assert_eq!(
        document::formatted(RECIPE, "recipe", "price_per_kg_down"),
        "4.26 eur_per_kg"
    );
}

#[test]
fn rounded_result_is_bound_to_the_step_unit() {
    assert!(
        document::evaluate(RECIPE, "recipe")["price_per_kg_number"]
            .value()
            .unwrap()
            == rust_decimal::Decimal::from_str_exact("4.267").unwrap()
    );
}

#[test]
fn round_a_sum_of_measures_to_a_cash_step() {
    let code = r#"spec kassa
data money: measure -> unit eur: 1
data netto: 10.02 eur
data btw: 2.1042 eur
rule totaal: netto + btw -> round(0.05 eur) is 12.10 eur
rule omhoog: netto + btw -> ceil(0.05 eur) is 12.15 eur
"#;
    assert!(document::eval_bool(code, "kassa", "totaal"));
    assert!(document::eval_bool(code, "kassa", "omhoog"));
}

#[test]
fn ceil_a_duration_to_quarter_hours() {
    let code = r#"spec uren
uses lemma units
data gewerkt: 52 minute
rule gefactureerd: gewerkt -> ceil(15 minute) is 1 hour
"#;
    assert!(document::eval_bool(code, "uren", "gefactureerd"));
}

#[test]
fn step_rounding_on_numbers() {
    let code = r#"spec getallen
data x: 2.345
data half: 2.5
data min_half: -2.5
rule omlaag: x -> floor 0.01
rule omhoog: x -> ceil 0.01
rule afgerond: x -> round 0.01
rule half_weg: half -> round 1
rule min_half_weg: min_half -> round 1
rule vijftallen: 17 -> round 5
"#;
    let answer = document::evaluate(code, "getallen");
    assert!(
        answer["omlaag"].value().unwrap() == rust_decimal::Decimal::from_str_exact("2.34").unwrap()
    );
    assert!(
        answer["omhoog"].value().unwrap() == rust_decimal::Decimal::from_str_exact("2.35").unwrap()
    );
    assert!(
        answer["afgerond"].value().unwrap()
            == rust_decimal::Decimal::from_str_exact("2.35").unwrap()
    );
    assert_eq!(answer["half_weg"], 3);
    assert_eq!(answer["min_half_weg"], -3);
    assert_eq!(answer["vijftallen"], 15);
}

#[test]
fn integer_rounding_without_a_step() {
    let code = r#"spec getallen
data half: 2.5
data min_half: -2.5
data x: 2.345
rule afgerond: half -> round
rule min_afgerond: min_half -> round
rule omlaag: x -> floor
rule omhoog: x -> ceil
rule groter: half / 1 -> round > 2
"#;
    let answer = document::evaluate(code, "getallen");
    assert_eq!(answer["afgerond"], 3);
    assert_eq!(answer["min_afgerond"], -3);
    assert_eq!(answer["omlaag"], 2);
    assert_eq!(answer["omhoog"], 3);
    assert!(document::eval_bool(code, "getallen", "groter"));
}

#[test]
fn step_rounding_on_ratios() {
    let code = r#"spec tarief
data r: 12.55 percent
rule hele_procenten: r -> round(1 percent) is 13 percent
rule tienden: r -> round(0.1%) is 12.6 percent
rule promille: r -> floor(1 permille) is 125 permille
"#;
    assert!(document::eval_bool(code, "tarief", "hele_procenten"));
    assert!(document::eval_bool(code, "tarief", "tienden"));
    assert!(document::eval_bool(code, "tarief", "promille"));
}

#[test]
fn step_rounding_on_supplied_data_rounds_in_the_step_unit() {
    let code = r#"spec gewicht
uses lemma units
data weight: units.mass
rule in_kilogram: weight -> round 1 kilogram
rule in_gram: weight -> round 1 gram
"#;
    let engine = document::load_ok(code);
    let response = engine
        .evaluate(
            "gewicht",
            "2026",
            "2026",
            lemma_engine::data! {"weight":"2600.4 gram"},
        )
        .unwrap();
    assert_eq!(response["in_kilogram"].format(), Some("3 kilogram"));
    assert_eq!(response["in_gram"].format(), Some("2600 gram"));
    document::assert_amount(&response["in_kilogram"], "kilogram", 3, 1);
    document::assert_amount(&response["in_gram"], "gram", 2600, 1);
}

#[test]
fn step_of_another_measure_family_is_a_planning_error() {
    let error = document::load_err(
        r#"spec s
uses lemma units
data money: measure -> unit eur: 1
data weight: 2 kilogram
rule r: weight -> round 0.01 eur"#,
    );
    assert_eq!(error,"source-1.lemma:91..115: Cannot round weight to a step of measure of a different dimension.");
}

#[test]
fn number_step_on_a_measure_is_a_planning_error() {
    let error = document::load_err(
        r#"spec s
uses lemma units
data weight: 2 kilogram
rule r: weight -> round 0.01"#,
    );
    assert_eq!(
        error,
        "source-1.lemma:56..76: Cannot round weight to a step of number."
    );
}

#[test]
fn measure_step_on_a_number_is_a_planning_error() {
    let error = document::load_err(
        r#"spec s
uses lemma units
data x: 2.5
rule r: x -> round 1 kilogram"#,
    );
    assert_eq!(
        error,
        "source-1.lemma:44..65: Cannot round number to a step of measure."
    );
}

#[test]
fn step_on_text_is_a_planning_error() {
    let error = document::load_err(
        r#"spec s
data name: "ada"
rule r: name -> round 1"#,
    );
    assert_eq!(
        error,
        "source-1.lemma:32..47: Cannot round text to a step of number."
    );
}

#[test]
fn measure_without_a_step_needs_a_unit() {
    let error = document::load_err(
        r#"spec s
data money: measure -> unit eur: 1
data price: 2.6 eur
rule r: price -> round"#,
    );
    assert_eq!(error,"source-1.lemma:70..84: Cannot use 'round' on measure 'price'. Round to a step instead, for example 'price -> round 1 eur'.");
}

#[test]
fn ratio_without_a_step_needs_a_unit() {
    let error = document::load_err(
        r#"spec s
data rate: 12.5 percent
rule r: rate -> floor"#,
    );
    assert_eq!(error,"source-1.lemma:39..52: Cannot use 'floor' on ratio 'rate'. Round to a step instead, for example 'rate -> floor 1 percent'.");
}

#[test]
fn zero_step_is_a_planning_error() {
    let error = document::load_err(
        r#"spec s
data money: measure -> unit eur: 1
data price: 2.5 eur
rule r: price -> round 0 eur"#,
    );
    assert_eq!(
        error,
        "source-1.lemma:85..90: the rounding step must be greater than zero"
    );
}

#[test]
fn negative_step_is_a_planning_error() {
    let error = document::load_err(
        r#"spec s
data money: measure -> unit eur: 1
data price: 2.5 eur
rule r: price -> round(-0.05 eur)"#,
    );
    assert_eq!(
        error,
        "source-1.lemma:85..94: the rounding step must be greater than zero"
    );
}

#[test]
fn step_from_data_is_a_planning_error() {
    let error = document::load_err(
        r#"spec s
data money: measure -> unit eur: 1
data price: 2.5 eur
data step: 0.05 eur
rule r: price -> round step"#,
    );
    assert_eq!(
        error,
        "source-1.lemma:105..109: the rounding step must be a literal"
    );
}

#[test]
fn prefix_round_is_a_parse_error() {
    let error = document::load_err(
        r#"spec s
data x: 2.6
rule r: round(x)"#,
    );
    assert_eq!(
        error,
        "source-1.lemma:3:9: `round` is written after `->`; write `x -> round`"
    );
}

#[test]
fn prefix_floor_is_a_parse_error() {
    let error = document::load_err(
        r#"spec s
data x: 2.6
rule r: floor x"#,
    );
    assert_eq!(
        error,
        "source-1.lemma:3:9: `floor` is written after `->`; write `x -> floor`"
    );
}

#[test]
fn abs_on_a_measure_still_works() {
    let code = r#"spec s
uses lemma units
data weight: 2.6 kilogram
rule r: abs(weight - 3 kilogram)"#;
    assert_eq!(document::formatted(code, "s", "r"), "0.4 kilogram");
}

#[test]
fn rounded_number_uses_step_unit_not_increment() {
    let code = r#"spec mass
uses lemma units
data weight: 2600.4 gram
rule via_grams: (weight -> round 50 gram) as number
rule via_kilos: (weight -> round 0.1 kilogram) as number"#;
    let answer = document::evaluate(code, "mass");
    assert_eq!(answer["via_grams"], 2600);
    assert!(answer["via_kilos"].value().unwrap() == rust_decimal::Decimal::new(26, 1));
}
