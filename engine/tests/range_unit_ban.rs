#![cfg(feature = "compiler")]

//! Unit rows are not allowed on `measure range` or `ratio range`. Units belong to the
//! element type (`measure` or `ratio`); a range over it is written `<type> range`.

#[path = "support/document.rs"]
pub mod document;

#[test]
fn measure_range_simple_unit_row_is_rejected() {
    let code = r#"
spec s
data band: measure range
  -> unit eur: 1
"#;
    document::expect_plan_error(code, "measure range");
}

#[test]
fn measure_range_compound_unit_row_is_rejected() {
    let code = r#"
spec s

uses lemma units

data money: measure
  -> unit eur: 1.00

data band: measure range
  -> unit eur_per_hour: eur/hour
"#;
    document::expect_plan_error(code, "measure range");
}

#[test]
fn ratio_range_unit_row_is_rejected() {
    let code = r#"
spec s
data band: ratio range
  -> unit basis_points: 10000
"#;
    document::expect_plan_error(code, "ratio range");
}

#[test]
fn measure_range_over_compound_measure_plans_and_evaluates() {
    let code = r#"
spec s

uses lemma units

data money: measure
  -> unit eur: 1.00

data rate: measure
  -> unit eur_per_hour: eur/hour

data wage_band: rate range
  -> default 10 eur_per_hour...100 eur_per_hour

data wage: 60 eur_per_hour

rule wage_in_band: wage in wage_band
"#;
    assert!(document::eval_bool(code, "s", "wage_in_band"));
}

#[test]
fn ratio_range_over_custom_ratio_plans() {
    let code = r#"
spec s
data bps: ratio
  -> unit basis_points: 10000

data band: bps range
  -> suggest 200 basis_points...3500 basis_points

rule band_suggest_ok: true
"#;
    document::plan_file(code, "range_unit_ban.lemma", "custom ratio range must plan");
}
