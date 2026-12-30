#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;
const CHOOSER_LEMMA: &str = r#"
spec chooser

data mode: text -> options "simple", "complex"
data simple_input: number
data complex_input_a: number
data complex_input_b: number

rule result: veto "pick mode"
  unless mode is "simple" then simple_input
  unless mode is "complex" then complex_input_a + complex_input_b
"#;
#[test]
fn evaluate_omits_with_bound_rule_references_for_total_price() {
    let a = document::load_ok(
        r#"
spec bag
uses lemma units

data weight: measure
  -> unit kg: 1

data money: measure
  -> unit eur: 1

data price_per_weight: measure
  -> unit eur_per_kg: eur/kg

data item_cost: price_per_weight
data finish_a: price_per_weight
data finish_b: price_per_weight

rule total_price: weight * (item_cost + finish_a + finish_b)

spec calc
uses bag
  -> with item_cost: item_cost
  -> with finish_a: finish_a

data kind: text -> options "red", "blue"

rule price_red: 1.5 eur_per_kg
rule price_red_finish_a: 0.45 eur_per_kg

rule price_blue: 2.0 eur_per_kg
rule price_blue_finish_a: 0.55 eur_per_kg

rule item_cost: veto "No item cost"
  unless kind is "red" then price_red
  unless kind is "blue" then price_blue

rule finish_a: veto "No finish_a"
  unless kind is "red" then price_red_finish_a
  unless kind is "blue" then price_blue_finish_a

rule total_price: bag.total_price
"#,
    )
    .evaluate("calc", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    assert_eq!(
        document::present_paths(&a, "total_price"),
        ["bag.weight", "kind", "bag.finish_b"]
    );
}

#[test]
fn show_omits_sealed_literal_uses_binding() {
    let plan = document::load_ok(
        r#"
spec inner
data v: number

spec outer
uses i: inner
  -> with v: 42
rule r: i.v
"#,
    )
    .plan("outer")
    .unwrap();
    assert_eq!(plan.needed_by("2026", "i.v"), None);
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(a["r"], 42);
}

#[test]
fn evaluate_omits_with_bound_data_reference_for_rule_r() {
    let plan = document::load_ok(
        r#"
spec inner
data a: number -> suggest 1
data b: number

spec outer
uses i: inner
  -> with a: i.b
data input: number
rule r: i.a + input
"#,
    )
    .plan("outer")
    .unwrap();
    assert_eq!(plan.needed_by("2026", "i.a"), None);
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(plan.needed_by("2026", "i.b"), Some(vec!["r"]));
    assert_eq!(document::present_paths(&a, "r"), ["i.b", "input"]);
}

#[test]
fn evaluate_still_resolves_with_bound_fields_without_show_inputs() {
    let plan = document::load_ok(
        r#"
spec inner
data v: number

spec outer
uses i: inner
  -> with v: 10
rule r: i.v
"#,
    )
    .plan("outer")
    .unwrap();
    assert_eq!(plan.needed_by("2026", "i.v"), None);
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(a["r"], 10);
}

#[test]
fn evaluate_returns_all_data_on_fresh_plan() {
    let a = document::load_ok(CHOOSER_LEMMA)
        .evaluate("chooser", "2026", "2026", lemma_engine::data! {})
        .unwrap();
    assert_eq!(document::present_paths(&a, "result"), ["mode"]);
    for key in ["mode", "complex_input_a", "complex_input_b", "simple_input"] {
        assert!(a["result"].open().contains(key), "{key}");
    }
}

#[test]
fn evaluate_prunes_simple_branch_when_mode_is_complex() {
    let a = document::load_ok(CHOOSER_LEMMA)
        .evaluate(
            "chooser",
            "2026",
            "2026",
            lemma_engine::data! {"mode":"complex"},
        )
        .unwrap();
    assert_eq!(
        document::present_paths(&a, "result"),
        ["complex_input_a", "complex_input_b"]
    );
}

#[test]
fn evaluate_prunes_inactive_kind_branches_when_kind_supplied() {
    let a = document::load_ok(
        r#"
spec bag
uses lemma units

data weight: measure
  -> unit kg: 1

data money: measure
  -> unit eur: 1

data price_per_weight: measure
  -> unit eur_per_kg: eur/kg

data item_cost: price_per_weight
data finish_a: price_per_weight
data finish_b: price_per_weight

rule total_price: weight * (item_cost + finish_a + finish_b)

spec calc
uses bag
  -> with item_cost: item_cost
  -> with finish_a: finish_a

data kind: text -> options "red", "blue"

rule price_red: 1.5 eur_per_kg
rule price_red_finish_a: 0.45 eur_per_kg

rule price_blue: 2.0 eur_per_kg
rule price_blue_finish_a: 0.55 eur_per_kg

rule item_cost: veto "No item cost"
  unless kind is "red" then price_red
  unless kind is "blue" then price_blue

rule finish_a: veto "No finish_a"
  unless kind is "red" then price_red_finish_a
  unless kind is "blue" then price_blue_finish_a

rule total_price: bag.total_price
"#,
    )
    .evaluate("calc", "2026", "2026", lemma_engine::data! {"kind":"red"})
    .unwrap();
    assert_eq!(
        document::present_paths(&a, "total_price"),
        ["bag.weight", "bag.finish_b"]
    );
}
