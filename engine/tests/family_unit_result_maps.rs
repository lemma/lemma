#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn rule_result_measure_map_includes_child_unit() {
    let a = document::load_ok(
        r#"
spec family_units_eval
data money: measure
 -> unit eur: 1.00
 -> unit usd: 0.91
data price: money
 -> unit gbp: 1.17

rule total: 5 eur
"#,
    )
    .evaluate("family_units_eval", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    for (unit, n, d) in [("eur", 5, 1), ("usd", 500, 91), ("gbp", 500, 117)] {
        let value = a["total"].amount_in(unit).unwrap();
        assert!(!value.is_negative());
        assert_eq!(value.numerator().limbs, [n]);
        assert_eq!(value.denominator().limbs, [d]);
    }
}

#[test]
fn show_rule_schema_includes_child_unit() {
    let plan = document::load_ok(
        r#"
spec family_units
data money: measure
 -> unit eur: 1.00
 -> unit usd: 0.91
data amount: money
 -> suggest 0 eur

data price: money
 -> unit gbp: 1.17

rule total: amount
"#,
    )
    .plan("family_units")
    .unwrap();
    assert_eq!(plan.units("2026", "total").unwrap(), ["eur", "usd", "gbp"]);
}

#[test]
fn show_data_stays_declared_only() {
    let plan = document::load_ok(
        r#"
spec family_units
data money: measure
 -> unit eur: 1.00
 -> unit usd: 0.91
data amount: money
 -> suggest 0 eur

data price: money
 -> unit gbp: 1.17

rule total: amount
"#,
    )
    .plan("family_units")
    .unwrap();
    assert_eq!(plan.units("2026", "amount").unwrap(), ["eur", "usd"]);
}

#[test]
fn dual_import_alias_consumer_loads_and_rule_result_includes_percent() {
    let a = document::load_ok(
        r#"
book dual_alias

spec margin_spec
data margin: ratio
 -> suggest 10%

spec consumer
uses a: margin_spec
uses b: margin_spec
data rate_slot: ratio
 -> suggest 50%
rule rate_out: rate_slot
"#,
    )
    .evaluate(
        ("dual_alias", "consumer"),
        "2026",
        "2026",
        lemma_engine::data! {"rate_slot":"50%"},
    )
    .unwrap();
    for (unit, n) in [("percent", 50), ("permille", 500)] {
        let value = a["rate_out"].ratio_in(unit).unwrap();
        assert!(!value.is_negative());
        assert_eq!(value.numerator().limbs, [n]);
        assert_eq!(value.denominator().limbs, [1]);
    }
}

#[test]
fn ratio_family_rule_and_show_include_child_custom_unit() {
    let plan = document::load_ok(
        r#"
spec ratio_family
data base_rate: ratio
 -> suggest 10%

data fee_rate: base_rate
 -> unit basis_points: 10000

rule out: 10 basis_points
rule need_parent: base_rate
"#,
    )
    .plan("ratio_family")
    .unwrap();
    assert_eq!(
        plan.units("2026", "out").unwrap(),
        ["percent", "permille", "basis_points"]
    );
    assert_eq!(
        plan.units("2026", "base_rate").unwrap(),
        ["percent", "permille"]
    );
    let a = plan
        .evaluate("2026", "2026", lemma_engine::data! {})
        .unwrap();
    for (unit, n, d) in [("percent", 1, 10), ("basis_points", 10, 1)] {
        let value = a["out"].ratio_in(unit).unwrap();
        assert!(!value.is_negative());
        assert_eq!(value.numerator().limbs, [n]);
        assert_eq!(value.denominator().limbs, [d]);
    }
}

#[test]
fn measure_range_rule_result_expands_family_units() {
    let a = document::load_ok(
        r#"
spec money_range
data money: measure
 -> unit eur: 1.00
 -> unit usd: 0.91

data price: money
 -> unit gbp: 1.17

rule band: (1 eur...10 eur)
"#,
    )
    .evaluate("money_range", "2026", "2026", lemma_engine::data! {})
    .unwrap();
    for (unit, n, d) in [("eur", 1, 1), ("usd", 100, 91), ("gbp", 100, 117)] {
        let (lo, hi) = a["band"].amount_range_in(unit).unwrap();
        assert!(!lo.is_negative());
        assert!(!hi.is_negative());
        assert_eq!(lo.numerator().limbs, [n]);
        assert_eq!(lo.denominator().limbs, [d]);
        assert_eq!(hi.numerator().limbs, [10 * n]);
        assert_eq!(hi.denominator().limbs, [d]);
    }
}

#[test]
fn show_rule_units_follow_extension_depth_not_name_only() {
    let plan = document::load_ok(
        r#"
spec grandchild_units
data money: measure
 -> unit eur: 1.00
 -> unit usd: 0.91

data price: money
 -> unit gbp: 1.17

data wholesale: price
 -> unit chf: 1.05

rule total: 0 eur
"#,
    )
    .plan("grandchild_units")
    .unwrap();
    assert_eq!(
        plan.units("2026", "total").unwrap(),
        ["eur", "usd", "gbp", "chf"]
    );
}
