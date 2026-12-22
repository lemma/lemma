#![cfg(feature = "compiler")]

#[path = "support/document.rs"]
pub mod document;

#[test]
fn test_money_minus_percentage_rejected() {
    let code = r#"
spec test_money_minus_percentage

data base_price: 200
data discount_rate: 25%

rule price_after_discount: base_price - discount_rate
"#;
    assert_eq!(document::load_err(code), "source-1.lemma:108..134: Cannot apply '-' to number and ratio. To apply a ratio, scale explicitly with multiplication.");
}

#[test]
fn test_money_plus_percentage_rejected() {
    let code = r#"
spec test_money_plus_percentage

data base: 100
data markup: 10%

rule price_with_markup: base + markup
"#;
    assert_eq!(document::load_err(code), "source-1.lemma:91..104: Cannot apply '+' to number and ratio. To apply a ratio, scale explicitly with multiplication.");
}

#[test]
fn test_number_times_percentage() {
    let a = document::load_ok(
        r#"
spec test_number_times_percentage

data amount: 1000
data rate: 15%

rule result: amount * rate
rule expected: 150

rule test_passes: result is expected
"#,
    )
    .evaluate(
        "test_number_times_percentage",
        "2026",
        "2026",
        lemma_engine::data! {},
    )
    .unwrap();
    assert_eq!(a["result"].format(), Some("150"));
    assert_eq!(a["test_passes"].format(), Some("true"));
}

#[test]
fn test_money_minus_percentage_with_rule_reference() {
    let a = document::load_ok(
        r#"
spec test_with_rule_reference

data base_price: 200
data discount_rate: 25%

rule discount_amount: base_price * discount_rate
rule final_price: base_price - discount_amount
rule expected: 150

rule test_passes: final_price is expected
"#,
    )
    .evaluate(
        "test_with_rule_reference",
        "2026",
        "2026",
        lemma_engine::data! {},
    )
    .unwrap();
    assert_eq!(a["discount_amount"].format(), Some("50"));
    assert_eq!(a["final_price"].format(), Some("150"));
}

#[test]
fn test_chained_percentage_operations_rejected() {
    let code = r#"
spec test_chained_percentages

data original_price: 100
data first_discount: 20%

rule after_first: original_price - first_discount
"#;
    assert_eq!(document::load_err(code), "source-1.lemma:101..132: Cannot apply '-' to number and ratio. To apply a ratio, scale explicitly with multiplication.");
}

#[test]
fn distinct_measure_families_cannot_compare() {
    assert_eq!(
        document::load_err(
            r#"
spec mix
data money: measure
  -> unit eur: 1
data mass: measure
  -> unit kg: 1
data a: 10 eur
data b: 5 kg
rule heavier: a > b
"#
        ),
        "source-1.lemma:124..129: Cannot compare unrelated measure types a and b."
    );
}

#[test]
fn measure_siblings_add_generalizes_to_family_root() {
    let plan = document::load_ok(
        r#"
spec cash
data money: measure
  -> unit eur: 1
data deposit: money -> maximum 1000 eur
data fee: money -> minimum 1 eur
data d: deposit
data f: fee
rule total: d + f
"#,
    )
    .plan("cash")
    .unwrap();
    assert_eq!(plan.measure_name("2026", "total"), Some("money"));
    let a=plan.evaluate("2026", "2026", lemma_engine::data!{"d":lemma_engine::InputValue::Amount(100.into(),"eur".into()),"f":lemma_engine::InputValue::Amount(5.into(),"eur".into())}).unwrap();
    document::assert_amount(&a["total"], "eur", 105, 1);
}
