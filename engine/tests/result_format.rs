#![cfg(feature = "compiler")]

use lemma_engine::{data, Engine, Error, InputValue, Value};

#[test]
fn presentation_preserves_exact_values() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        r#"spec report
data missing: number
rule fraction: 2 / 3
rule tiny: 1 / (10 ^ 32)
rule large: 10 ^ 38
rule negative: -1 / (3 * (10 ^ 30))
rule carry: 1 - 1 / (3 * (10 ^ 30))
rule rate: 12.5%
rule per_thousand: 2.5%%
rule band: 10%...20%
rule valid: true
rule label: "amount due"
"#,
    )?;
    let a = engine.evaluate("report", "2026", "2026", data! {})?;
    let fraction = &a["fraction"];
    let display = fraction.format().unwrap();
    assert_eq!(display, "0.6666666666666666666666666667");
    assert!(std::ptr::eq(display, fraction.format().unwrap()));
    let Some(Value::Number(exact)) = fraction.value() else {
        panic!("expected a number")
    };
    assert_eq!(exact.numerator().limbs, [2]);
    assert_eq!(exact.denominator().limbs, [3]);
    assert_eq!(
        a["tiny"].format(),
        Some("0.00000000000000000000000000000001")
    );
    assert_eq!(
        a["large"].format(),
        Some("100000000000000000000000000000000000000")
    );
    assert_eq!(a["negative"].format(), Some("0"));
    assert_eq!(a["carry"].format(), Some("1"));
    assert_eq!(a["rate"].format(), Some("12.5%"));
    assert_eq!(a["per_thousand"].format(), Some("2.5%%"));
    assert_eq!(a["band"].format(), Some("10%...20%"));
    assert_eq!(a["valid"].format(), Some("true"));
    assert_eq!(a["label"].format(), Some("amount due"));
    assert_eq!(a["missing"].format(), None);
    assert!(a["missing"].needed().contains("missing"));
    Ok(())
}

#[test]
fn result_units_are_per_occurrence() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec freight
uses lemma std
data load: 1250 gram
rule weight: load as kilogram
rule grams: load as gram
rule total: weight * 3
rule elapsed: 2 hour
rule start: 2026-03-01T00:15:00+02:00
rule duration: 2 year",
    )?;
    let a = engine.evaluate("freight", "2026", "2026", data! {})?;
    assert!(a["start"].amount().is_none());
    for (name, expected) in [
        ("weight", "1.25 kilogram"),
        ("grams", "1250 gram"),
        ("total", "3.75 kilogram"),
        ("elapsed", "2 hour"),
        ("duration", "2 year"),
        ("start", "2026-03-01T00:15:00+02:00"),
    ] {
        assert_eq!(a[name].format(), Some(expected), "{name}");
    }
    Ok(())
}

#[test]
fn display_uses_the_selected_instances_rate() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec exchange
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data fee: money
rule pounds: fee as gbp
spec order
uses first_bank: exchange
uses second_bank: exchange
rule first_fee: first_bank.pounds",
    )?;
    let plan = engine.plan("order")?;
    let a = plan.evaluate(
        "2026",
        "2026",
        data! {
        "first_bank.rate":2,"second_bank.rate":3,
        "first_bank.fee":InputValue::Amount(6.into(),"eur".into()),
        "second_bank.fee":InputValue::Amount(6.into(),"eur".into())
        },
    )?;
    assert_eq!(a.get("first_bank.pounds").unwrap().format(), Some("3 gbp"));
    assert_eq!(a.get("second_bank.pounds").unwrap().format(), Some("2 gbp"));
    for (path, expected) in [
        ("first_bank.pounds", 3),
        ("second_bank.pounds", 2),
        ("first_fee", 3),
    ] {
        let outcome = a.get(path).expect("known result");
        let (unit, magnitude) = outcome.amount().expect("pound amount");
        assert_eq!(unit, "gbp");
        assert_eq!(magnitude.numerator().limbs, [expected]);
        assert_eq!(magnitude.denominator().limbs, [1]);
    }
    assert_eq!(a["first_fee"].format(), Some("3 gbp"));
    assert!(a["first_fee"].needed().is_empty());
    let b = plan.evaluate(
        "2026",
        "2026",
        data! {"first_bank.fee":InputValue::Amount(6.into(),"eur".into())},
    )?;
    assert!(b["first_fee"].amount().is_none());
    assert_eq!(b["first_fee"].format(), None);
    assert!(b["first_fee"].value().is_some());
    assert!(b["first_fee"].needed().is_empty());
    Ok(())
}

#[test]
fn display_uses_the_effective_unit_table() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec pricing 2023
data money: measure
  -> unit eur: 1
  -> unit gbp: 2
data billed: money -> with 12 eur
spec pricing 2025
data rate: number -> with 3
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data billed: money -> with 12 eur
spec invoice
data filed: date
uses shop: pricing -> effective filed
rule price: shop.billed as gbp",
    )?;
    let plan = engine.plan("invoice")?;
    for (date, expected) in [("2024", "6 gbp"), ("2026", "4 gbp")] {
        let a = plan.evaluate(
            "2026",
            "2026",
            data! {"filed":InputValue::Date(date.into())},
        )?;
        assert_eq!(a["price"].format(), Some(expected));
    }
    Ok(())
}
