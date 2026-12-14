use lemma_engine::{data, Engine, Error};

#[test]
fn explicit_units_preserve_the_selected_alias() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec exchange
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data fee: money -> with 12 eur
spec order
uses bank: exchange -> with rate: 2
uses broker: exchange -> with rate: 3
rule first_fee: 12 bank.money.eur
rule second_fee: 12 broker.eur
rule first_price: broker.fee as bank.gbp
rule second_price: broker.fee as gbp",
    )?;
    let answer = engine.evaluate("order", "2026", data! {})?;
    for (rule, expected) in [
        ("first_fee", "12 bank.money.eur"),
        ("second_fee", "12 broker.money.eur"),
        ("first_price", "6 bank.money.gbp"),
        ("second_price", "4 broker.money.gbp"),
    ] {
        assert_eq!(answer[rule].format(), Some(expected), "{rule}");
    }
    for (rule, expected) in [("first_fee", 6), ("second_fee", 4)] {
        let pounds = answer[rule].amount_in("gbp").expect("own rate");
        assert_eq!(pounds.numerator().limbs, [expected]);
        assert_eq!(pounds.denominator().limbs, [1]);
        assert!(!pounds.is_negative());
        assert!(answer[rule].amount_in("meter").is_none());
    }
    Ok(())
}

#[test]
fn nested_aliases_are_qualified_from_the_callers_scope() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec exchange
data money: measure -> unit eur: 1
spec account
uses bank: exchange
spec payments
uses domestic: account
uses foreign: account
rule fee: 5 foreign.bank.eur",
    )?;
    let answer = engine.evaluate("payments", "2026", data! {})?;
    let (unit, magnitude) = answer["fee"].amount().expect("displayed fee");
    assert_eq!(unit, "foreign.bank.money.eur");
    assert_eq!(magnitude.numerator().limbs, [5]);
    assert_eq!(magnitude.denominator().limbs, [1]);
    Ok(())
}

#[test]
fn rounding_suggests_the_full_unit_once() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec exchange
data money: measure -> unit eur: 1
spec order
uses bank: exchange
uses broker: exchange
rule fee: 2.5 broker.eur
rule total: fee -> round",
    )?;
    let Err(Error::Source { message, .. }) = engine.plan("order", "2026") else {
        panic!("an amount requires a rounding step");
    };
    assert_eq!(message, "Cannot use 'round' on measure 'fee'. Round to a step instead, for example 'fee -> round 1 broker.money.eur'.");
    Ok(())
}

#[test]
fn implicit_calendar_units_keep_the_written_period() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec subscription
rule trial: 1 month
rule renewal: 2 year
rule notice: 3 week",
    )?;
    let answer = engine.evaluate("subscription", "2026", data! {})?;
    assert_eq!(answer["trial"].format(), Some("1 month"));
    assert_eq!(answer["renewal"].format(), Some("2 year"));
    assert_eq!(answer["notice"].format(), Some("3 week"));
    for (name, unit, expected) in [
        ("renewal", "year", 2),
        ("renewal", "month", 24),
        ("notice", "week", 3),
        ("notice", "day", 21),
    ] {
        let amount = answer[name].amount_in(unit).expect("period");
        assert_eq!(amount.numerator().limbs, [expected]);
        assert_eq!(amount.denominator().limbs, [1]);
    }
    assert!(answer["notice"].amount_in("month").is_none());
    assert!(answer["renewal"].amount_in("day").is_none());
    Ok(())
}

#[test]
fn alternate_units_follow_the_selected_version_and_preserve_missing_rates() -> Result<(), Error> {
    use lemma_engine::InputValue;
    let mut engine = Engine::new();
    engine.load(
        "spec pricing 2023
data money: measure
  -> unit eur: 1
  -> unit gbp: 2
data billed: money -> with 11 eur
spec pricing 2025
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data billed: money -> with 11 eur
spec invoice
data filed: date
uses shop: pricing -> effective filed
rule price: shop.billed as eur",
    )?;
    let plan = engine.plan("invoice", "2026")?;
    for (date, divisor) in [("2024", 2), ("2026", 3)] {
        let mut inputs = data! {"filed":InputValue::Date(date.into())};
        if date == "2026" {
            inputs = data! {"filed":InputValue::Date(date.into()), "shop.rate":3};
        }
        let answer = plan.evaluate(inputs)?;
        let price = &answer["price"];
        let pounds = price.amount_in("gbp").expect("selected price");
        assert_eq!(pounds.numerator().limbs, [11]);
        assert_eq!(pounds.denominator().limbs, [divisor]);
        assert_eq!(price.format(), Some("11 eur"));
    }
    let missing = plan.evaluate(data! {"filed":InputValue::Date("2026".into())})?;
    assert!(missing["price"].amount_in("gbp").is_none());
    assert_eq!(missing["price"].format(), Some("11 eur"));
    assert!(missing["price"].needed().is_empty());
    Ok(())
}
