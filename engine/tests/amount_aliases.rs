#![cfg(feature = "compiler")]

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
data fee: money -> default 12 eur
spec order
uses bank: exchange -> with rate: 2
uses broker: exchange -> with rate: 3
rule first_fee: 12 bank.money.eur
rule second_fee: 12 broker.eur
rule first_price: broker.fee as bank.gbp
rule second_price: broker.fee as gbp",
    )?;
    let answer = engine.evaluate("order", "2026", "2026", data! {})?;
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
    let answer = engine.evaluate("payments", "2026", "2026", data! {})?;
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
    let Err(Error::Source(issue)) = engine.plan("order") else {
        panic!("an amount requires a rounding step");
    };
    let message = issue.message;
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
    let answer = engine.evaluate("subscription", "2026", "2026", data! {})?;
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
data billed: money -> default 11 eur
spec pricing 2025
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data billed: money -> default 11 eur
spec invoice
data filed: date
uses shop: pricing -> effective filed
rule price: shop.billed as eur",
    )?;
    let plan = engine.plan("invoice")?;
    for (date, divisor) in [("2024", 2), ("2026", 3)] {
        let mut inputs = data! {"filed":InputValue::Date(date.into())};
        if date == "2026" {
            inputs = data! {"filed":InputValue::Date(date.into()), "shop.rate":3};
        }
        let answer = plan.evaluate("2026", "2026", inputs)?;
        let price = &answer["price"];
        let pounds = price.amount_in("gbp").expect("selected price");
        assert_eq!(pounds.numerator().limbs, [11]);
        assert_eq!(pounds.denominator().limbs, [divisor]);
        assert_eq!(price.format(), Some("11 eur"));
    }
    let missing = plan.evaluate(
        "2026",
        "2026",
        data! {"filed":InputValue::Date("2026".into())},
    )?;
    assert!(missing["price"].amount_in("gbp").is_none());
    assert_eq!(missing["price"].format(), Some("11 eur"));
    assert!(missing["price"].open().is_empty());
    Ok(())
}

#[test]
fn unused_rates_are_local_to_each_import_and_stay_out_of_the_trace() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec exchange
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
spec order
uses bank: exchange -> with rate: 2
uses broker: exchange -> with rate: 3
uses closed: exchange -> with rate: 0
rule bank_fee: 12 bank.money.eur
rule broker_fee: 12 broker.money.eur
rule closed_fee: 12 closed.money.eur",
    )?;
    let answer = engine.evaluate("order", "2026", "2026", data! {})?;
    for (name, expected) in [("bank_fee", 6), ("broker_fee", 4)] {
        let fee = &answer[name];
        let pounds = fee.amount_in("gbp").expect("settled rate");
        assert_eq!(pounds.numerator().limbs, [expected]);
        assert_eq!(pounds.denominator().limbs, [1]);
        assert!(fee
            .explain()
            .iter()
            .all(|step| step.member.as_deref() != Some("rate")));
    }
    assert!(answer["closed_fee"].amount_in("gbp").is_none());
    assert!(answer["closed_fee"].violations().is_empty());
    Ok(())
}

#[test]
fn written_amounts_follow_their_row_and_not_the_replacement() -> Result<(), Error> {
    use lemma_engine::InputValue::{Amount, Rows};
    let mut engine = Engine::new();
    engine.load(
        "spec line
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data amount: money
spec order
uses line
data lines: line list
  -> add amount: 10 lines.money.gbp, rate: 2
  -> add rate: 3, amount: 4 gbp
  -> add rate: 5, amount: 0 gbp
rule total: lines -> sum amount
rule first_amount: (lines -> first).amount
rule expensive: lines -> where(amount > 5 lines.money.gbp) -> count",
    )?;
    let plan = engine.plan("order")?;
    let answer = plan.evaluate("2026", "2026", data! {})?;
    assert_eq!(answer["total"].format(), Some("32 eur"));
    assert_eq!(answer["expensive"], 1);
    assert_eq!(answer["first_amount"].format(), Some("10 gbp"));
    assert_eq!(
        answer.get("lines.2.amount").unwrap().format(),
        Some("4 gbp")
    );
    assert_eq!(
        answer.get("lines.3.amount").unwrap().format(),
        Some("0 gbp")
    );
    let replaced = plan.evaluate(
        "2026",
        "2026",
        data! {"lines": Rows(vec![data! {"rate": 7, "amount": Amount(9.into(),"eur".into())}])},
    )?;
    assert_eq!(replaced["first_amount"].format(), Some("9 eur"));
    assert_eq!(replaced["total"].format(), Some("9 eur"));
    Ok(())
}

#[test]
fn rate_can_be_a_rule_of_the_receiving_instance() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec exchange
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data base: number
data price: money
rule rate: base * 2
spec invoice
uses bank: exchange -> with base: 3, price: 5 bank.money.gbp
rule due: bank.price as eur",
    )?;
    let answer = engine.evaluate("invoice", "2026", "2026", data! {})?;
    assert_eq!(answer["due"].format(), Some("30 eur"));
    assert!(answer["due"].open().is_empty());
    Ok(())
}

#[test]
fn a_rate_depending_on_its_own_price_is_a_cycle() {
    let mut engine = Engine::new();
    let result = engine.load(
        "spec exchange
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data price: money
rule rate: price as eur as number
spec invoice
uses bank: exchange -> with price: 5 gbp
rule due: bank.price",
    );
    assert!(matches!(
        result.and_then(|_| engine.plan("invoice").map(|_| ())),
        Err(Error::Cycle(_))
    ));
}

#[test]
fn independent_bindings_use_their_own_rate_and_enforce_the_price_limit() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec exchange
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data rate: number
data price: money -> maximum 10 eur
spec invoice
uses bank: exchange -> with price: 4 bank.gbp, rate: 3
uses broker: exchange -> with rate: 2, price: 4 broker.gbp
rule high: bank.price
rule low: broker.price as broker.money.eur",
    )?;
    let answer = engine.evaluate("invoice", "2026", "2026", data! {})?;
    assert_eq!(answer["high"].violations()[0].path, "bank.price");
    assert_eq!(answer["low"].format(), Some("8 broker.money.eur"));
    let override_price = lemma_engine::InputValue::Amount(1.into(), "eur".into());
    let err = engine
        .evaluate(
            "invoice",
            "2026",
            "2026",
            data! {"broker.price": override_price},
        )
        .err()
        .expect("a bound price cannot be supplied");
    assert!(
        matches!(
            err,
            Error::Input(lemma_engine::runtime::RequestError::Intake)
        ),
        "{err:?}"
    );
    Ok(())
}

#[test]
fn a_named_selection_keeps_the_matched_rows_rate() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec line
data code: text
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data amount: money
spec order
uses line
data lines: line list
  -> key code
  -> add code: \"A\", amount: 12 eur, rate: 2
  -> add code: \"B\", amount: 12 eur, rate: 3
data wanted: text
rule selected: lines -> find wanted
rule price: selected.amount as gbp
rule total: lines -> sum amount",
    )?;
    let plan = engine.plan("order")?;
    for (code, price) in [("A", "6 gbp"), ("B", "4 gbp")] {
        let answer = plan.evaluate("2026", "2026", data! {"wanted": code})?;
        assert_eq!(answer["price"].format(), Some(price));
        assert_eq!(answer["total"].format(), Some("24 eur"));
        assert!(answer["total"].amount_in("gbp").is_none());
    }
    Ok(())
}
