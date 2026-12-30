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
    assert!(a["missing"].open().contains("missing"));
    Ok(())
}

#[test]
fn result_units_are_per_occurrence() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec freight
uses lemma units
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
    assert!(a["first_fee"].open().is_empty());
    let b = plan.evaluate(
        "2026",
        "2026",
        data! {"first_bank.fee":InputValue::Amount(6.into(),"eur".into())},
    )?;
    // `gbp` has no size, so the result has another unit of the measure.
    assert_eq!(b["first_fee"].preferred_unit(), Some("gbp"));
    assert_eq!(
        b["first_fee"].amount(),
        Some(("eur", lemma_engine::core::math::rationals::from_i64(6)))
    );
    assert_eq!(b["first_fee"].format(), Some("6 eur"));
    assert!(b["first_fee"].value().is_some());
    assert!(b["first_fee"].open().is_empty());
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
data billed: money -> default 12 eur
spec pricing 2025
data rate: number -> default 3
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data billed: money -> default 12 eur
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

#[test]
fn a_value_passed_to_another_spec_keeps_its_unit() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec item
data fee: measure
  -> unit eur: 1
  -> unit usd: 0.5
data share: ratio
  -> unit basis_point: 10000
rule shown: fee
rule part: share
spec order
data late: boolean
data price: item.fee
uses item
  -> with fee: chosen, share: 30 item.share.basis_point
uses other: item
  -> with fee: price
uses inner: middle
  -> with fee: price
rule chosen: 10 item.eur
  unless late then 10 item.usd
rule through: item.shown
rule direct: item.fee
rule supplied: other.shown
rule deep: inner.shown
rule part: item.part
spec middle
uses item
  -> with fee: fee
data fee: item.fee
rule shown: item.shown
spec rows
uses item
data items: item list
  -> add fee: 10 usd
  -> add fee: 10 eur
rule early: (items -> first).shown
rule late: (items -> last).shown",
    )?;
    let shown = |spec: &str, late: bool, rule: &str| {
        let input = if spec == "order" {
            data! {"late": late, "price": "4 usd"}
        } else {
            data! {}
        };
        let answer = engine.evaluate(spec, "2026", "2026", input).unwrap();
        let outcome = &answer[rule];
        let explained = outcome.explain();
        assert_eq!(
            explained.root().unwrap().format(),
            outcome.format(),
            "{rule}"
        );
        outcome.format().unwrap().to_owned()
    };
    for (spec, rule, on_time, late) in [
        ("order", "chosen", "10 item.fee.eur", "10 item.fee.usd"),
        ("order", "through", "10 eur", "10 usd"),
        ("order", "direct", "10 eur", "10 usd"),
        ("order", "supplied", "4 usd", "4 usd"),
        ("order", "deep", "4 usd", "4 usd"),
        (
            "order",
            "part",
            "30 item.share.basis_point",
            "30 item.share.basis_point",
        ),
        ("rows", "early", "10 usd", "10 usd"),
        ("rows", "late", "10 eur", "10 eur"),
    ] {
        assert_eq!(shown(spec, false, rule), on_time, "{spec} {rule}");
        assert_eq!(shown(spec, true, rule), late, "{spec} {rule}");
    }
    Ok(())
}

#[test]
fn a_result_prefers_the_unit_of_the_branch_that_applies() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec quote
data late: boolean
data paid: money
data money: measure
  -> unit eur: 1
  -> unit usd: 0.5
data spread: ratio
  -> unit basis_point: 10000
rule fee: 10 eur
  unless late then 10 usd
rule doubled: fee * 2
rule settled: paid
  unless late then 3 usd
rule margin: 10 percent
  unless late then 50 basis_point
spec order
uses quote
rule fee: quote.doubled
rule total: fee + 1 eur",
    )?;
    let shown = |spec: &str, prefix: &str, late: bool, rule: &str| {
        let mut input = data! {};
        input.insert(format!("{prefix}late"), late);
        input.insert(format!("{prefix}paid"), "4 usd");
        let answer = engine.evaluate(spec, "2026", "2026", input).unwrap();
        let outcome = &answer[rule];
        let explained = outcome.explain();
        assert_eq!(
            explained.root().unwrap().format(),
            outcome.format(),
            "{rule}"
        );
        (
            outcome.preferred_unit().unwrap().to_owned(),
            outcome.format().unwrap().to_owned(),
        )
    };
    for (spec, prefix, rule, on_time, late) in [
        ("quote", "", "fee", ("eur", "10 eur"), ("usd", "10 usd")),
        ("quote", "", "doubled", ("eur", "20 eur"), ("usd", "20 usd")),
        ("quote", "", "settled", ("usd", "4 usd"), ("usd", "3 usd")),
        (
            "quote",
            "",
            "margin",
            ("percent", "10%"),
            ("basis_point", "50 basis_point"),
        ),
        (
            "order",
            "quote.",
            "fee",
            ("eur", "20 eur"),
            ("usd", "20 usd"),
        ),
        (
            "order",
            "quote.",
            "total",
            ("eur", "21 eur"),
            ("usd", "22 usd"),
        ),
    ] {
        for (holds, (unit, text)) in [(false, on_time), (true, late)] {
            assert_eq!(
                shown(spec, prefix, holds, rule),
                (unit.to_owned(), text.to_owned()),
                "{spec}.{rule}"
            );
        }
    }
    Ok(())
}

#[test]
fn a_supplied_row_keeps_its_unit_however_a_rule_selects_it() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        r#"spec employee
data name: text
data eur_per_usd: number
data money: measure
  -> unit eur: 1
  -> unit usd: eur_per_usd
data salary: money
rule bonus: salary * 10%

spec payroll
uses employee
data staff: employee list
data desks: employee list
  -> key name
rule lead: staff -> last
rule named: lead.salary
rule last_one: (staff -> last).salary
rule bonus: (staff -> last).bonus
rule second: (staff -> find 2).salary * 2
rule matching: (staff -> where(eur_per_usd > 0.6) -> first).salary
rule desk: (desks -> find "Ada").salary
rule none_or_last:
  1 employee.money.eur
  unless (staff -> count) is 2 then (staff -> last).salary
"#,
    )?;
    let person = |name: &str, rate: &str, salary: &str| {
        data! {"name": name, "eur_per_usd": rate, "salary": salary}
    };
    let ada = person("Ada", "0.5", "9000 eur");
    let grace = person("Grace", "0.8", "9500 usd");
    let answer = engine.evaluate(
        "payroll",
        "2026",
        "2026",
        data! {
            "staff": InputValue::Rows(vec![ada, grace]),
            "desks": InputValue::Rows(vec![person("Ada", "0.5", "3 usd")])
        },
    )?;
    for (rule, text) in [
        ("named", "9500 usd"),
        ("last_one", "9500 usd"),
        ("bonus", "950 usd"),
        ("second", "19000 usd"),
        ("matching", "9500 usd"),
        ("desk", "3 usd"),
        ("none_or_last", "9500 usd"),
        ("staff.2.salary", "9500 usd"),
        ("staff.2.bonus", "950 usd"),
        ("staff.1.salary", "9000 eur"),
    ] {
        let outcome = answer.get(rule).unwrap_or_else(|| panic!("{rule}"));
        assert_eq!(outcome.format(), Some(text), "{rule}");
        assert_eq!(outcome.units(), ["eur", "usd"], "{rule}");
        assert!(outcome.amount_in("eur").is_some(), "{rule}");
        assert!(outcome.amount_in("usd").is_some(), "{rule}");
    }
    Ok(())
}
