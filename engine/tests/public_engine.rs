#![cfg(feature = "compiler")]

use lemma_engine::{data, Engine, Error, Requirement, Value};

const TAX: &str = "spec tax
data income: number
rule net: income * 80%";
const RETURN: &str = "spec annual_return
uses local_tax: tax
uses federal_tax: tax -> with income: local_tax.net
rule result: federal_tax.net";

#[test]
fn direct_answer_keeps_the_selected_program() -> Result<(), Error> {
    let answer = {
        let mut engine = Engine::new();
        engine.load(RETURN)?;
        engine.load(TAX)?;
        engine.evaluate(
            "annual_return",
            "2026-01-01",
            "2026-01-01",
            data! {"local_tax.income":100},
        )?
    };
    assert_eq!(answer["result"], 64);
    assert!(answer.get("absent").is_none());
    let explanation = answer["result"].explain();
    assert!(explanation.iter().any(|e| e.instance() == "local_tax"));
    assert!(explanation.iter().any(|e| e.instance() == "federal_tax"));
    assert!(answer["result"].open().is_empty());
    assert_eq!(answer["result"], 64);
    Ok(())
}

#[test]
fn plan_requests_are_independent_and_missing_data_is_an_outcome() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(TAX)?;
    engine.load(RETURN)?;
    let plan = engine.plan("annual_return")?;
    drop(engine);
    assert_eq!(
        plan.show("2026-01-01").unwrap().declaration.name,
        "annual_return"
    );
    let a = plan.evaluate("2026-01-01", "2026-01-01", data! {"local_tax.income":100})?;
    let b = plan.evaluate("2026-01-01", "2026-01-01", data! {"local_tax.income":50})?;
    let incomplete = plan.evaluate("2026-01-01", "2026-01-01", data! {})?;
    let outcome = &incomplete["result"];
    assert!(outcome.open().contains("local_tax.income"));
    assert!(!outcome.open().contains("federal_tax.income"));
    assert!(!outcome.explain().is_empty());
    let sources = outcome.violations();
    assert_eq!(sources.len(), 1);
    assert_eq!(sources[0].path, "local_tax.income");
    assert_eq!(sources[0].requirement, Requirement::Present);
    assert_eq!(b["result"], 32);
    assert_eq!(a["result"], 64);
    assert_eq!(
        plan.evaluate("2026-01-01", "2026-01-01", data! {"local_tax.income":100})?["result"],
        64
    );
    assert!(plan
        .evaluate("2026-01-01", "2026-01-01", data! {"federal_tax.income":50})
        .is_err());
    assert!(plan
        .evaluate(
            "2026-01-01",
            "2026-01-01",
            data! {"local_tax.income":50,"local_tax.income":100}
        )
        .is_err());
    assert!(plan
        .evaluate("2026-01-01", "2026-01-01", data! {"other":50})
        .is_err());
    Ok(())
}

#[test]
fn selection_uses_explicit_boundaries_and_load_is_atomic() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine
        .load("book regional\nspec tax 2026\nrule rate: 10\nspec tax 2027+02:00\nrule rate: 15")?;
    let name = ("regional", "tax");
    let plan = engine.plan(name)?;
    assert_eq!(
        plan.evaluate("2026-12-31T21:59:59Z", "2026-12-31T21:59:59Z", data! {})?["rate"],
        10
    );
    assert_eq!(
        engine.evaluate(
            name,
            "2026-12-31T22:00:00Z",
            "2026-12-31T22:00:00Z",
            data! {}
        )?["rate"],
        15
    );
    assert!(engine
        .plan(name)
        .and_then(|plan| plan.show("2025").map(drop))
        .is_err());
    assert!(engine
        .plan(name)
        .and_then(|plan| plan.show("2026 2027").map(drop))
        .is_err());
    assert!(engine
        .plan("tax")
        .and_then(|plan| plan.show("2026").map(drop))
        .is_err());
    assert!(matches!(
        engine.load("book regional\nspec benefit\nrule amount: 20\nspec tax 2026\nrule rate: 30"),
        Err(Error::DuplicateSpec { .. })
    ));
    assert_eq!(engine.specs().count(), 2);
    assert_eq!(
        engine
            .specs_in("regional")
            .map(|s| s.declaration.name.as_str())
            .collect::<Vec<_>>(),
        ["tax", "tax"]
    );
    assert_eq!(engine.specs_in("national").count(), 0);
    Ok(())
}

#[test]
fn exact_numbers_and_final_violations_are_distinct() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load("spec payment\ndata shares: number\nrule share: 1 / shares")?;
    let plan = engine.plan("payment")?;
    let one_third = plan.evaluate("2026", "2026", data! {"shares":3})?;
    let Some(Value::Number(parts)) = one_third["share"].value() else {
        panic!("expected a number")
    };
    assert_eq!(parts.numerator().limbs, [1]);
    assert_eq!(parts.denominator().limbs, [3]);
    let zero = plan.evaluate("2026", "2026", data! {"shares":0})?;
    assert_eq!(
        zero["share"].violations()[0].requirement,
        Requirement::DivisorNotZero
    );
    assert!(zero["share"].open().is_empty());
    Ok(())
}

#[test]
fn independent_rows_ask_for_their_own_data() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load("spec employee\ndata salary: number\nspec payroll\nuses employee\ndata staff: employee list\nrule payroll_total: staff -> sum salary")?;
    let plan = engine.plan("payroll")?;
    let complete = plan.evaluate(
        "2026",
        "2026",
        data! {"staff":[{"salary":4000},{"salary":3500}]},
    )?;
    assert_eq!(complete["payroll_total"], 7500);
    let partial = plan.evaluate("2026", "2026", data! {"staff":[{"salary":4000},{}]})?;
    let needed = partial["payroll_total"].open();
    assert!(needed.contains("staff.2.salary"));
    assert!(!needed.contains("staff.1.salary"));
    assert_eq!(
        plan.evaluate("2026", "2026", data! {"staff":[]})?["payroll_total"],
        0
    );
    Ok(())
}

#[test]
fn nested_results_keep_their_own_reads_and_sources() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load("spec employee\ndata salary: number\nrule net: salary * 80%\nspec payroll\nuses employee\ndata staff: employee list")?;
    let answer = engine.evaluate(
        "payroll",
        "2026",
        "2026",
        data! {"staff":[{"salary":100},{}]},
    )?;
    let first = answer.get("staff.1.net").expect("first row");
    let second = answer.get("staff.2.net").expect("second row");
    assert_eq!(first, 80);
    assert!(first.open().is_empty());
    assert!(second.open().contains("staff.2.salary"));
    assert!(!second.open().contains("staff.1.salary"));
    assert_eq!(second.violations()[0].path, "staff.2.salary");
    assert!(second.explain().iter().any(|e| e.instance() == "staff.2"));
    for path in [
        "staff[2].net",
        "staff..net",
        "staff.2.1",
        "staff.18446744073709551616.net",
        "staff.0",
        "staff.3",
        "staff.1.unknown",
        "staff.1.salary.net",
    ] {
        assert!(answer.get(path).is_none(), "{path}");
    }
    Ok(())
}

#[test]
fn dotted_row_inputs_reach_nested_results() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec payment
data amount: number
spec employee
uses payment
data payments: payment list
spec payroll
uses employee
data staff: employee list",
    )?;
    let plan = engine.plan("payroll")?;
    let answer = plan.evaluate(
        "2026",
        "2026",
        data! {
            "staff": [{}, {"payments": [{}, {}]}],
            "staff.2.payments.1.amount": 42
        },
    )?;
    assert_eq!(answer.get("staff.2.payments.1.amount").unwrap(), 42);
    let path = "staff.2.payments.2.amount";
    let missing = answer.get(path).unwrap();
    assert!(missing.open().contains(path));
    assert!(!missing.open().contains("staff[2].payments[2].amount"));
    assert_eq!(missing.violations()[0].path, path);
    assert!(missing
        .explain()
        .iter()
        .any(|e| e.instance() == "staff.2.payments.2"));
    for key in ["staff.0.payments", "staff[2].payments"] {
        let mut inputs = lemma_engine::Data::new();
        inputs.insert(key, 1);
        assert!(
            matches!(plan.evaluate("2026","2026",inputs), Err(Error::UnknownInput{path:name,suggestion:None}) if name == key)
        );
    }
    Ok(())
}

#[test]
fn scalar_inputs_lists_and_ranges_keep_their_types() -> Result<(), Error> {
    use lemma_engine::InputValue;
    let mut engine = Engine::new();
    engine.load(
        "spec payment
data payments: number list
data band: number range
data rate: ratio
data share: number
rule paid: payments -> sum
rule refund: paid * rate
rule portion: paid * share
rule width: band as number",
    )?;
    let plan = engine.plan("payment")?;
    let answer = plan.evaluate(
        "2026",
        "2026",
        data! {
            "payments":[100, 50, 30],
            "rate":InputValue::Percent(10.into()),
            "share":InputValue::Fraction(1,3),
            "band":10..22,
        },
    )?;
    assert_eq!(answer["paid"], 180);
    assert_eq!(answer["refund"], 18);
    assert_eq!(answer["portion"], 60);
    assert_eq!(answer["width"], 12);
    let item = answer.get("payments.2").expect("second payment");
    assert_eq!(item, 50);
    assert!(item.open().is_empty());
    assert!(item.explain().is_empty());
    assert!(plan
        .evaluate("2026", "2026", data! {"share":InputValue::Fraction(1,0)})
        .is_err());
    Ok(())
}

#[test]
fn supplied_dates_are_independent_of_selection() -> Result<(), Error> {
    use lemma_engine::InputValue;
    let mut engine = Engine::new();
    engine.load(
        "spec payment 2026
data clock: time
rule days: (now - 2021-01-01) / 1 day
rule surcharge: 0 unless clock > 09:00 then 10",
    )?;
    let answer = engine.evaluate(
        "payment",
        "2026",
        "2021-01-03T02:00:00+02:00",
        data! {
            "clock":InputValue::Time("11:30+02:00".into())
        },
    )?;
    assert_eq!(answer["days"], 2);
    assert_eq!(answer["surcharge"], 10);
    Ok(())
}

#[test]
fn reusable_plan_admits_each_request_at_its_actual_size() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load("spec payment\ndata payments: number list\nrule paid: payments -> sum")?;
    let plan = engine.plan("payment")?;
    assert_eq!(
        plan.evaluate("2026", "2026", data! {"payments":[10,20]})?["paid"],
        30
    );
    assert_eq!(
        plan.evaluate("2026", "2026", data! {"payments":[10]})?["paid"],
        10
    );
    for n in [0, 6, 42, 6, 1, 1, 0] {
        let items =
            lemma_engine::InputValue::List((0..n).map(lemma_engine::InputValue::Integer).collect());
        let answer = plan.evaluate("2026", "2026", data! {"payments":items})?;
        assert_eq!(answer["paid"], n * (n - 1) / 2);
    }
    Ok(())
}

#[test]
fn labelled_sources_and_typed_selection_preserve_identity_and_order() -> Result<(), Error> {
    let mut engine = Engine::new();
    let source = "spec payment 2026\ndata gross: number\nrule net: gross - fee\ndata fee: number";
    engine.load(("payment.lemma", source))?;
    let Err(Error::DuplicateSpec { first, second, .. }) = engine.load(("fees.lemma", source))
    else {
        panic!("expected duplicate payment declaration")
    };
    assert_eq!(first.file, "payment.lemma");
    assert_eq!(second.file, "fees.lemma");
    let date = "2026-03-16T12:15:00+02:00[+02:00]"
        .parse::<jiff::ZonedDateTime>()
        .unwrap();
    let plan = engine.plan("payment")?;
    assert!(std::ptr::eq(
        plan.show(&date)?,
        plan.show("2026-03-16T10:15:00Z")?
    ));
    assert_eq!(plan.show(&date).unwrap().location.file, "payment.lemma");
    let answer = plan.evaluate(&date, &date, data! {"fee":10,"gross":100})?;
    assert_eq!(
        answer.iter().map(|(name, _)| name).collect::<Vec<_>>(),
        ["gross", "net", "fee"]
    );
    assert_eq!(answer["net"], 90);
    assert!(engine
        .plan("payment")
        .and_then(|plan| plan
            .show(date + jiff::SignedDuration::from_nanos(1))
            .map(drop))
        .is_err());
    Ok(())
}

#[test]
fn amounts_use_the_rate_of_the_named_instance() -> Result<(), Error> {
    use lemma_engine::InputValue;
    let mut engine = Engine::new();
    engine.load(
        "spec exchange
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data fee: money
rule euros: fee as eur as number
spec order
uses first_bank: exchange
uses second_bank: exchange",
    )?;
    let plan = engine.plan("order")?;
    let answer = plan.evaluate(
        "2026",
        "2026",
        data! {
            "first_bank.rate":2,
            "second_bank.rate":3,
            "first_bank.fee":InputValue::Amount(5.into(),"gbp".into()),
            "second_bank.fee":InputValue::Amount(5.into(),"second_bank.gbp".into())
        },
    )?;
    assert_eq!(answer.get("first_bank.euros").unwrap(), 10);
    assert_eq!(answer.get("second_bank.euros").unwrap(), 15);
    assert!(plan
        .evaluate(
            "2026",
            "2026",
            data! {"first_bank.fee":InputValue::Amount(5.into(),"unknown".into())}
        )
        .is_err());
    Ok(())
}

#[test]
fn range_operations_use_supplied_endpoints_and_preserve_demand() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec tariff
data band: number range
rule fee: (band as number) * 3
rule half: (band as number) / 2
rule remaining: 15 - band
rule same: band is (2...12)
rule exceeds: 9 < band
rule includes: 12 in band",
    )?;
    let plan = engine.plan("tariff")?;
    let empty = plan.evaluate("2026", "2026", data! {})?;
    for name in ["fee", "half", "remaining", "same", "exceeds", "includes"] {
        assert!(empty[name].open().contains("band"), "{name}");
    }
    let a = plan.evaluate(
        "2026",
        "2026",
        data! {"band":std::ops::Range {start:13,end:3}},
    )?;
    assert_eq!(a["fee"], 30);
    assert_eq!(a["half"], 5);
    assert_eq!(a["remaining"], 5);
    for name in ["same", "exceeds", "includes"] {
        assert!(
            matches!(a[name].value(), Some(Value::Boolean(true))),
            "{name}"
        );
    }
    Ok(())
}

#[test]
fn explicit_range_conversion_precedes_products_and_quotients() -> Result<(), Error> {
    for expression in [
        "(1...4) * 2",
        "2 * (1...4)",
        "(1...4) / 2",
        "2 / (1...4)",
        "(1...4) as hour",
    ] {
        let mut engine = Engine::new();
        let code = format!("spec tariff\nuses lemma units\nrule fee: {expression}");
        engine.load(code.as_str())?;
        assert!(
            engine
                .plan("tariff")
                .and_then(|plan| plan.show("2026").map(drop))
                .is_err(),
            "{expression}"
        );
    }
    Ok(())
}

#[test]
fn calendar_comparisons_and_clock_membership_use_the_selected_span() -> Result<(), Error> {
    use lemma_engine::InputValue;
    let mut engine = Engine::new();
    engine.load(
        "spec booking
uses lemma units
data stay: date range
data visit: date
rule long_enough: 1 month <= stay
rule short: stay < 30 day
rule open: visit in 09:00...17:00
rule next_month: (stay + 1 month) as day as number",
    )?;
    let plan = engine.plan("booking")?;
    let visit =
        |date: &str| {
            plan.evaluate("2026", "2026", data! {
            "stay":InputValue::Date("2024-01-31".into())..InputValue::Date("2024-02-29".into()),
            "visit":InputValue::Date(date.into())
        })
        };
    let a = visit("2024-02-23T09:00:00Z")?;
    for name in ["long_enough", "short", "open"] {
        assert!(
            matches!(a[name].value(), Some(Value::Boolean(true))),
            "{name}"
        );
    }
    assert_eq!(a["next_month"], 58);
    assert!(matches!(
        visit("2024-02-23T17:00:00Z")?["open"].value(),
        Some(Value::Boolean(false))
    ));
    Ok(())
}

#[test]
fn range_suggestions_leave_the_input_required() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec tariff
data band: number range
  -> suggest 10...20
rule width: band as number",
    )?;
    let plan = engine.plan("tariff")?;
    let missing = plan.evaluate("2026", "2026", data! {})?;
    assert!(missing["width"].value().is_none());
    assert!(missing["width"].open().contains("band"));
    let supplied = plan.evaluate("2026", "2026", data! {"band": 7..11})?;
    assert_eq!(supplied["width"], 4);
    Ok(())
}

#[test]
fn suggestions_require_the_declared_range_type() -> Result<(), Error> {
    for (kind, suggestion, reason) in [
        (
            "ratio",
            "10%...20",
            "a ratio range requires a ratio unit such as % on both endpoints",
        ),
        (
            "number",
            "10%...20%",
            "a number range requires two bare numbers",
        ),
        ("date", "09:00...17:00", "a date range requires two dates"),
        (
            "time",
            "2025-01-01...2025-01-02",
            "a time range requires two times",
        ),
        (
            "mass",
            "1 kilogram...3 hour",
            "a measure range requires compatible units on both endpoints",
        ),
    ] {
        let mut engine = Engine::new();
        let code = format!("spec delivery\ndata mass: measure -> unit kilogram: 1\ndata band: {kind} range\n  -> suggest {suggestion}\nrule out: band");
        engine.load(code.as_str())?;
        let Err(Error::Source(issue)) = engine.plan("delivery") else {
            panic!("expected a planning diagnostic for {kind} range with {suggestion}");
        };
        let at = issue.source.unwrap();
        let message = issue.message;
        assert_eq!(message, format!("suggestion data type mismatch: {reason}"));
        assert_eq!(&code[at.start..at.end], format!("-> suggest {suggestion}"));
    }
    Ok(())
}

#[test]
fn suggestions_preserve_possible_and_actual_unit_reads() -> Result<(), Error> {
    use lemma_engine::InputValue;
    for annotation in ["", "  -> suggest 10 eur...20 gbp"] {
        let mut engine = Engine::new();
        let code = format!(
            "spec exchange
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data fees: money range
{annotation}
rule width: fees as eur as number"
        );
        engine.load(code.as_str())?;
        let plan = engine.plan("exchange")?;
        let missing = plan.evaluate("2026", "2026", data! {})?;
        let width = &missing["width"];
        assert!(width.value().is_none());
        assert!(width.open().contains("fees"));
        assert!(width.open().contains("rate"));
        assert_eq!(
            width
                .violations()
                .iter()
                .map(|v| v.path.as_str())
                .collect::<Vec<_>>(),
            ["fees"]
        );
        let supplied = plan.evaluate("2026", "2026", data! {"fees": InputValue::Amount(3.into(),"eur".into())..InputValue::Amount(10.into(),"eur".into())})?;
        assert_eq!(supplied["width"], 7);
        assert!(supplied["width"].open().is_empty());
    }
    Ok(())
}

#[test]
fn suggested_times_require_matching_offsets() -> Result<(), Error> {
    let mut engine = Engine::new();
    let code = "spec opening
data hours: time range
  -> suggest 09:00Z...17:00+01:00
rule open: 11:00 in hours";
    engine.load(code)?;
    let Err(Error::Source(issue)) = engine.plan("opening") else {
        panic!("expected an offset mismatch on the suggested hours");
    };
    let at = issue.source.unwrap();
    let message = issue.message;
    assert_eq!(
        message,
        "time range endpoints must have the same timezone offset"
    );
    assert_eq!(&code[at.start..at.end], "-> suggest 09:00Z...17:00+01:00");
    Ok(())
}

#[test]
fn range_limits_are_checked_in_their_declared_units() -> Result<(), Error> {
    for (declaration, message) in [
        (
            "units.mass range -> lower 900 kilogram -> upper 1 tonne -> minimum 101 kilogram",
            "range minimum exceeds the span from lower to upper",
        ),
        (
            "time range -> lower 09:00 -> upper 10:00 -> minimum 61 minute",
            "range minimum exceeds the span from lower to upper",
        ),
        (
            "number range -> maximum -1",
            "range minimum and maximum cannot be negative",
        ),
        (
            "ratio range -> minimum 20% -> maximum 150 permille",
            "range minimum exceeds maximum",
        ),
        (
            "time range -> lower 10:00 -> upper 09:00",
            "range lower bound exceeds upper bound",
        ),
        (
            "date range -> minimum 1 month -> suggest 2024-01-31...2024-02-28",
            "range suggestion violates the minimum constraint",
        ),
        (
            "date range -> minimum 30 day -> default 2024-01-31...2024-02-29",
            "range fallback violates the minimum constraint",
        ),
        (
            "time range -> maximum 1 hour -> suggest 09:00...10:01",
            "range suggestion violates the maximum constraint",
        ),
        (
            "units.mass range -> upper 1 tonne -> suggest 1001 kilogram...500 kilogram",
            "range suggestion violates the upper constraint",
        ),
    ] {
        let mut engine = Engine::new();
        let code =
            format!("spec delivery\nuses lemma units\ndata band: {declaration}\nrule out: band");
        engine.load(code.as_str())?;
        let Err(Error::Source(issue)) = engine.plan("delivery") else {
            panic!("expected invalid range constraint for {declaration}");
        };
        let actual = issue.message;
        assert_eq!(actual, message, "{declaration}");
    }
    Ok(())
}

#[test]
fn equal_range_limits_allow_reversed_suggestions_without_supplying_data() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec booking
uses lemma units
data dates: date range
  -> minimum 1 month
  -> maximum 1 month
  -> suggest 2024-02-29...2024-01-31
rule confirmed: dates as month as number",
    )?;
    let a = engine.evaluate("booking", "2026", "2026", data! {})?;
    assert!(a["confirmed"].value().is_none());
    assert!(a["confirmed"].open().contains("dates"));
    Ok(())
}

#[test]
fn range_bounds_with_a_supplied_rate_are_checked_at_evaluation() -> Result<(), Error> {
    use lemma_engine::InputValue;
    let mut engine = Engine::new();
    engine.load(
        "spec exchange
data rate: number
data money: measure -> unit eur: 1 -> unit gbp: rate
data fees: money range
  -> maximum 5 gbp
  -> suggest 1 eur...9 eur
rule width: fees as eur as number",
    )?;
    let plan = engine.plan("exchange")?;
    let fees =
        || InputValue::Amount(1.into(), "eur".into())..InputValue::Amount(9.into(), "eur".into());
    let accepted = plan.evaluate("2026", "2026", data! {"fees": fees(), "rate": 2})?;
    assert_eq!(accepted["width"], 8);
    let rejected = plan.evaluate("2026", "2026", data! {"fees": fees(), "rate": 1})?;
    assert!(rejected["width"].value().is_none());
    assert_eq!(
        rejected["width"]
            .violations()
            .iter()
            .map(|v| v.path.as_str())
            .collect::<Vec<_>>(),
        ["fees"]
    );
    Ok(())
}

#[test]
fn scalar_type_limits_apply_to_endpoints_independently_of_width() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec grading
data score: number -> minimum 20 -> maximum 100
data band: score range -> minimum 5 -> maximum 10
rule points: band as number",
    )?;
    let plan = engine.plan("grading")?;
    for (band, width) in [(20..25, 5), (90..100, 10)] {
        let answer = plan.evaluate("2026", "2026", data! {"band":band})?;
        assert_eq!(answer["points"], width);
    }
    for (band, cause) in [
        (19..25, Requirement::Lower),
        (95..101, Requirement::Upper),
        (50..54, Requirement::Minimum),
        (40..51, Requirement::Maximum),
    ] {
        let answer = plan.evaluate("2026", "2026", data! {"band":band})?;
        assert!(answer["points"].value().is_none());
        assert_eq!(answer["points"].violations()[0].requirement, cause);
        assert_eq!(
            answer["points"]
                .violations()
                .iter()
                .map(|v| v.path.as_str())
                .collect::<Vec<_>>(),
            ["band"]
        );
    }
    Ok(())
}

#[test]
fn an_outcome_tells_what_is_required_open_and_known() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec quote
data price: number
data quantity: 1
data member: boolean
data discount: number
rule net: price * quantity
  unless member then price * quantity - discount
rule blocked: veto \"not for sale\"",
    )?;
    let plan = engine.plan("quote")?;
    let answer = plan.evaluate("2026", "2026-03-15", data! {})?;
    let net = &answer["net"];
    assert_eq!(net.required(), Some(&["price".into(), "member".into()][..]));
    let sorted = |mut paths: Vec<String>| {
        paths.sort();
        paths
    };
    assert_eq!(sorted(net.open().paths()), ["discount", "member", "price"]);
    assert_eq!(net.known().paths(), ["quantity"]);
    assert_eq!(answer["blocked"].required(), None);
    assert!(answer["blocked"].open().is_empty());

    let answer = plan.evaluate("2026", "2026-03-15", data! {"price":10,"member":false})?;
    let net = &answer["net"];
    assert_eq!(net.required(), Some(&["price".into(), "member".into()][..]));
    assert!(net.open().is_empty());
    assert_eq!(sorted(net.known().paths()), ["member", "price", "quantity"]);
    assert!(!net.known().contains("discount"));
    Ok(())
}
