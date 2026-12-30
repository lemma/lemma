#![cfg(feature = "compiler")]

use lemma_engine::{data, Engine, Error, InputValue, Value};

#[test]
fn global_observation_date_follows_book_boundaries() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "book tax
spec calendar
data observed: date
spec threshold
uses global calendar
rule recent: calendar.observed >= 2025-01-01
spec income_tax
uses global calendar
uses threshold
rule recent: threshold.recent
book payroll
spec calendar
data observed: date
spec salary
uses lemma units
uses global calendar
uses current: tax income_tax -> with calendar.observed: calendar.observed
uses independent: tax income_tax
uses historical: tax income_tax 2021 -> with calendar.observed: 2021-06-01
rule today: current.recent
rule separate: independent.recent
rule past_result: historical.recent
rule length: 1 kilometer as meter as number",
    )?;
    let plan = engine.plan(("payroll", "salary"))?;
    let a = plan.evaluate("2026", "2026", data! {})?;
    assert!(a["today"].open().contains("calendar.observed"));
    assert!(a["separate"].open().contains("tax.calendar.observed"));
    assert!(!a["separate"].open().contains("calendar.observed"));
    assert!(matches!(
        a["past_result"].value(),
        Some(Value::Boolean(false))
    ));
    assert!(a["length"].open().is_empty());
    assert_eq!(a["length"], 1000);
    let b=plan.evaluate("2026", "2026", data!{"calendar.observed":InputValue::Date("2025-05-01".into()),"tax.calendar.observed":InputValue::Date("2023-01-01".into())})?;
    assert!(matches!(b["today"].value(), Some(Value::Boolean(true))));
    assert!(matches!(b["separate"].value(), Some(Value::Boolean(false))));
    Ok(())
}

#[test]
fn book_rate_and_independent_salaries() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec policy
data rate: number
spec employee
uses global policy
data salary: number
rule tax: salary * policy.rate
spec payroll
uses employee
data staff: employee list
rule total: staff -> sum tax",
    )?;
    let plan = engine.plan("payroll")?;
    let a = plan.evaluate(
        "2026",
        "2026",
        data! {"staff":[{"salary":3},{"salary":5}],"policy.rate":2},
    )?;
    assert_eq!(a["total"], 16);
    let b = plan.evaluate("2026", "2026", data! {"staff":[{"salary":3},{}]})?;
    assert!(b["total"].open().contains("policy.rate"));
    assert!(b["total"].open().contains("staff.2.salary"));
    assert!(!b["total"].open().contains("staff.1.salary"));
    Ok(())
}

#[test]
fn shared_input_defaults_use_the_importing_instances_rate() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec pricing
data rate: number
data money: measure -> unit eur: 1 -> unit gbp: rate
data fee: money -> default 1 gbp
rule euros: fee as eur as number
spec bank
data exchange: number
uses global pricing -> with rate: exchange
rule euros: pricing.euros
spec bills
uses first_bank: bank -> with exchange: 2
uses second_bank: bank -> with exchange: 3
rule total: first_bank.euros + second_bank.euros",
    )?;
    let plan = engine.plan("bills")?;
    assert_eq!(plan.evaluate("2026", "2026", data! {})?["total"], 5);
    assert_eq!(
        plan.evaluate(
            "2026",
            "2026",
            data! {"pricing.fee":InputValue::Amount(4.into(),"first_bank.pricing.eur".into())}
        )?["total"],
        8
    );
    Ok(())
}

#[test]
fn closest_binding_wins_and_a_third_book_is_independent() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "book banking
spec policy
data rate: number
book savings
spec account
uses global banking policy
rule interest: policy.rate
book tax
spec rebate
uses global banking policy -> with rate: 7
rule amount: policy.rate
spec income
uses global banking policy
uses rebate
uses savings account
rule amount: policy.rate + rebate.amount + account.interest
book payroll
spec salary
uses global banking policy
uses tax income -> with policy.rate: policy.rate
rule amount: income.amount",
    )?;
    let plan = engine.plan(("payroll", "salary"))?;
    let a = plan.evaluate(
        "2026",
        "2026",
        data! {"policy.rate":2,"savings.policy.rate":3},
    )?;
    assert_eq!(a["amount"], 12);
    Ok(())
}

#[test]
fn ten_consumers_need_one_input_on_each_evaluation() -> Result<(), Error> {
    let mut engine = Engine::new();
    let mut source=String::from("spec policy\ndata rate: number\nspec office\nuses global levy: policy\nrule charge: levy.rate\nspec accounts\n");
    let mut charges = vec![];
    for office in 1..=10 {
        source.push_str(&format!("uses office_{office}: office\n"));
        charges.push(format!("office_{office}.charge"));
    }
    source.push_str(&format!("rule total: {}", charges.join(" + ")));
    engine.load(&source)?;
    let plan = engine.plan("accounts")?;
    assert_eq!(
        plan.evaluate("2026", "2026", data! {"levy.rate":3})?["total"],
        30
    );
    assert!(plan.evaluate("2026", "2026", data! {})?["total"]
        .open()
        .contains("levy.rate"));
    let missing = plan.evaluate("2026", "2026", data! {})?;
    let causes = missing["total"].violations();
    assert_eq!(causes.len(), 1);
    assert_eq!(causes[0].path, "levy.rate");
    assert!(missing["total"]
        .explain()
        .iter()
        .any(|e| e.instance() == "office_1.levy"));
    assert!(missing["total"]
        .explain()
        .iter()
        .any(|e| e.instance() == "office_10.levy"));
    assert!(plan
        .evaluate("2026", "2026", data! {"office_1.levy.rate":3})
        .is_err());
    Ok(())
}

#[test]
fn selected_version_uses_only_its_own_policy() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec policy
data rate: number
spec tariff
uses global policy
rule fee: policy.rate
spec tariff 2025
uses global policy -> with rate: 9
rule fee: policy.rate
spec invoice
data filed: date
uses band: tariff -> effective filed
rule fee: band.fee",
    )?;
    let plan = engine.plan("invoice")?;
    assert_eq!(
        plan.evaluate(
            "2026",
            "2026",
            data! {"filed":InputValue::Date("2025".into())}
        )?["fee"],
        9
    );
    assert_eq!(
        plan.evaluate(
            "2026",
            "2026",
            data! {"filed":InputValue::Date("2024".into()),"policy.rate":4}
        )?["fee"],
        4
    );
    Ok(())
}

#[test]
fn row_templates_inherit_the_shared_rate_unless_they_bind_it() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec policy
data rate: number
spec employee
uses global policy
data salary: number
rule tax: salary * policy.rate
spec payroll
uses employee
uses salaried: employee -> with salary: 3
uses consultant: employee -> with salary: 5 -> with policy.rate: 7
data staff: employee list -> add salaried, consultant
rule total: staff -> sum tax",
    )?;
    let plan = engine.plan("payroll")?;
    assert_eq!(
        plan.evaluate("2026", "2026", data! {"policy.rate":2})?["total"],
        41
    );
    assert_eq!(
        plan.evaluate(
            "2026",
            "2026",
            data! {"staff":[{"salary":3},{"salary":5}],"policy.rate":2}
        )?["total"],
        16
    );
    Ok(())
}

#[test]
fn configured_template_passes_its_override_to_each_row() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec policy
data rate: number
spec employee
uses global policy
data salary: number
rule tax: salary * policy.rate
spec payroll
uses salaried: employee -> with policy.rate: 5
data staff: salaried list
rule total: staff -> sum tax",
    )?;
    let plan = engine.plan("payroll")?;
    assert_eq!(
        plan.evaluate("2026", "2026", data! {"staff":[{"salary":3},{"salary":5}]})?["total"],
        40
    );
    Ok(())
}

#[test]
fn book_versions_have_distinct_keys() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec policy
data rate: number
spec policy 2025
data rate: number
spec income
uses global previous: policy 2024
uses global current: policy 2025
rule total: previous.rate + current.rate",
    )?;
    let plan = engine.plan("income")?;
    let answer = plan.evaluate("2026", "2026", data! {})?;
    let violations = answer["total"].violations();
    assert_eq!(violations.len(), 2);
    let mut data = lemma_engine::Data::new();
    for cause in violations {
        assert!(answer["total"].open().contains(&cause.path));
        data.insert(cause.path, 3);
    }
    assert_eq!(plan.evaluate("2026", "2026", data)?["total"], 6);
    Ok(())
}

#[test]
fn book_input_cannot_shadow_an_ordinary_path() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec policy
data rate: number
spec contract
data rate: number
spec payroll
uses policy: contract
uses billing
rule total: policy.rate + billing.amount
spec billing
uses global policy
rule amount: policy.rate",
    )?;
    assert!(
        matches!(engine.plan("payroll"),Err(Error::Source(issue)) if issue.message.contains("ambiguous book input"))
    );
    Ok(())
}

#[test]
fn global_alias_survives_formatting_and_inspection() -> Result<(), Error> {
    let mut engine = Engine::new();
    let source="spec settings\ndata rate: number\nspec invoice\nuses global settings\nrule amount: settings.rate";
    let formatted = lemma_engine::formatting::format_source(
        source,
        lemma_engine::parsing::source::SourceType::Volatile,
    )
    .expect("format");
    engine.load(&formatted)?;
    let global = engine
        .specs()
        .find(|s| s.declaration.name == "invoice")
        .expect("invoice");
    assert!(matches!(
        global.declaration.data[0].value,
        lemma_engine::parsing::DataValue::Import { global: true, .. }
    ));
    assert_eq!(
        engine
            .plan("invoice")?
            .evaluate("2026", "2026", data! {"settings.rate":4})?["amount"],
        4
    );
    Ok(())
}

#[test]
fn book_clock_is_explicit_and_lazy() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec invoice
data observed_at: date
data active: boolean
rule recent: observed_at >= 2025-01-01
rule late: false unless active then now >= 2025-01-01
spec clock_only
uses lemma units
rule overdue: now >= 2025-01-01",
    )?;
    let plan = engine.plan("invoice")?;
    let a = plan.evaluate(
        "2026",
        "2026",
        data! {"active":false,"observed_at":InputValue::Date("2026".into())},
    )?;
    assert!(matches!(a["late"].value(), Some(Value::Boolean(false))));
    assert!(a["late"].open().is_empty());
    assert!(matches!(a["recent"].value(), Some(Value::Boolean(true))));
    let b = plan.evaluate("2026", "2024", data! {"active":true,})?;
    assert!(b["recent"].open().contains("observed_at"));
    assert!(matches!(b["late"].value(), Some(Value::Boolean(false))));
    assert!(!engine
        .plan("clock_only")?
        .evaluate("2026", "2026", data! {})?["overdue"]
        .open()
        .contains("now"));
    Ok(())
}

#[test]
fn a_missing_binding_does_not_fall_through_to_the_book() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec policy
data rate: number -> default 1
spec payroll
data custom: number
uses global independent: policy
uses global exception: policy -> with rate: custom
rule original: independent.rate
rule changed: exception.rate",
    )?;
    let plan = engine.plan("payroll")?;
    let a = plan.evaluate("2026", "2026", data! {"independent.rate":3})?;
    assert_eq!(a["original"], 3);
    assert!(a["changed"].open().contains("custom"));
    assert!(!a["changed"].open().contains("independent.rate"));
    assert!(plan
        .evaluate(
            "2026",
            "2026",
            data! {"independent.rate":3,"INDEPENDENT.RATE":5}
        )
        .is_err());
    Ok(())
}

#[test]
fn dynamic_global_version_uses_only_the_selected_source() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec policy
data rate: number
spec policy 2025
data rate: number
spec income
data filed: date
uses global levy: policy -> effective filed
rule total: levy.rate",
    )?;
    let plan = engine.plan("income")?;
    let old = plan.evaluate(
        "2026",
        "2026",
        data! {"filed":InputValue::Date("2024".into())},
    )?;
    let new = plan.evaluate(
        "2026",
        "2026",
        data! {"filed":InputValue::Date("2025".into())},
    )?;
    assert!(old["total"].open().contains("levy.rate"));
    assert!(!new["total"].open().contains("levy.rate"));
    let missing = new["total"].violations();
    assert_eq!(missing.len(), 1);
    let mut data = data! {"filed":InputValue::Date("2025".into())};
    data.insert(missing[0].path.clone(), 5);
    assert_eq!(plan.evaluate("2026", "2026", data)?["total"], 5);
    Ok(())
}

#[test]
fn ordinary_descendants_of_a_global_alias_remain_local() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec exchange
data spread: number
spec policy
uses exchange
data rate: number
rule charge: rate + exchange.spread
spec bills
uses global first_bank: policy
uses global second_bank: policy
rule total: first_bank.charge + second_bank.charge",
    )?;
    let plan = engine.plan("bills")?;
    let a = plan.evaluate(
        "2026",
        "2026",
        data! {"first_bank.rate":2,"second_bank.rate":2,"first_bank.exchange.spread":1},
    )?;
    assert!(a["total"].open().contains("second_bank.exchange.spread"));
    assert_eq!(
        plan.evaluate(
            "2026",
            "2026",
            data! {"first_bank.rate":2,"second_bank.rate":2,"first_bank.exchange.spread":1,"second_bank.exchange.spread":3}
        )?["total"],
        8
    );
    Ok(())
}

#[test]
fn global_cannot_qualify_a_spec_declaration() {
    let mut engine = Engine::new();
    assert!(engine
        .load("global spec pricing\ndata rate: number")
        .is_err());
}

#[test]
fn historical_pin_and_calculation_date_are_independent() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "book tax
spec income_tax
uses lemma units
data birth_date: date
data observed_at: date
rule age: birth_date...observed_at as year
book payroll
spec salary
uses lemma units
uses current: tax income_tax -> with observed_at: now
uses historical: tax income_tax 2021 -> with observed_at: 2021-06-01
rule age_months: current.age as month as number
rule previous_months: historical.age as month as number",
    )?;
    let plan = engine.plan(("payroll", "salary"))?;
    let a = plan.evaluate(
        "2026",
        "2025-08-01",
        data! {
            "current.birth_date":InputValue::Date("2000-07-01".into()),
            "historical.birth_date":InputValue::Date("2000-07-01".into())
        },
    )?;
    assert_eq!(a["age_months"], 25 * 12 + 1);
    assert_eq!(a["previous_months"], 20 * 12 + 11);
    Ok(())
}

#[test]
fn one_clock_across_books_global_imports_and_rows() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "book billing
spec calendar
rule overdue: 2024-01-02 in past
spec line
uses global calendar
rule late: calendar.overdue and now >= 2024-01-03
book payroll
spec invoice
uses line: billing line
data lines: line list
rule current: now
rule late: line.late
rule count_late: lines -> where(lines.late) -> count",
    )?;
    for selection in ["2023", "2026"] {
        let plan = engine.plan(("payroll", "invoice"))?;
        let schema = plan.input_schema(selection).unwrap();
        assert!(schema["properties"].get("now").is_none());
        assert!(plan.input_kind(selection, "now").is_err());
        let missing = plan.evaluate(selection, selection, data! {})?;
        assert!(!missing["late"].open().contains("now"));
        for (instant, count) in [
            ("2024-01-03T02:00:00+02:00", 1),
            ("2024-01-03T00:00:00Z", 1),
            ("2024-01-02", 0),
        ] {
            let answer = plan.evaluate(
                selection,
                instant,
                data! {"lines":InputValue::Rows(vec![data!{}])},
            )?;
            assert_eq!(answer["count_late"], count);
            assert!(matches!(answer["late"].value(),Some(Value::Boolean(v)) if v==(count==1)));
        }
    }
    Ok(())
}

#[test]
fn clock_migration_diagnostics() -> Result<(), Error> {
    for decl in [
        "data now: date",
        "rule now: 2024-01-01",
        "uses now: lemma units",
    ] {
        let mut engine = Engine::new();
        let problem = engine.load(&format!("spec invoice\n{decl}")).unwrap_err();
        assert!(problem.to_string().contains("observed_at"), "{problem}");
    }
    let mut engine = Engine::new();
    engine.load("spec invoice\nrule current: now")?;
    let plan = engine.plan("invoice")?;
    let error = plan
        .evaluate(
            "2026",
            "2026",
            data! {"std.now":InputValue::Date("2024".into())},
        )
        .err()
        .expect("obsolete path");
    assert!(error.to_string().contains("evaluation_at"), "{error}");
    Ok(())
}

#[test]
fn nested_global_inputs_in_rows_stay_local() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec exchange
data spread: number
spec policy
uses exchange
data rate: number
rule charge: rate + exchange.spread
spec line
uses global policy
data amount: number
rule charge: amount * policy.charge
spec bills
uses line
data lines: line list
rule total: lines -> sum lines.charge",
    )?;
    let plan = engine.plan("bills")?;
    let partial = plan.evaluate(
        "2026",
        "2026",
        data! {"policy.rate":2,"lines":[{"amount":3,"policy.exchange.spread":1},{"amount":5}]},
    )?;
    assert!(partial["total"]
        .open()
        .contains("lines.2.policy.exchange.spread"));
    let complete=plan.evaluate("2026", "2026", data!{"policy.rate":2,"lines":[{"amount":3,"policy.exchange.spread":1},{"amount":5,"policy.exchange.spread":2}]})?;
    assert_eq!(complete["total"], 29);
    Ok(())
}

#[test]
fn migrated_expressions_keep_their_grouping_after_formatting() -> Result<(), Error> {
    use lemma_engine::{formatting::format_source, parsing::source::SourceType};
    let source = "spec shift
uses lemma units
rule elapsed: (2024-01-01T03:30:00Z as time - 01:00:00) as minute
rule negated_left: not(true) or true
rule both: not(true or true)
rule single: sqrt 9 + 7
rule grouped: sqrt(9 + 7)";
    let formatted = format_source(source, SourceType::Volatile).expect("format");
    assert_eq!(
        format_source(&formatted, SourceType::Volatile).expect("format again"),
        formatted
    );
    for text in [source, &formatted] {
        let mut engine = Engine::new();
        engine.load(text)?;
        let answer = engine.evaluate("shift", "2026", "2026", data! {})?;
        assert_eq!(answer["elapsed"].format(), Some("150 minute"));
        assert!(matches!(
            answer["negated_left"].value(),
            Some(Value::Boolean(true))
        ));
        assert!(matches!(
            answer["both"].value(),
            Some(Value::Boolean(false))
        ));
        assert_eq!(answer["single"], 10);
        assert_eq!(answer["grouped"], 4);
    }
    Ok(())
}

#[test]
fn elapsed_time_subtraction_names_the_required_conversion() {
    let mut engine = Engine::new();
    engine
        .load("spec shift\nuses lemma units\nrule elapsed: 2024-01-01T03:30:00Z - 01:00:00")
        .unwrap();
    let problem = engine.plan("shift").err().expect("invalid subtraction");
    assert!(problem.to_string().contains("as time"), "{problem}");
}

const SHARED_LIST: &str = "spec interval
data minutes: number
rule twice: minutes * 2
spec settings
uses interval
data intervals: interval list
rule total: intervals -> sum intervals.twice
spec line
uses global settings
data amount: number
rule cost: amount * settings.total
spec sheet
uses line
uses global settings
data lines: line list
rule total: lines -> sum lines.cost
rule direct: settings.total + line.settings.total";

#[test]
fn every_use_of_a_global_reads_the_rows_of_its_shared_list() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(SHARED_LIST)?;
    let plan = engine.plan("sheet")?;
    let intervals = || data! {"settings.intervals":[{"minutes":3},{"minutes":4}]};
    let mut data = intervals();
    data.insert("lines", vec![data! {"amount":2}, data! {"amount":1}]);
    let answer = plan.evaluate("2026", "2026", data)?;
    assert_eq!(answer["total"], 42);
    assert_eq!(answer["direct"], 28);

    let data = data! {"settings.intervals":[{"minutes":3},{}]};
    let answer = plan.evaluate("2026", "2026", data)?;
    assert_eq!(
        answer["direct"].open().paths(),
        ["settings.intervals.2.minutes"]
    );
    let answer = plan.evaluate("2026", "2026", data! {})?;
    assert_eq!(answer["direct"], 0);
    Ok(())
}

#[test]
fn a_request_replaces_the_written_rows_of_a_global() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(&SHARED_LIST.replace(
        "interval list",
        "interval list\n  -> add minutes: 5\n  -> add minutes: 6",
    ))?;
    let plan = engine.plan("sheet")?;
    assert_eq!(plan.evaluate("2026", "2026", data! {})?["direct"], 44);
    let patch = data! {"settings.intervals.1.minutes":3,"lines":[{"amount":2}]};
    let answer = plan.evaluate("2026", "2026", patch)?;
    assert_eq!(answer["direct"], 36);
    assert_eq!(answer["total"], 36);
    let rows = data! {"settings.intervals":[{"minutes":1}]};
    assert_eq!(plan.evaluate("2026", "2026", rows)?["direct"], 4);
    let error = plan
        .evaluate("2026", "2026", data! {"settings.intervals.3.minutes":1})
        .err()
        .expect("the list has no third row");
    assert_eq!(
        error.to_string(),
        "The request has no row 'settings.intervals.3'. Supply the list with all of its rows."
    );
    Ok(())
}

#[test]
fn each_row_of_a_global_alias_has_its_own_data() -> Result<(), Error> {
    for (binding, rows, input, total) in [
        ("", "\n  -> add a: 3", data! {}, 7),
        ("", "\n  -> add b: 4", data! {"rows.1.a":3}, 10),
        ("", "", data! {"rows":[{"a":5},{"a":6}]}, 24),
        ("\n  -> with b: 2", "\n  -> add a: 3", data! {}, 8),
        ("\n  -> with b: 2", "", data! {"rows":[{"a":5}]}, 12),
    ] {
        let mut engine = Engine::new();
        engine.load(&format!(
            "spec target
data a: number
data b: number
  -> default 1
rule d: a * 2 + b
spec sheet
uses global target{binding}
data rows: target list{rows}
rule total: rows -> sum rows.d"
        ))?;
        let answer = engine.evaluate("sheet", "2026", "2026", input)?;
        assert_eq!(answer["total"], total, "{binding} {rows}");
    }
    Ok(())
}

#[test]
fn a_supplied_row_names_a_unit_that_a_shared_rate_sizes() -> Result<(), Error> {
    for (size, usd) in [("rate", 4), ("eur_per_usd", 2)] {
        for (fallback, omitted) in [("", None), ("\n  -> default 3 usd", Some(3 * usd))] {
            let mut engine = Engine::new();
            engine.load(&format!(
                "spec rates
data rate: number
data money: measure
  -> unit eur: 1
  -> unit usd: {size}
rule eur_per_usd: rate / 2
spec line
uses global rates
data price: rates.money{fallback}
rule euro: price as eur
spec order
uses line
data lines: line list
rule total: lines -> sum lines.euro
rule price: (lines -> first).price"
            ))?;
            let plan = engine.plan("order")?;
            let total = |row| {
                let data = data! {"rates.rate":4,"lines":vec![row]};
                let answer = plan.evaluate("2026", "2026", data).unwrap();
                let shown = answer["price"].format().map(str::to_owned);
                (answer["total"].amount_in("eur"), shown)
            };
            assert_eq!(
                total(data! {"price":"4 usd"}),
                (Some((4 * usd).into()), Some("4 usd".to_owned()))
            );
            assert_eq!(
                total(data! {"price":"4 eur"}),
                (Some(4.into()), Some("4 eur".to_owned()))
            );
            assert_eq!(total(data! {}).0, omitted.map(Into::into));
        }
    }
    Ok(())
}

#[test]
fn the_alias_selects_shared_inputs_while_ordinary_imports_stay_local() -> Result<(), Error> {
    let mut engine = Engine::new();
    engine.load(
        "spec rates
data factor: number

spec line
uses global purchase: rates
uses global sale: rates
uses local_rate: rates
rule amount: purchase.factor + sale.factor + local_rate.factor

spec invoice
uses first_line: line
uses second_line: line -> with purchase.factor: 7
rule total: first_line.amount + second_line.amount",
    )?;
    let plan = engine.plan("invoice")?;
    let missing = plan.evaluate("2026", "2026", data! {})?;
    let paths = missing["total"]
        .violations()
        .into_iter()
        .map(|cause| cause.path)
        .collect::<Vec<_>>();
    assert_eq!(
        paths,
        [
            "purchase.factor",
            "sale.factor",
            "first_line.local_rate.factor",
            "second_line.local_rate.factor"
        ]
    );
    let answer = plan.evaluate("2026", "2026", data! {"purchase.factor":2,"sale.factor":3,"first_line.local_rate.factor":5,"second_line.local_rate.factor":11})?;
    assert_eq!(answer["total"], 31);
    Ok(())
}

#[test]
fn static_units_agree_across_local_and_global_aliases() -> Result<(), Error> {
    for import in [
        "uses second_set: lemma units",
        "uses global second_set: lemma units",
    ] {
        let mut engine = Engine::new();
        engine.load(&format!("spec parcel\nuses first_set: lemma units\n{import}\nrule weight: 1 first_set.kilogram + 2 second_set.kilogram"))?;
        let answer = engine.evaluate("parcel", "2026", "2026", data! {})?;
        assert_eq!(answer["weight"].format(), Some("3 first_set.mass.kilogram"));
    }
    Ok(())
}

#[test]
fn a_row_checks_its_inherited_minimum_through_a_shared_unit_wrapper() -> Result<(), Error> {
    for import in ["uses lemma units", "uses global lemma units"] {
        let mut engine = Engine::new();
        engine.load(&format!(
            "spec prices
{import}
data charge: measure
  -> unit eur: 1
  -> minimum 0 eur

spec line
uses global prices
data fee: prices.charge
rule amount: fee as eur as number

spec order
uses line
data entries: line list
rule total: entries -> sum amount"
        ))?;
        engine.validate().expect("validate shared unit wrapper");
        let plan = engine.plan("order")?;
        let valid = plan.evaluate("2026", "2026", data! {"entries":[{"fee":"3 eur"}]})?;
        assert_eq!(valid["total"], 3);
        let invalid = plan.evaluate("2026", "2026", data! {"entries":[{"fee":"-2 eur"}]})?;
        let causes = invalid["total"].violations();
        assert_eq!(causes.len(), 1);
        assert_eq!(causes[0].path, "entries.1.fee");
        assert_eq!(causes[0].requirement, lemma_engine::Requirement::Minimum);
    }
    Ok(())
}
