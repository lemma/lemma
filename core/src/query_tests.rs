//! Tests of the queries over the core graph (phase 2 of `plan-unified-graph-poc.md`).

use std::collections::BTreeSet;

use crate::rational::rational_new;

use super::check::check;
use super::eval::evaluate;
use super::query::{
    as_of, dependencies, implicits, interface, interface_diff, request_keys, segments, Port,
    PortDiff,
};
use super::term::{parse_date, Literal, Op, ProgramBuilder, Scale, Term, Type};
use super::tests::{
    globals_program, loan_program, number, part_program, payroll, provided, request,
    sealing_program, Globals,
};
use super::value::{Outcome, Value, VetoReason};

/// A date as the core places it under a request without a zone: in UTC.
fn utc(iso: &str) -> super::date::Date {
    parse_date(iso).in_zone(0)
}

fn names(list: &[&str]) -> Vec<String> {
    list.iter().map(|name| name.to_string()).collect()
}

#[test]
fn interface_is_the_function_type() {
    let (b, _) = payroll();
    let checked = check(b.finish()).expect("program checks");
    let employee = super::term::DefId(0);
    let interface = interface(&checked, employee);
    assert_eq!(
        interface.params,
        vec![Port {
            name: "salary".to_string(),
            ty: "measure(eur)".to_string(),
            has_default: false,
        }]
    );
    assert_eq!(
        interface.results,
        vec![Port {
            name: "bonus".to_string(),
            ty: "measure(eur)".to_string(),
            has_default: false,
        }]
    );
}

#[test]
fn interface_diff_between_two_versions() {
    let mut b = ProgramBuilder::new();
    let v2024 = b.def("pricing 2024");
    let twenty = b.number(20, 1);
    let base_2024 = b.param(v2024, "base_price", Type::Number, Some(twenty), vec![]);
    let quantity_2024 = b.param(v2024, "quantity", Type::Number, None, vec![]);
    let subtotal = b.result(v2024, "subtotal");
    let subtotal_body = b.op(Op::Mul, vec![base_2024, quantity_2024]);
    b.define(subtotal, subtotal_body);
    let total_2024 = b.result(v2024, "total");
    b.define(total_2024, subtotal);

    let v2025 = b.def("pricing 2025");
    let money = b.family(v2025);
    let eur = b.unit(money, "eur", Scale::Literal(rational_new(1, 1)));
    let twenty_five = b.measure(25, 1, money, eur, None);
    let base_2025 = b.param(
        v2025,
        "base_price",
        Type::Measure(money),
        Some(twenty_five),
        vec![],
    );
    let quantity_2025 = b.param(v2025, "quantity", Type::Number, None, vec![]);
    let no_discount = b.percent(0, 1);
    let discount = b.param(v2025, "discount", Type::Ratio, Some(no_discount), vec![]);
    let total_2025 = b.result(v2025, "total");
    let total_body = b.op(Op::Mul, vec![base_2025, quantity_2025]);
    b.define(total_2025, total_body);
    let after_discount = b.result(v2025, "total_after_discount");
    let reduction = b.op(Op::Mul, vec![total_2025, discount]);
    let after_body = b.op(Op::Sub, vec![total_2025, reduction]);
    b.define(after_discount, after_body);

    let checked = check(b.finish()).expect("program checks");
    let diff = interface_diff(&interface(&checked, v2024), &interface(&checked, v2025));
    assert_eq!(
        diff.params,
        PortDiff {
            added: names(&["discount"]),
            removed: vec![],
            changed: vec![(
                "base_price".to_string(),
                "number".to_string(),
                "measure(eur)".to_string()
            )],
        }
    );
    assert_eq!(
        diff.results,
        PortDiff {
            added: names(&["total_after_discount"]),
            removed: names(&["subtotal"]),
            changed: vec![(
                "total".to_string(),
                "number".to_string(),
                "measure(eur)".to_string()
            )],
        }
    );
}

#[test]
fn dependencies_reach_through_instances() {
    let (b, payroll) = payroll();
    let checked = check(b.finish()).expect("program checks");
    let found = dependencies(&checked, payroll, "total_bonus_eur");
    let expected: BTreeSet<String> = names(&["employee.bonus", "employee.salary", "payroll.staff"])
        .into_iter()
        .collect();
    assert_eq!(found, expected);
}

#[test]
fn implicit_sets_cancel_a_provided_global_unless_the_provider_reads_it() {
    let Globals {
        builder,
        rates,
        purchase,
        order,
        order_test,
        global_rates,
    } = globals_program();
    let checked = check(builder.finish()).expect("program checks");
    let sets = implicits(&checked);
    let global = BTreeSet::from([global_rates]);
    assert!(sets[rates.0].is_empty());
    assert_eq!(sets[purchase.0], global);
    assert_eq!(
        sets[order.0], global,
        "order reads the global through purchase"
    );
    assert_eq!(
        sets[order_test.0], global,
        "order_test provides the global, but its provider reads the outer margin"
    );
}

#[test]
fn request_keys_are_the_lifted_open_parameters() {
    let Globals {
        builder,
        order,
        order_test,
        ..
    } = globals_program();
    let checked = check(builder.finish()).expect("program checks");
    assert_eq!(
        request_keys(&checked, order),
        names(&["global.rates.margin", "global.rates.usd_per_eur"])
    );
    assert_eq!(
        request_keys(&checked, order_test),
        names(&["global.rates.margin", "global.rates.usd_per_eur"]),
        "the root binds the global; the provider reads its margin from there"
    );

    let (b, outer) = sealing_program();
    let checked = check(b.finish()).expect("program checks");
    assert_eq!(request_keys(&checked, outer), names(&["i.y", "j.x", "j.y"]));

    let (b, payroll) = payroll();
    let checked = check(b.finish()).expect("program checks");
    assert_eq!(
        request_keys(&checked, payroll),
        names(&["staff", "staff.*.salary"])
    );

    let (b, part) = part_program();
    let checked = check(b.finish()).expect("program checks");
    assert_eq!(
        request_keys(&checked, part),
        names(&["components", "components.**", "own_cost", "quantity"])
    );
}

#[test]
fn as_of_folds_time_into_the_version_that_applies() {
    let (b, loan) = loan_program();
    let checked = check(b.finish()).expect("program checks");
    let rate_body = |checked: &super::check::Checked| {
        let program = &checked.program;
        program.term(program.result_body(loan, 0)).clone()
    };

    let mid_2024 = as_of(&checked, &parse_date("2024-06-01")).expect("the folded program checks");
    assert_eq!(
        rate_body(&mid_2024),
        Term::Literal(Literal::Ratio(rational_new(3, 100)))
    );
    let mid_2023 = as_of(&checked, &parse_date("2023-06-01")).expect("the folded program checks");
    assert_eq!(
        rate_body(&mid_2023),
        Term::Veto(Some("no rate in force".to_string()))
    );
    assert_eq!(interface(&mid_2024, loan), interface(&checked, loan));

    for instant in [
        "2023-06-01",
        "2024-01-01",
        "2024-06-01",
        "2025-01-01",
        "2025-03-01",
    ] {
        let folded = as_of(&checked, &parse_date(instant)).expect("the folded program checks");
        let data = request(instant, vec![("principal", provided(number(1_000, 1)))]);
        let original: Vec<Outcome> = evaluate(&checked, loan, &data)
            .results
            .into_iter()
            .map(|result| result.outcome)
            .collect();
        let as_read: Vec<Outcome> = evaluate(&folded, loan, &data)
            .results
            .into_iter()
            .map(|result| result.outcome)
            .collect();
        assert_eq!(original, as_read, "at {instant}");
    }
}

#[test]
fn segments_split_a_period_where_a_version_boundary_falls() {
    let (b, loan) = loan_program();
    let checked = check(b.finish()).expect("program checks");
    let data = request(
        "2023-06-01",
        vec![("principal", provided(number(1_000, 1)))],
    );
    let found = segments(
        &checked,
        loan,
        &data,
        &parse_date("2023-06-01"),
        &parse_date("2026-01-01"),
    )
    .expect("the loan reads time only through comparisons");
    let bounds: Vec<(_, _)> = found
        .iter()
        .map(|segment| (segment.from.clone(), segment.to.clone()))
        .collect();
    assert_eq!(
        bounds,
        vec![
            (utc("2023-06-01"), utc("2024-01-01")),
            (utc("2024-01-01"), utc("2025-01-01")),
            (utc("2025-01-01"), utc("2026-01-01")),
        ]
    );
    let interest: Vec<Outcome> = found
        .iter()
        .map(|segment| segment.results[1].outcome.clone())
        .collect();
    assert_eq!(
        interest,
        vec![
            Outcome::Veto(VetoReason::User(Some("no rate in force".to_string()))),
            Outcome::Val(number(30, 1)),
            Outcome::Val(number(40, 1)),
        ]
    );
}

#[test]
fn segment_boundaries_come_from_data_and_respect_strictness() {
    let mut b = ProgramBuilder::new();
    let effective = b.effective();
    let contract = b.def("contract");
    let start = b.param(contract, "start", Type::Date, None, vec![]);
    let read_effective = b.implicit(effective);
    let started = b.result(contract, "started");
    let started_body = b.op(Op::Ge, vec![read_effective, start]);
    b.define(started, started_body);
    let after_start = b.result(contract, "after_start");
    let after_body = b.op(Op::Gt, vec![read_effective, start]);
    b.define(after_start, after_body);
    let checked = check(b.finish()).expect("program checks");
    let data = request(
        "2024-01-01",
        vec![("start", provided(Value::Date(parse_date("2024-03-15"))))],
    );
    let found = segments(
        &checked,
        contract,
        &data,
        &parse_date("2024-01-01"),
        &parse_date("2025-01-01"),
    )
    .expect("the contract reads time only through comparisons");
    assert_eq!(found.len(), 3);
    assert_eq!(found[0].to, utc("2024-03-15"));
    assert_eq!(
        found[1]
            .results
            .iter()
            .map(|r| r.outcome.clone())
            .collect::<Vec<_>>(),
        vec![
            Outcome::Val(Value::Bool(true)),
            Outcome::Val(Value::Bool(false))
        ],
        "at the start instant itself, now >= start holds and now > start does not"
    );
    assert_eq!(
        found[2]
            .results
            .iter()
            .map(|r| r.outcome.clone())
            .collect::<Vec<_>>(),
        vec![
            Outcome::Val(Value::Bool(true)),
            Outcome::Val(Value::Bool(true))
        ]
    );
}

/// Two comparisons with `?effective` read one instant written in two offsets. The
/// boundary is that instant once, in the least offset, whatever order evaluation
/// met the reads in (`AGENTS.md` rule 7).
#[test]
fn one_instant_in_two_offsets_is_one_boundary() {
    let mut b = ProgramBuilder::new();
    let effective = b.effective();
    let contract = b.def("contract");
    let read_effective = b.implicit(effective);
    let east = b.date("2024-03-15T01:00+01:00");
    let west = b.date("2024-03-14T19:00-05:00");
    let names = ["started_east", "started_west"];
    for (name, start) in names.iter().zip([east, west]) {
        let result = b.result(contract, name);
        let body = b.op(Op::Ge, vec![read_effective, start]);
        b.define(result, body);
    }
    let checked = check(b.finish()).expect("program checks");
    let data = request("2024-01-01", vec![]);
    for _ in 0..16 {
        let found = segments(
            &checked,
            contract,
            &data,
            &parse_date("2024-01-01"),
            &parse_date("2025-01-01"),
        )
        .expect("the contract reads time only through comparisons");
        assert_eq!(found.len(), 2);
        assert_eq!(found[0].to, parse_date("2024-03-14T19:00-05:00"));
    }
}

#[test]
fn time_handed_on_as_a_value_has_no_finite_segments() {
    let mut b = ProgramBuilder::new();
    let effective = b.effective();
    let clock = b.def("clock");
    let current = b.result(clock, "current");
    let read_effective = b.implicit(effective);
    b.define(current, read_effective);
    let checked = check(b.finish()).expect("program checks");
    let result = segments(
        &checked,
        clock,
        &request("2024-01-01", vec![]),
        &parse_date("2024-01-01"),
        &parse_date("2025-01-01"),
    );
    assert!(result.is_err());
}

#[test]
fn segments_vary_the_version_instant_and_keep_now() {
    let mut b = ProgramBuilder::new();
    let now = b.now();
    let effective = b.effective();
    let tariff = b.def("tariff");
    let rate = b.result(tariff, "rate");
    let read_effective = b.implicit(effective);
    let from_2025 = b.date("2025-01-01");
    let since_2025 = b.op(Op::Ge, vec![read_effective, from_2025]);
    let three = b.percent(3, 1);
    let four = b.percent(4, 1);
    let rate_body = b.choose(three, vec![(since_2025, four)]);
    b.define(rate, rate_body);
    let today = b.result(tariff, "today");
    let read_now = b.implicit(now);
    b.define(today, read_now);
    let checked = check(b.finish()).expect("program checks");
    let found = segments(
        &checked,
        tariff,
        &request("2026-03-01", vec![]),
        &parse_date("2024-01-01"),
        &parse_date("2026-01-01"),
    )
    .expect("now is read as a value, but it does not vary over the period");
    assert_eq!(found.len(), 2);
    for segment in &found {
        assert_eq!(
            segment.results[1].outcome,
            Outcome::Val(Value::Date(parse_date("2026-03-01").in_zone(0))),
            "now keeps the request's date in every segment"
        );
    }
    assert_eq!(
        found[0].results[0].outcome,
        Outcome::Val(Value::Ratio(rational_new(3, 100)))
    );
    assert_eq!(
        found[1].results[0].outcome,
        Outcome::Val(Value::Ratio(rational_new(4, 100)))
    );
}
