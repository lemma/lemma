use super::*;

#[test]
fn nested_keyed_rows_share_the_outer_binding_but_keep_their_own_amounts() {
    let source = "spec payment
data code: number
data amount: number
data levy: number
rule net: amount - levy
spec employee
data rate: number
uses wage: payment -> with levy: rate
data payments: wage list -> key code -> add wage, wage
rule charge: (payments -> find 20).net
spec annual_return
data deduction: number
uses template: employee -> with rate: deduction
data staff: template list -> add template, template
rule original: template.charge
rule total: staff -> sum charge";
    let p = load_saved(
        &artifact(source)
            .expect("nested payroll")
            .into_bytes()
            .expect("save"),
    );
    let staff = Segment::Member("staff".into());
    let total = label(&p, "total");
    let original = label(&p, "original");
    let deduction = [Segment::Member("deduction".into())];
    for outer in [true, false] {
        for inner in [true, false] {
            for complete in [true, false] {
                let mut input = Input::default();
                if outer {
                    input.supply(
                        p.key(std::slice::from_ref(&staff)).expect("staff"),
                        ReqVal::Rows(2),
                    );
                }
                input.supply(
                    p.key(&deduction).expect("deduction"),
                    ReqVal::Num(from_i64(3)),
                );
                let mut missing = Vec::new();
                for i in [0, 1, 2] {
                    let mut path = if i == 0 {
                        vec![Segment::Application("template".into())]
                    } else {
                        vec![staff.clone(), Segment::Position(i)]
                    };
                    if i != 0 {
                        path.push(Segment::Member("rate".into()));
                        assert!(p.key(&path).is_none());
                        path.pop();
                    }
                    path.push(Segment::Member("payments".into()));
                    if inner {
                        input.supply(p.key(&path).expect("payments"), ReqVal::Rows(1));
                    }
                    let codes: &[i64] = if inner { &[20] } else { &[10, 20] };
                    for (position, &code) in codes.iter().enumerate() {
                        path.push(Segment::Position(position + 1));
                        path.push(Segment::Member("code".into()));
                        input.supply(p.key(&path).expect("code"), ReqVal::Num(from_i64(code)));
                        path.pop();
                        path.push(Segment::Member("amount".into()));
                        if i == 2 && code == 20 && !complete {
                            missing = path.clone();
                        } else {
                            input.supply(
                                p.key(&path).expect("amount"),
                                ReqVal::Num(from_i64(100 * i as i64 + code)),
                            );
                        }
                        path.pop();
                        path.push(Segment::Member("levy".into()));
                        assert!(p.key(&path).is_none());
                        path.pop();
                        path.pop();
                    }
                }
                let mut a = p.evaluate(input).expect("intake");
                assert_eq!(integer(&a, original), 17);
                if complete {
                    assert_eq!(integer(&a, total), 334);
                    let (_, known) = a.query(total).unwrap().expect("deduction demand");
                    assert!(known.spells(&p.key(&deduction).expect("deduction")));
                } else {
                    let violations = a.violations(total).unwrap().expect("missing amount");
                    assert_eq!(violations.len(), 1);
                    assert_eq!(violations[0].path, missing);
                    let (needed, _) = a.query(total).unwrap().expect("amount demand");
                    assert!(needed.spells(&a.key(&missing).expect("amount")));
                }
            }
        }
    }
}

#[test]
fn nested_selected_list_uses_each_employees_own_date_and_the_shared_levy() {
    let source = "spec payment 2023
data code: number
data levy: number
data amount: number
rule net: amount - levy
spec payment 2025
data amount: number
data code: number
data levy: number
rule net: amount - 2 * levy
spec employee
data rate: number
data filed: date
uses wage: payment -> effective filed -> with levy: rate
data payments: wage list -> key code -> add wage
rule charge: (payments -> find 20).net
rule regular: wage.net
spec annual_return
uses template: employee -> with rate: 3
data staff: template list -> add template, template
rule total: staff -> sum charge
rule original: staff -> sum regular";
    let p = load_saved(
        &artifact(source)
            .expect("nested payroll")
            .into_bytes()
            .expect("save"),
    );
    let staff = Segment::Member("staff".into());
    for replace in [true, false] {
        let mut input = Input::default();
        if replace {
            input.supply(
                p.key(std::slice::from_ref(&staff)).expect("staff"),
                ReqVal::Rows(2),
            );
        }
        for (i, year) in [(1, 2024), (2, 2026)] {
            let path = [staff.clone(), Segment::Position(i)];
            let key = |suffix: &[Segment]| p.key(&[path.as_slice(), suffix].concat());
            input.supply_instant(
                key(&[Segment::Member("filed".into())]).expect("filing date"),
                date(year, 1),
            );
            let payments = Segment::Member("payments".into());
            if replace {
                input.supply(
                    key(std::slice::from_ref(&payments)).expect("payments"),
                    ReqVal::Rows(1),
                );
            }
            for (name, amount) in [("code", 20), ("amount", 100 * i)] {
                input.supply(
                    key(&[
                        payments.clone(),
                        Segment::Position(1),
                        Segment::Member(name.into()),
                    ])
                    .expect("payment"),
                    ReqVal::Num(from_i64(amount as i64)),
                );
            }
            assert!(key(&[
                payments,
                Segment::Position(1),
                Segment::Member("levy".into())
            ])
            .is_none());
            input.supply(
                key(&[
                    Segment::Application("wage".into()),
                    Segment::Member("amount".into()),
                ])
                .expect("original wage"),
                ReqVal::Num(from_i64(50)),
            );
        }
        let a = p.evaluate(input).expect("intake");
        assert_eq!(integer(&a, label(&p, "total")), 291);
        assert_eq!(integer(&a, label(&p, "original")), 91);
    }
}

#[test]
fn selectable_rows_accept_a_renamed_input_when_a_rule_keeps_the_public_name() {
    let source = "spec payment 2023
data code: number
data amount: number
spec payment 2025
data code: number
data income: number
rule amount: income
spec annual_return
data filed: date
uses wage: payment -> effective filed
data payments: wage list -> key code -> add wage
rule charge: (payments -> find 20).amount";
    let p = load_saved(
        &artifact(source)
            .expect("renamed input")
            .into_bytes()
            .expect("save"),
    );
    let path = |name: &str| {
        [
            Segment::Member("payments".into()),
            Segment::Position(1),
            Segment::Member(name.into()),
        ]
    };
    for (year, amount) in [(2024, 40), (2026, 75)] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("filed".into())])
                .expect("filing date"),
            date(year, 1),
        );
        for (name, n) in [("code", 20), ("amount", 40), ("income", 75)] {
            input.supply(
                p.key(&path(name)).expect("declared input"),
                ReqVal::Num(from_i64(n)),
            );
        }
        let mut answer = p.evaluate(input).expect("intake");
        let charge = label(&p, "charge");
        assert_eq!(integer(&answer, charge), amount);
        let (_, known) = answer.query(charge).unwrap().expect("selected payment");
        for (name, selected) in [("amount", year == 2024), ("income", year == 2026)] {
            assert_eq!(
                known.spells(&answer.key(&path(name)).expect("declared input")),
                selected
            );
        }
    }
    let missing = source.replace("rule amount: income", "rule gross: income");
    let Err(Error::Source(issue)) = artifact(&missing) else {
        panic!("missing amount in one reachable version")
    };
    let at = issue.source.unwrap();
    let message = issue.message;
    assert!(message.contains("has no property 'amount'"));
    assert!(missing[at.start..at.end].contains("amount"));
}

#[test]
fn keyed_templates_cannot_share_the_lookup_field() {
    let source = "spec payment
data code: number
data amount: number
spec annual_return
uses wage: payment -> with code: 20
data payments: wage list -> key code -> add wage
rule charge: (payments -> find 20).amount";
    assert!(
        matches!(artifact(source),Err(Error::Source(issue)) if issue.source.as_ref().is_some_and(|at| source[at.start..at.end].contains("code: 20")) && issue.message.contains("cannot bind a key field"))
    );
}

#[test]
fn template_pins_keep_their_copies_on_one_schedule_throughout_history() {
    for pin in ["2026-02-01", "-> effective filed"] {
        let source = format!(
            "spec tariff
rule amount: 10
spec tariff 2026-07-01
rule amount: 20
spec annual_return
data filed: date -> default 2026-02-01
uses band: tariff {pin}
data rates: band list -> add band, band
rule charge: rates -> sum amount"
        );
        let start = date(2026, 1);
        let end = date(2027, 1);
        let history = compile_history(
            "return.lemma",
            &source,
            History {
                selection: Selection {
                    book: None,
                    name: "annual_return",
                    instant: start,
                },
                end,
                rule: "charge",
                shared: &[],
                consumer: None,
            },
            &ResourceLimits::representation(),
        )
        .expect("pinned rates");
        let p = load_saved(&history.into_bytes().expect("save history"));
        let mut answer = p.evaluate(Input::default()).expect("pinned rate list");
        assert_eq!(periods(&p, &mut answer), vec![(start, end, 20)]);
    }
}

#[test]
fn configured_child_binding_reads_a_rule_combining_shared_and_local_data() {
    let source = "spec payment
data amount: number
data levy: number
rule net: amount - levy
spec employee
data rate: number
data hours: number
rule deduction: rate * hours
uses wage: payment -> with levy: deduction
data payments: wage list -> add wage
rule charge: payments -> sum net
spec annual_return
uses template: employee -> with rate: 3
data staff: template list -> add template, template
rule total: staff -> sum charge
rule original: template.charge";
    let p = load_saved(
        &artifact(source)
            .expect("nested payroll")
            .into_bytes()
            .expect("save"),
    );
    let staff = Segment::Member("staff".into());
    for replace in [true, false] {
        let mut input = Input::default();
        if replace {
            input.supply(
                p.key(std::slice::from_ref(&staff)).expect("staff"),
                ReqVal::Rows(2),
            );
        }
        for (i, hours) in [(0, 6), (1, 3), (2, 8)] {
            let mut path = if i == 0 {
                vec![Segment::Application("template".into())]
            } else {
                vec![staff.clone(), Segment::Position(i)]
            };
            path.push(Segment::Member("hours".into()));
            input.supply(p.key(&path).expect("hours"), ReqVal::Num(from_i64(hours)));
            path.pop();
            path.push(Segment::Member("payments".into()));
            if replace {
                input.supply(p.key(&path).expect("payments"), ReqVal::Rows(1));
            }
            path.extend([Segment::Position(1), Segment::Member("amount".into())]);
            input.supply(p.key(&path).expect("amount"), ReqVal::Num(from_i64(100)));
        }
        let a = p.evaluate(input).expect("intake");
        assert_eq!(integer(&a, label(&p, "total")), 167);
        assert_eq!(integer(&a, label(&p, "original")), 82);
    }
}

const SELECTED_PAYROLL: &str = "spec contract
data hours: number -> default 8
data rate: number
rule wage: rate * hours
spec employee 2023
data code: number
uses agreement: contract
data bonus: number -> default 5
rule net: agreement.wage + bonus
spec employee 2025
uses agreement: contract
data bonus: number -> default 5
data code: number
rule net: agreement.wage + 2 * bonus
spec annual_return
data filed: date
uses template: employee -> effective filed -> with agreement.rate: 10
data staff: template list -> key code -> add template, template
rule original: template.net
rule total: staff -> sum net
rule first_charge: (staff -> find 10).net";

#[test]
fn selectable_templates_keep_nested_fields_and_defaults_independent() {
    let p = load_saved(
        &artifact(SELECTED_PAYROLL)
            .expect("contract payroll")
            .into_bytes()
            .expect("save"),
    );
    let staff = Segment::Member("staff".into());
    for (year, bonus) in [(2024, 5), (2026, 10)] {
        for replace in [true, false] {
            let mut input = Input::default();
            input.supply_instant(
                p.key(&[Segment::Member("filed".into())])
                    .expect("filing date"),
                date(year, 1),
            );
            if replace {
                input.supply(
                    p.key(std::slice::from_ref(&staff)).expect("staff"),
                    ReqVal::Rows(2),
                );
            }
            for i in [1, 2] {
                let mut path = vec![
                    staff.clone(),
                    Segment::Position(i),
                    Segment::Member("code".into()),
                ];
                input.supply(
                    p.key(&path).expect("code"),
                    ReqVal::Num(from_i64(i as i64 * 10)),
                );
                path.pop();
                path.extend([
                    Segment::Application("agreement".into()),
                    Segment::Member("rate".into()),
                ]);
                assert!(p.key(&path).is_none());
                if i == 1 {
                    path[3] = Segment::Member("hours".into());
                    input.supply(
                        p.key(&path).expect("individual hours"),
                        ReqVal::Num(from_i64(4)),
                    );
                }
            }
            let a = p.evaluate(input).expect("staff request");
            assert_eq!(integer(&a, label(&p, "total")), 120 + 2 * bonus);
            assert_eq!(integer(&a, label(&p, "original")), 80 + bonus);
            assert_eq!(integer(&a, label(&p, "first_charge")), 40 + bonus);
        }
    }
}

#[test]
fn selectable_templates_keep_the_default_of_each_version() {
    let source = SELECTED_PAYROLL.replacen(
        "data bonus: number -> default 5",
        "data bonus: number -> default 7",
        1,
    );
    let p = load_saved(
        &artifact(&source)
            .expect("bonus schedules")
            .into_bytes()
            .expect("save"),
    );
    for (year, expected) in [(2024, 87), (2026, 90)] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("filed".into())]).expect("filed"),
            date(year, 1),
        );
        for i in [1, 2] {
            let path = |name: &str| {
                [
                    Segment::Member("staff".into()),
                    Segment::Position(i),
                    Segment::Member(name.into()),
                ]
            };
            input.supply(
                p.key(&path("code")).expect("code"),
                ReqVal::Num(from_i64(10 * i as i64)),
            );
            if i == 2 {
                input.supply(
                    p.key(&path("bonus")).expect("bonus"),
                    ReqVal::Num(from_i64(20)),
                );
            }
        }
        let a = p.evaluate(input).expect("staff request");
        assert_eq!(integer(&a, label(&p, "first_charge")), expected);
        assert_eq!(
            integer(&a, label(&p, "total")),
            expected + if year == 2024 { 100 } else { 120 }
        );
    }
}

#[test]
fn selectable_rows_report_the_missing_leaf_below_the_individual_contract() {
    let source = SELECTED_PAYROLL.replace(" -> default 8", "");
    let p = load_saved(
        &artifact(&source)
            .expect("contract payroll")
            .into_bytes()
            .expect("save"),
    );
    let staff = Segment::Member("staff".into());
    let path = |i| {
        [
            staff.clone(),
            Segment::Position(i),
            Segment::Application("agreement".into()),
            Segment::Member("hours".into()),
        ]
    };
    let total = label(&p, "total");
    for replace in [true, false] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("filed".into())])
                .expect("filing date"),
            date(2026, 1),
        );
        if replace {
            input.supply(
                p.key(std::slice::from_ref(&staff)).expect("staff"),
                ReqVal::Rows(2),
            );
        }
        for i in [1, 2] {
            input.supply(
                p.key(&[
                    staff.clone(),
                    Segment::Position(i),
                    Segment::Member("code".into()),
                ])
                .expect("code"),
                ReqVal::Num(from_i64(i as i64 * 10)),
            );
        }
        input.supply(p.key(&path(1)).expect("hours"), ReqVal::Num(from_i64(3)));
        let mut a = p.evaluate(input).expect("intake");
        let violations = a.violations(total).unwrap().expect("missing hours");
        assert_eq!(violations.len(), 1);
        assert_eq!(violations[0].path, path(2));
        let (needed, known) = a.query(total).unwrap().expect("staff inputs");
        assert!(needed.spells(&a.key(&path(2)).expect("missing hours")));
        assert!(known.spells(&a.key(&path(1)).expect("known hours")));
    }
}

#[test]
fn computed_child_binding_checks_the_local_constraint() {
    let source = "spec payment
data levy: number -> minimum 10
spec employee
data rate: number
data hours: number -> default 2
rule deduction: rate * hours
uses wage: payment -> with levy: deduction
rule charge: wage.levy
spec annual_return
uses template: employee -> with rate: 3
data staff: template list -> add template
rule total: staff -> sum charge";
    let p = load_saved(
        &artifact(source)
            .expect("payroll")
            .into_bytes()
            .expect("save"),
    );
    let mut a = p.evaluate(Input::default()).expect("intake");
    let total = label(&p, "total");
    let violations = a.violations(total).unwrap().expect("minimum levy");
    assert_eq!(violations.len(), 1);
    assert_eq!(
        violations[0].path,
        [
            Segment::Member("staff".into()),
            Segment::Position(1),
            Segment::Application("wage".into()),
            Segment::Member("levy".into())
        ]
    );
    let wage = violations[0].path[..3].to_vec();
    let trace = a.trace(total).unwrap().expect("levy trace");
    assert!(trace.iter().any(|step| trace.instance(step) == wage
        && step.identity.name == "payment"
        && step.origins.iter().any(|o| o.declaration == "levy")));
    let Some(Outcome::Violation(v)) = a.outcome(total) else {
        panic!("expected the minimum levy")
    };
    let &[src] = a.heap().sources_of(v) else {
        panic!("one minimum")
    };
    assert!(matches!(
        a.heap().cells[src],
        Cell::Source(_, Req::Stated(crate::runtime::goal::MINIMUM, _))
    ));
}

#[test]
fn selectable_template_can_supply_two_lists_with_different_keys() {
    let source = "spec tariff 2023
data code: number
data region: number
rule premium: code + region
spec tariff 2025
data region: number
data code: number
rule premium: code * region
spec annual_return
data filed: date
uses band: tariff -> effective filed
data local: band list -> key code -> add code: 10, region: 2
data national: band list -> key region -> add code: 20, region: 3
rule total: (local -> find 10).premium + (national -> find 3).premium";
    let p = load_saved(
        &artifact(source)
            .expect("tariff indexes")
            .into_bytes()
            .expect("save"),
    );
    for (year, total) in [(2024, 35), (2026, 80)] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("filed".into())])
                .expect("filing date"),
            date(year, 1),
        );
        assert_eq!(
            integer(&p.evaluate(input).expect("intake"), label(&p, "total")),
            total
        );
    }
}

#[test]
fn first_covered_selection_clips_only_the_uncovered_prefix() {
    let source = "spec tariff 2026-03-01
rule rate: 10%
spec tariff 2026-07-01
rule rate: 20%
spec annual_return
uses tariff
rule rate: tariff.rate";
    let (program, parsed) =
        parse("tariffs.lemma", source, &ResourceLimits::representation()).expect("parse tariffs");
    let catalog = resolve::user_catalog(parsed, source, &program, None).expect("tariff catalog");
    for (name, start, expected) in [
        ("Tariff", 1, 3),
        ("tariff", 3, 3),
        ("tariff", 5, 5),
        ("tariff", 8, 8),
        ("annual_return", 1, 1),
    ] {
        let root = Selection {
            book: None,
            name,
            instant: date(2026, start),
        };
        assert_eq!(
            resolve::first_covered(&catalog, &program, root).expect("covered root"),
            date(2026, expected)
        );
    }
}

#[test]
fn selectable_nested_constraint_uses_the_selected_version_and_row_path() {
    let source = SELECTED_PAYROLL.replace(
        "spec employee 2023",
        "spec contract 2025
data rate: number
data hours: number -> minimum 6 -> default 8
rule wage: rate * hours
spec employee 2023",
    );
    let p = load_saved(
        &artifact(&source)
            .expect("contract payroll")
            .into_bytes()
            .expect("save"),
    );
    let staff = Segment::Member("staff".into());
    let path = [
        staff.clone(),
        Segment::Position(2),
        Segment::Application("agreement".into()),
        Segment::Member("hours".into()),
    ];
    let total = label(&p, "total");
    for year in [2024, 2026] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("filed".into())])
                .expect("filing date"),
            date(year, 1),
        );
        for i in [1, 2] {
            input.supply(
                p.key(&[
                    staff.clone(),
                    Segment::Position(i),
                    Segment::Member("code".into()),
                ])
                .expect("code"),
                ReqVal::Num(from_i64(i as i64 * 10)),
            );
        }
        input.supply(p.key(&path).expect("hours"), ReqVal::Num(from_i64(3)));
        let mut a = p.evaluate(input).expect("intake");
        let trace = a.trace(total).unwrap().expect("contract trace");
        assert!(trace.iter().any(|step| trace.instance(step) == path[..3]
            && step.identity.name == "contract"
            && step.origins.iter().any(|o| o.declaration == "hours")));
        if year == 2024 {
            assert_eq!(integer(&a, total), 120);
        } else {
            let violations = a.violations(total).unwrap().expect("minimum hours");
            assert_eq!(violations.len(), 1);
            assert_eq!(violations[0].path, path);
            assert!(matches!(
                violations[0].requirement,
                Req::Stated(crate::runtime::goal::MINIMUM, _)
            ));
        }
    }
}

#[test]
fn configured_employee_selects_a_contract_from_a_shared_date_and_local_deduction() {
    let source = "spec contract 2023
data amount: number
data levy: number
rule net: amount - levy
spec contract 2025
data levy: number
data amount: number
rule net: amount - 2 * levy
spec employee
data filed: date
data hours: number
rule deduction: 3 * hours
uses wage: contract -> effective filed -> with levy: deduction
rule charge: wage.net
spec annual_return
data year_end: date
uses template: employee -> with filed: year_end
data staff: template list -> add template, template
rule total: staff -> sum charge";
    let p = load_saved(&artifact(source).expect("staff").into_bytes().expect("save"));
    let staff = Segment::Member("staff".into());
    for (year, total) in [(2024, 191), (2026, 182)] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("year_end".into())])
                .expect("filing date"),
            date(year, 1),
        );
        for i in [1, 2] {
            let mut path = vec![
                staff.clone(),
                Segment::Position(i),
                Segment::Member("hours".into()),
            ];
            input.supply(
                p.key(&path).expect("hours"),
                ReqVal::Num(from_i64(i as i64)),
            );
            path.pop();
            path.extend([
                Segment::Application("wage".into()),
                Segment::Member("amount".into()),
            ]);
            input.supply(p.key(&path).expect("amount"), ReqVal::Num(from_i64(100)));
            path[3] = Segment::Member("levy".into());
            assert!(p.key(&path).is_none());
        }
        let a = p.evaluate(input).expect("intake");
        assert_eq!(integer(&a, label(&p, "total")), total);
    }
}

#[test]
fn nested_sums_read_their_enclosing_employee() {
    let source = "spec payment
data amount: number
spec employee
uses payment
data rate: number
data payments: payment list -> add amount: 10 -> add amount: 20
spec annual_return
uses employee
data staff: employee list -> add rate: 2 -> add rate: 3
rule total: staff -> sum (payments -> sum (amount * staff.rate))
rule amounts: staff -> sum (payments -> sum amount)";
    let p = load_saved(
        &artifact(source)
            .expect("nested sums")
            .into_bytes()
            .expect("save"),
    );
    let a = p.evaluate(Input::default()).expect("payroll");
    assert_eq!(integer(&a, label(&p, "total")), 150);
    assert_eq!(integer(&a, label(&p, "amounts")), 60);
}

#[test]
fn nested_value_filters_compare_each_payment_with_its_own_employees_threshold() {
    let source = "spec employee
data threshold: number
data payments: number list -> add 10, 20, 30
spec annual_return
uses employee
data staff: employee list -> add threshold: 20 -> add threshold: 30
rule total: staff -> sum (payments -> where >= threshold -> sum)
rule approved: staff -> where (payments -> any > threshold) -> count";
    let p = load_saved(
        &artifact(source)
            .expect("nested value filters")
            .into_bytes()
            .expect("save"),
    );
    let a = p.evaluate(Input::default()).expect("payroll");
    assert_eq!(integer(&a, label(&p, "total")), 80);
    assert_eq!(integer(&a, label(&p, "approved")), 1);
}

#[test]
fn nested_shadowed_fields_need_their_list_qualifier() {
    let source = "spec payment
data amount: number
spec employee
uses payment
data amount: number
data payments: payment list -> add amount: 10 -> add amount: 20
spec annual_return
uses employee
data staff: employee list -> add amount: 2 -> add amount: 3
rule total: staff -> sum (payments -> sum (payments.amount * staff.amount))";
    let p = load_saved(
        &artifact(source)
            .expect("qualified amounts")
            .into_bytes()
            .expect("save"),
    );
    assert_eq!(
        integer(
            &p.evaluate(Input::default()).expect("payroll"),
            label(&p, "total")
        ),
        150
    );
    let ambiguous = source.replace("payments.amount", "amount");
    let Err(Error::Source(issue)) = artifact(&ambiguous) else {
        panic!("expected ambiguous amount")
    };
    let at = issue.source.unwrap();
    let message = issue.message;
    assert_eq!(message, "qualify ambiguous row field amount");
    assert_eq!(&ambiguous[at.start..at.end], "amount");
}

#[test]
fn nested_keyed_lookup_uses_the_outer_code() {
    let source = "spec payment
data code: number
data amount: number
spec employee
uses payment
data selected: number
data payments: payment list -> key code -> add code: 10, amount: 100 -> add code: 20, amount: 200
spec annual_return
uses employee
data staff: employee list -> add selected: 10 -> add selected: 20
rule total: staff -> sum ((payments -> find selected).amount)";
    let p = load_saved(
        &artifact(source)
            .expect("employee lookups")
            .into_bytes()
            .expect("save"),
    );
    let a = p.evaluate(Input::default()).expect("payroll");
    assert_eq!(integer(&a, label(&p, "total")), 300);
}

#[test]
fn nested_aggregations_read_two_enclosing_rows() {
    let source = "spec purchase
data price: number
spec delivery
uses purchase
data quantity: number
data purchases: purchase list -> add price: 4 -> add price: 6
spec contract
uses delivery
data rate: number
data deliveries: delivery list -> add quantity: 2 -> add quantity: 5
spec annual_return
uses contract
data agreements: contract list -> add rate: 3 -> add rate: 4
rule total: agreements -> sum (deliveries -> sum (purchases -> sum (price * quantity * rate)))";
    let p = load_saved(
        &artifact(source)
            .expect("purchase groups")
            .into_bytes()
            .expect("save"),
    );
    let mut a = p.evaluate(Input::default()).expect("agreements");
    assert_eq!(integer(&a, label(&p, "total")), 490);
    use Segment::{Member, Position};
    let mut path = vec![
        Member("agreements".into()),
        Position(2),
        Member("deliveries".into()),
        Position(1),
        Member("purchases".into()),
        Position(2),
        Member("price".into()),
    ];
    let Some(Outcome::Val(id)) = a.outcome_at(&path).unwrap() else {
        panic!("purchase price")
    };
    assert_eq!(
        small_integer(&num_of(a.heap(), id).expect("price")),
        Some(6)
    );
    for position in [0, 3, usize::MAX] {
        path[5] = Position(position);
        assert!(a.outcome_at(&path).unwrap().is_none());
    }
    assert!(a.outcome_at(&[]).unwrap().is_none());
    assert!(a.outcome_at(&[Position(1)]).unwrap().is_none());
    assert!(a
        .outcome_at(&[Member("total".into()), Position(1)])
        .unwrap()
        .is_none());
    assert!(a
        .outcome_at(&[
            Member("agreements".into()),
            Position(1),
            Member("missing".into())
        ])
        .unwrap()
        .is_none());
}

#[test]
fn nested_sums_only_demand_the_rate_of_an_employee_with_payments() {
    let source = "spec payment
data amount: number
spec employee
uses payment
data rate: number
data payments: payment list -> add amount: 20
spec annual_return
uses employee
data staff: employee list
rule total: staff -> sum (staff.payments -> sum (amount * rate))";
    let p = load_saved(
        &artifact(source)
            .expect("nested payroll")
            .into_bytes()
            .expect("save"),
    );
    let staff = Segment::Member("staff".into());
    let total = label(&p, "total");
    let field = |i, name: &str| {
        vec![
            staff.clone(),
            Segment::Position(i),
            Segment::Member(name.into()),
        ]
    };
    let mut amount = field(2, "payments");
    amount.extend([Segment::Position(1), Segment::Member("amount".into())]);
    for complete in [true, false] {
        let mut input = Input::default();
        input.supply(
            p.key(std::slice::from_ref(&staff)).expect("staff"),
            ReqVal::Rows(2),
        );
        for (i, count) in [(1, 0), (2, 1)] {
            input.supply(
                p.key(&field(i, "payments")).expect("payments"),
                ReqVal::Rows(count),
            );
        }
        if complete {
            input.supply(p.key(&amount).expect("amount"), ReqVal::Num(from_i64(15)));
            input.supply(
                p.key(&field(2, "rate")).expect("second rate"),
                ReqVal::Num(from_i64(4)),
            );
        }
        let mut a = p.evaluate(input).expect("intake");
        if complete {
            assert_eq!(integer(&a, total), 60);
        } else {
            let paths: Vec<_> = a
                .violations(total)
                .unwrap()
                .expect("payroll requirements")
                .into_iter()
                .map(|s| s.path)
                .collect();
            assert_eq!(paths, [amount.clone(), field(2, "rate")]);
            let (needed, _) = a.query(total).unwrap().expect("payroll demand");
            for path in paths {
                assert!(
                    a.keys(&path).iter().any(|key| needed.spells(key)),
                    "{path:?}"
                );
            }
            let unused = a.keys(&field(1, "rate"));
            assert!(!unused.is_empty());
            assert!(unused.iter().all(|key| !needed.spells(key)));
        }
    }
}

#[test]
fn selectable_rows_distinguish_written_request_and_missing_values_from_defaults() {
    let source = "spec tariff 2023
data charge: number -> default 40
spec tariff 2025
data charge: number
spec annual_return
data filed: date
uses band: tariff -> effective filed
data rates: band list -> add charge: 10 -> add band
rule total: rates -> sum charge";
    let p = load_saved(
        &artifact(source)
            .expect("charge schedules")
            .into_bytes()
            .expect("save"),
    );
    let rates = Segment::Member("rates".into());
    let path = |i| {
        [
            rates.clone(),
            Segment::Position(i),
            Segment::Member("charge".into()),
        ]
    };
    let total = label(&p, "total");
    for year in [2024, 2026] {
        for replace in [true, false] {
            let mut input = Input::default();
            input.supply_instant(
                p.key(&[Segment::Member("filed".into())]).expect("filed"),
                date(year, 1),
            );
            if replace {
                input.supply(
                    p.key(std::slice::from_ref(&rates)).expect("rates"),
                    ReqVal::Rows(2),
                );
                input.supply(p.key(&path(1)).expect("charge"), ReqVal::Num(from_i64(15)));
            }
            let a = p.evaluate(input).expect("tariffs");
            if year == 2024 {
                assert_eq!(integer(&a, total), if replace { 55 } else { 50 });
            } else {
                let v = a.violations(total).unwrap().expect("missing charge");
                assert_eq!(v.len(), 1);
                assert_eq!(v[0].path, path(2));
            }
        }
    }
}

#[test]
fn selectable_row_can_add_an_import_with_its_own_inputs() {
    let source = "spec agreement
data rate: number
data hours: number
rule premium: rate * hours
spec employee 2023
data wage: number
rule net: wage
spec employee 2025
data wage: number
uses agreement -> with rate: 3
rule net: wage - agreement.premium
spec annual_return
data filed: date
uses template: employee -> effective filed
data staff: template list -> add template
rule total: staff -> sum net";
    let p = load_saved(
        &artifact(source)
            .expect("employee agreement")
            .into_bytes()
            .expect("save"),
    );
    let staff = Segment::Member("staff".into());
    let path = |field: &str| {
        [
            staff.clone(),
            Segment::Position(1),
            Segment::Application("agreement".into()),
            Segment::Member(field.into()),
        ]
    };
    let total = label(&p, "total");
    assert!(p.key(&path("rate")).is_none());
    for (year, complete) in [(2024, false), (2026, false), (2026, true)] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("filed".into())])
                .expect("filing date"),
            date(year, 1),
        );
        input.supply(
            p.key(&[
                staff.clone(),
                Segment::Position(1),
                Segment::Member("wage".into()),
            ])
            .expect("wage"),
            ReqVal::Num(from_i64(100)),
        );
        if complete {
            input.supply(
                p.key(&path("hours")).expect("hours"),
                ReqVal::Num(from_i64(5)),
            );
        }
        let a = p.evaluate(input).expect("intake");
        if year == 2024 {
            assert_eq!(integer(&a, total), 100);
        } else if complete {
            assert_eq!(integer(&a, total), 85);
        } else {
            let missing = a.violations(total).unwrap().expect("missing hours");
            assert_eq!(missing.len(), 1);
            assert_eq!(missing[0].path, path("hours"));
        }
    }
}

#[test]
fn selectable_nested_defaults_are_checked_by_the_selected_contract() {
    let source = SELECTED_PAYROLL.replace(
        "spec employee 2023",
        "spec contract 2025
data hours: number -> minimum 6 -> default 4
data rate: number
rule wage: rate * hours
spec employee 2023",
    );
    let Err(Error::Source(issue)) = artifact(&source) else {
        panic!("invalid literal default")
    };
    let at = issue.source.unwrap();
    let message = issue.message;
    assert!(message.contains("literal fallback violates"));
    assert!(source[at.start..at.end].contains("hours: number -> minimum 6"));
    let source = source.replace("minimum 6 -> default 4", "minimum 6 -> default 6");
    let p = load_saved(
        &artifact(&source)
            .expect("contract defaults")
            .into_bytes()
            .expect("save"),
    );
    let staff = Segment::Member("staff".into());
    let path = |i| {
        [
            staff.clone(),
            Segment::Position(i),
            Segment::Application("agreement".into()),
            Segment::Member("hours".into()),
        ]
    };
    let total = label(&p, "total");
    for (year, complete) in [(2024, false), (2026, false), (2026, true)] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("filed".into())])
                .expect("filing date"),
            date(year, 1),
        );
        for i in [1, 2] {
            input.supply(
                p.key(&[
                    staff.clone(),
                    Segment::Position(i),
                    Segment::Member("code".into()),
                ])
                .expect("code"),
                ReqVal::Num(from_i64(i as i64 * 10)),
            );
            if i == 1 {
                input.supply(p.key(&path(i)).expect("hours"), ReqVal::Num(from_i64(7)));
            } else if year == 2026 && !complete {
                input.supply(p.key(&path(i)).expect("hours"), ReqVal::Num(from_i64(4)));
            }
        }
        let a = p.evaluate(input).expect("intake");
        if year == 2024 {
            assert_eq!(integer(&a, total), 160);
        } else if complete {
            assert_eq!(integer(&a, total), 150);
        } else {
            let violations = a.violations(total).unwrap().expect("minimum");
            assert_eq!(violations.len(), 1);
            assert_eq!(violations[0].path, path(2));
            assert!(matches!(
                violations[0].requirement,
                Req::Stated(crate::runtime::goal::MINIMUM, _)
            ));
        }
    }
}

#[test]
fn selectable_rows_keep_defaults_in_their_own_measure_instance() {
    let source = "spec tariff 2023
data exchange: number
data money: measure
  -> unit eur: 1
  -> unit usd: exchange
data price: money -> default 10 usd
rule cost: price as eur as number
spec tariff 2025
data exchange: number
data money: measure
  -> unit eur: 1
  -> unit usd: exchange
data price: money -> default 20 usd
rule cost: price as eur as number
spec annual_return
data filed: date
uses band: tariff -> effective filed
data rates: band list -> add band, band
rule total: rates -> sum cost";
    let p = load_saved(
        &artifact(source)
            .expect("exchange prices")
            .into_bytes()
            .expect("save"),
    );
    let rates = Segment::Member("rates".into());
    for (year, total) in [(2024, 50), (2026, 100)] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("filed".into())])
                .expect("filing date"),
            date(year, 1),
        );
        for i in [1, 2] {
            input.supply(
                p.key(&[
                    rates.clone(),
                    Segment::Position(i),
                    Segment::Member("exchange".into()),
                ])
                .expect("rate"),
                ReqVal::Num(from_i64(i as i64 + 1)),
            );
        }
        let a = p.evaluate(input).expect("intake");
        assert_eq!(integer(&a, label(&p, "total")), total);
    }
}

#[test]
fn self_list_rejects_written_rows_at_the_member() {
    let source = "spec annual_return
data cost: number
data components: annual_return list -> add cost: 50";
    let Err(Error::Source(issue)) = artifact(source) else {
        panic!("written rows would reproduce the same list")
    };
    let at = issue.source.unwrap();
    let message = issue.message;
    assert!(message.contains("components"), "{at:?} {message}");
    assert!(source[at.start..at.end].contains("components"));
}

#[test]
fn self_list_rows_default_to_empty_at_each_depth() {
    let source = "spec annual_return
data cost: number
data components: annual_return list
rule subtotal: components -> sum components.cost
rule grandchildren: components -> sum components.subtotal";
    let p = load_saved(
        &artifact(source)
            .expect("component tree")
            .into_bytes()
            .expect("save"),
    );
    let rows = Segment::Member("components".into());
    let cost = Segment::Member("cost".into());
    let mut input = Input::default();
    input.supply(
        p.key(std::slice::from_ref(&rows)).expect("components"),
        ReqVal::Rows(2),
    );
    for n in 1..=2 {
        input.supply(
            p.key(&[rows.clone(), Segment::Position(n), cost.clone()])
                .expect("cost"),
            ReqVal::Num(from_i64(n as i64)),
        );
    }
    input.supply(
        p.key(&[rows.clone(), Segment::Position(1), rows.clone()])
            .expect("subcomponents"),
        ReqVal::Rows(1),
    );
    let path = [
        rows.clone(),
        Segment::Position(1),
        rows,
        Segment::Position(1),
        cost,
    ];
    input.supply(
        p.key(&path).expect("component cost"),
        ReqVal::Num(from_i64(40)),
    );
    let mut a = p.evaluate(input).expect("intake");
    assert_eq!(integer(&a, label(&p, "subtotal")), 3);
    assert_eq!(integer(&a, label(&p, "grandchildren")), 40);
    let (_, known) = a
        .query(label(&p, "grandchildren"))
        .unwrap()
        .expect("demand");
    assert!(known.spells(&p.key(&path).expect("cost")));
}

#[test]
fn self_list_total_recurses_through_every_requested_row() {
    let source = "spec annual_return
data cost: number
data components: annual_return list
rule total: cost + (components -> sum components.total)";
    let p = load_saved(
        &artifact(source)
            .expect("component tree")
            .into_bytes()
            .expect("save"),
    );
    let rows = Segment::Member("components".into());
    let cost = Segment::Member("cost".into());
    let mut input = Input::default();
    let mut path = vec![];
    for charge in [20, 10, 5] {
        path.push(cost.clone());
        input.supply(p.key(&path).expect("cost"), ReqVal::Num(from_i64(charge)));
        path.pop();
        if charge != 5 {
            path.push(rows.clone());
            input.supply(p.key(&path).expect("components"), ReqVal::Rows(1));
            path.push(Segment::Position(1));
        }
    }
    let mut a = p.evaluate(input).expect("intake");
    assert_eq!(integer(&a, label(&p, "total")), 35);
    let (_, known) = a.query(label(&p, "total")).unwrap().expect("demand");
    path.push(cost);
    assert!(known.spells(&p.key(&path).expect("cost")));
}

#[test]
fn self_list_predicate_and_conditional_respect_leaf_rules() {
    let source = "spec annual_return
data cost: number
data components: annual_return list
rule total: cost unless (components -> count) > 0 then components -> sum components.total
rule costly: (cost > 100) or (components -> any components.costly)
rule surcharge: 0 unless costly then 5";
    let p = load_saved(
        &artifact(source)
            .expect("component tree")
            .into_bytes()
            .expect("save"),
    );
    let rows = Segment::Member("components".into());
    let cost = Segment::Member("cost".into());
    let mut input = Input::default();
    input.supply(
        p.key(std::slice::from_ref(&cost)).expect("base cost"),
        ReqVal::Num(from_i64(0)),
    );
    input.supply(
        p.key(std::slice::from_ref(&rows)).expect("components"),
        ReqVal::Rows(2),
    );
    for (n, charge) in [(1, 120), (2, 30)] {
        input.supply(
            p.key(&[rows.clone(), Segment::Position(n), cost.clone()])
                .expect("cost"),
            ReqVal::Num(from_i64(charge)),
        );
    }
    let a = p.evaluate(input).expect("intake");
    assert_eq!(integer(&a, label(&p, "total")), 150);
    assert_eq!(integer(&a, label(&p, "surcharge")), 5);
}

#[test]
fn self_list_recursion_requires_an_inferable_result_type() {
    let source = "spec annual_return
data components: annual_return list
rule total: components -> sum components.total";
    let Err(Error::Source(issue)) = artifact(source) else {
        panic!("no independent result type")
    };
    let at = issue.source.unwrap();
    let message = issue.message;
    assert!(
        message == "Cannot determine the data type of this recursive property.",
        "{at:?} {message}"
    );
}

#[test]
fn keyed_self_list_checks_siblings_and_preserves_numbered_peers() {
    let source = "spec annual_return
data code: number
data cost: number
data components: annual_return list -> key code
data adjustments: annual_return list
rule total: cost + (components -> sum components.total)
rule selected: (components -> find 20).cost
rule previous: (components -> find 10).cost
rule first_adjustment: (adjustments -> find 1).cost";
    let a = artifact(source).expect("component tree");
    assert_eq!(
        a.program.definitions[a.program.root]
            .members
            .iter()
            .filter(|m| matches!(
                a.program.exprs.nodes[m.expr],
                crate::runtime::ir::program::Node::Index(_)
            ))
            .count(),
        1
    );
    let p = load_saved(&a.into_bytes().expect("save"));
    let rows = Segment::Member("components".into());
    let others = Segment::Member("adjustments".into());
    let cost = Segment::Member("cost".into());
    let code = Segment::Member("code".into());
    for duplicate in [false, true] {
        let mut input = Input::default();
        input.supply(
            p.key(std::slice::from_ref(&cost)).expect("base cost"),
            ReqVal::Num(from_i64(3)),
        );
        input.supply(
            p.key(std::slice::from_ref(&rows)).expect("components"),
            ReqVal::Rows(2),
        );
        input.supply(
            p.key(std::slice::from_ref(&others)).expect("adjustments"),
            ReqVal::Rows(1),
        );
        input.supply(
            p.key(&[others.clone(), Segment::Position(1), cost.clone()])
                .expect("amount"),
            ReqVal::Num(from_i64(8)),
        );
        for (n, charge) in [(1, 120), (2, 30)] {
            input.supply(
                p.key(&[rows.clone(), Segment::Position(n), cost.clone()])
                    .expect("cost"),
                ReqVal::Num(from_i64(charge)),
            );
            let id = if duplicate || n == 2 { 20 } else { 10 };
            input.supply(
                p.key(&[rows.clone(), Segment::Position(n), code.clone()])
                    .expect("code"),
                ReqVal::Num(from_i64(id)),
            );
        }
        let a = p.evaluate(input).expect("intake");
        assert_eq!(integer(&a, label(&p, "first_adjustment")), 8);
        if duplicate {
            for name in ["total", "selected"] {
                let failures = a.violations(label(&p, name)).unwrap().expect("duplicate");
                assert_eq!(failures.len(), 1);
                assert_eq!(failures[0].path, std::slice::from_ref(&rows));
                assert!(matches!(
                    failures[0].requirement,
                    Req::Stated(crate::runtime::goal::DUPLICATE_KEY, _)
                ));
            }
        } else {
            assert_eq!(integer(&a, label(&p, "total")), 153);
            assert_eq!(integer(&a, label(&p, "selected")), 30);
            assert_eq!(integer(&a, label(&p, "previous")), 120);
        }
    }
}

#[test]
fn projected_self_list_can_be_read_outside_its_definition() {
    let source = "spec component
data cost: number
data components: component list
rule expenses: components -> where components.cost > 10
spec annual_return
uses invoice: component
rule total: invoice.components -> sum cost
rule expenses: invoice.expenses -> sum cost";
    let p = load_saved(
        &artifact(source)
            .expect("component tree")
            .into_bytes()
            .expect("save"),
    );
    let rows = Segment::Member("components".into());
    let invoice = Segment::Application("invoice".into());
    let mut input = Input::default();
    input.supply(
        p.key(&[invoice.clone(), rows.clone()]).expect("components"),
        ReqVal::Rows(2),
    );
    for (n, charge) in [(1, 120), (2, 5)] {
        input.supply(
            p.key(&[
                invoice.clone(),
                rows.clone(),
                Segment::Position(n),
                Segment::Member("cost".into()),
            ])
            .expect("cost"),
            ReqVal::Num(from_i64(charge)),
        );
    }
    let a = p.evaluate(input).expect("intake");
    assert_eq!(integer(&a, label(&p, "total")), 125);
    assert_eq!(integer(&a, label(&p, "expenses")), 120);
}

#[test]
fn configured_self_list_keeps_child_inputs_independent_of_the_outer_binding() {
    let source = "spec component
data cost: number
data components: component list
rule total: cost + (components -> sum components.total)
spec annual_return
data fee: number
uses entry: component -> with cost: fee
data invoices: entry list -> add entry
rule total: invoices -> sum invoices.total";
    let p = load_saved(
        &artifact(source)
            .expect("component tree")
            .into_bytes()
            .expect("save"),
    );
    let invoices = Segment::Member("invoices".into());
    let rows = Segment::Member("components".into());
    let cost = Segment::Member("cost".into());
    for request in [false, true] {
        let mut input = Input::default();
        input.supply(
            p.key(&[Segment::Member("fee".into())]).expect("fee"),
            ReqVal::Num(from_i64(15)),
        );
        if request {
            input.supply(
                p.key(std::slice::from_ref(&invoices)).expect("invoices"),
                ReqVal::Rows(1),
            );
        }
        let mut path = vec![invoices.clone(), Segment::Position(1), cost.clone()];
        assert!(p.key(&path).is_none());
        path.pop();
        for charge in [20, 10] {
            path.push(rows.clone());
            input.supply(p.key(&path).expect("components"), ReqVal::Rows(1));
            path.push(Segment::Position(1));
            path.push(cost.clone());
            input.supply(p.key(&path).expect("cost"), ReqVal::Num(from_i64(charge)));
            path.pop();
        }
        let a = p.evaluate(input).expect("intake");
        assert_eq!(integer(&a, label(&p, "total")), 45);
    }
}

#[test]
fn self_list_mutual_recursion_keeps_the_missing_leaf_path() {
    let source = "spec annual_return
data cost: number
data components: annual_return list
rule total: cost + children
rule children: components -> sum components.total";
    let p = load_saved(
        &artifact(source)
            .expect("component tree")
            .into_bytes()
            .expect("save"),
    );
    let total = label(&p, "total");
    let rows = Segment::Member("components".into());
    let cost = Segment::Member("cost".into());
    let mut path = vec![];
    let mut input = Input::default();
    for charge in [20, 10] {
        path.push(cost.clone());
        input.supply(p.key(&path).expect("cost"), ReqVal::Num(from_i64(charge)));
        path.pop();
        path.push(rows.clone());
        input.supply(p.key(&path).expect("components"), ReqVal::Rows(1));
        path.push(Segment::Position(1));
    }
    let mut a = p.evaluate(input).expect("intake");
    let trace = a.trace(total).unwrap().expect("cost trace");
    assert!(trace
        .iter()
        .any(|step| trace.instance(step) == path
            && step.origins.iter().any(|o| o.declaration == "cost")));
    path.push(cost);
    let failures = a.violations(total).unwrap().expect("leaf");
    assert_eq!(failures.len(), 1);
    assert_eq!(failures[0].path, path);
    assert!(matches!(failures[0].requirement, Req::Present));
    let (needed, _) = a.query(total).unwrap().expect("demand");
    assert!(needed.spells(&p.key(&path).expect("cost")));
}

#[test]
fn self_list_does_not_authorize_an_ordinary_member_cycle() {
    let source = "spec annual_return
data components: annual_return list
rule total: cost + (components -> sum components.total)
rule cost: total + 1";
    let Err(Error::Cycle(sites)) = artifact(source) else {
        panic!("same-instance cycle through cost")
    };
    assert!(sites.len() >= 2);
    assert!(sites
        .iter()
        .all(|s| s.start < s.end && s.end <= source.len()));
}

#[test]
fn selectable_nested_value_lists_distinguish_omission_empty_and_supplied_per_row() {
    let source = "spec tariff 2023
data fees: number list -> add 3, 5
rule charge: fees -> sum
spec tariff 2025
data fees: number list -> add 20, 10
rule charge: fees -> sum
spec annual_return
data filed: date
uses band: tariff -> effective filed
data rates: band list -> add band, band, band
rule total: rates -> sum charge";
    let p = load_saved(
        &artifact(source)
            .expect("fee lists")
            .into_bytes()
            .expect("save"),
    );
    let rates = Segment::Member("rates".into());
    let fees = |n| {
        [
            rates.clone(),
            Segment::Position(n),
            Segment::Member("fees".into()),
        ]
    };
    let total = label(&p, "total");
    for (year, expected) in [(2024, 23), (2026, 45)] {
        for replace in [true, false] {
            let mut input = Input::default();
            input
                .values
                .extend([ReqVal::Num(from_i64(7)), ReqVal::Num(from_i64(8))]);
            input.supply_instant(
                p.key(&[Segment::Member("filed".into())])
                    .expect("filing date"),
                date(year, 1),
            );
            if replace {
                input.supply(
                    p.key(std::slice::from_ref(&rates)).expect("rates"),
                    ReqVal::Rows(3),
                );
            }
            input.supply(p.key(&fees(1)).expect("fees"), ReqVal::List(vec![0, 1]));
            input.supply(p.key(&fees(2)).expect("fees"), ReqVal::List(vec![]));
            let mut a = p.evaluate(input).expect("intake");
            assert_eq!(integer(&a, total), expected);
            let (_, known) = a.query(total).unwrap().expect("fees demand");
            for n in [1, 2] {
                assert!(known.spells(&a.key(&fees(n)).expect("fees")));
            }
        }
    }
}

#[test]
fn selectable_nested_request_rows_preserve_each_childs_demand_path() {
    let source = "spec payment
data amount: number
spec tariff 2023
uses payment
data payments: payment list
rule charge: payments -> sum amount
spec tariff 2025
uses payment
data payments: payment list
rule charge: (payments -> sum amount) * 2
spec annual_return
data filed: date
uses band: tariff -> effective filed
data rates: band list -> add band, band
rule total: rates -> sum charge";
    let p = load_saved(
        &artifact(source)
            .expect("payment rows")
            .into_bytes()
            .expect("save"),
    );
    let rates = Segment::Member("rates".into());
    let total = label(&p, "total");
    for (year, expected) in [(2024, 30), (2026, 60)] {
        for replace in [true, false] {
            for complete in [true, false] {
                let mut input = Input::default();
                input.supply_instant(
                    p.key(&[Segment::Member("filed".into())])
                        .expect("filing date"),
                    date(year, 1),
                );
                if replace {
                    input.supply(
                        p.key(std::slice::from_ref(&rates)).expect("rates"),
                        ReqVal::Rows(2),
                    );
                }
                let mut costs = Vec::new();
                for n in [1, 2] {
                    let mut path = vec![
                        rates.clone(),
                        Segment::Position(n),
                        Segment::Member("payments".into()),
                    ];
                    input.supply(p.key(&path).expect("payments"), ReqVal::Rows(1));
                    path.extend([Segment::Position(1), Segment::Member("amount".into())]);
                    if n == 1 || complete {
                        input.supply(
                            p.key(&path).expect("amount"),
                            ReqVal::Num(from_i64(n as i64 * 10)),
                        );
                    }
                    costs.push(path);
                }
                let mut a = p.evaluate(input).expect("intake");
                if complete {
                    assert_eq!(integer(&a, total), expected);
                } else {
                    let missing = a.violations(total).unwrap().expect("amount");
                    assert_eq!(missing.len(), 1);
                    assert_eq!(missing[0].path, costs[1]);
                }
                let (needed, known) = a.query(total).unwrap().expect("demand");
                assert!(known.spells(&a.key(&costs[0]).expect("cost")));
                assert_eq!(needed.spells(&a.key(&costs[1]).expect("cost")), !complete);
            }
        }
    }
}

#[test]
fn selectable_nested_keyed_children_report_the_selected_versions_constraint() {
    let source = "spec payment 2023
data code: number
data amount: number -> default 12
spec payment 2025
data amount: number -> minimum 10 -> default 15
data code: number
spec tariff 2023
uses payment
data payments: payment list -> key code
rule charge: (payments -> find 7).amount
spec annual_return
data filed: date
uses band: tariff -> effective filed
data rates: band list -> add band
rule total: rates -> sum charge";
    let p = load_saved(
        &artifact(source)
            .expect("keyed payments")
            .into_bytes()
            .expect("save"),
    );
    let rates = Segment::Member("rates".into());
    let payments = vec![
        rates.clone(),
        Segment::Position(1),
        Segment::Member("payments".into()),
    ];
    let total = label(&p, "total");
    let field = |n, name: &str| {
        let mut path = payments.clone();
        path.extend([Segment::Position(n), Segment::Member(name.into())]);
        path
    };
    for year in [2024, 2026] {
        for replace in [true, false] {
            for omitted in [true, false] {
                let mut input = Input::default();
                input.supply_instant(
                    p.key(&[Segment::Member("filed".into())])
                        .expect("filing date"),
                    date(year, 1),
                );
                if replace {
                    input.supply(
                        p.key(std::slice::from_ref(&rates)).expect("rates"),
                        ReqVal::Rows(1),
                    );
                }
                input.supply(p.key(&payments).expect("payments"), ReqVal::Rows(2));
                for (n, code) in [(1, 3), (2, 7)] {
                    input.supply(
                        p.key(&field(n, "code")).expect("code"),
                        ReqVal::Num(from_i64(code)),
                    );
                    if n == 1 || !omitted {
                        input.supply(
                            p.key(&field(n, "amount")).expect("amount"),
                            ReqVal::Num(from_i64(5)),
                        );
                    }
                }
                let mut a = p.evaluate(input).expect("intake");
                if omitted {
                    assert_eq!(integer(&a, total), if year == 2024 { 12 } else { 15 });
                } else if year == 2024 {
                    assert_eq!(integer(&a, total), 5);
                } else {
                    let errors = a.violations(total).unwrap().expect("minimum");
                    assert_eq!(errors.len(), 1);
                    assert!(matches!(
                        errors[0].requirement,
                        Req::Stated(crate::runtime::goal::MINIMUM, _)
                    ));
                    assert_eq!(errors[0].path, field(2, "amount"));
                    let trace = a.trace(total).unwrap().expect("amount trace");
                    assert!(trace
                        .iter()
                        .any(|step| trace.instance(step) == field(2, "amount")[..4]
                            && step.identity.name == "payment"
                            && step.origins.iter().any(|o| o.declaration == "amount")));
                }
                let (_, known) = a.query(total).unwrap().expect("demand");
                assert!(!known.spells(&a.key(&field(1, "amount")).expect("other amount")));
            }
        }
    }
}

#[test]
fn selectable_nested_written_rows_keep_open_amounts_and_preserve_explicit_codes() {
    let source = "spec payment 2023
data code: number -> default 3
data amount: number
spec payment 2025
data code: number -> default 5
data amount: number
spec contract
uses payment
data payments: payment list -> key code -> add code: 7
rule charge: (payments -> find 7).amount
spec tariff 2023
uses contract
rule charge: contract.charge
spec annual_return
data filed: date
uses band: tariff -> effective filed
data rates: band list -> add band, band
rule total: rates -> sum charge";
    let p = load_saved(
        &artifact(source)
            .expect("contract payments")
            .into_bytes()
            .expect("save"),
    );
    let rates = Segment::Member("rates".into());
    let total = label(&p, "total");
    for year in [2024, 2026] {
        for replace in [true, false] {
            let mut input = Input::default();
            input.supply_instant(
                p.key(&[Segment::Member("filed".into())])
                    .expect("filing date"),
                date(year, 1),
            );
            if replace {
                input.supply(
                    p.key(std::slice::from_ref(&rates)).expect("rates"),
                    ReqVal::Rows(2),
                );
            }
            for n in [1, 2] {
                let mut path = vec![
                    rates.clone(),
                    Segment::Position(n),
                    Segment::Application("contract".into()),
                    Segment::Member("payments".into()),
                ];
                if n == 1 {
                    input.supply(p.key(&path).expect("payments"), ReqVal::Rows(1));
                }
                path.push(Segment::Position(1));
                if n == 1 {
                    path.push(Segment::Member("code".into()));
                    input.supply(p.key(&path).expect("code"), ReqVal::Num(from_i64(7)));
                    path.pop();
                }
                path.push(Segment::Member("amount".into()));
                input.supply(
                    p.key(&path).expect("amount"),
                    ReqVal::Num(from_i64(n as i64 * 10)),
                );
            }
            let a = p.evaluate(input).expect("intake");
            assert_eq!(integer(&a, total), 30);
        }
    }
}

#[test]
fn selectable_nested_configured_children_read_their_own_parents_rate() {
    let source = "spec payment
data amount: number
data levy: number
rule net: amount - levy
spec tariff 2023
data rate: number
uses wage: payment -> with levy: rate
data payments: wage list -> add wage
rule charge: payments -> sum net
spec tariff 2025
data rate: number
rule doubled: rate * 2
uses wage: payment -> with levy: doubled
data payments: wage list -> add wage
rule charge: payments -> sum net
spec annual_return
data filed: date
uses band: tariff -> effective filed
data rates: band list -> add band, band
rule total: rates -> sum charge";
    let p = load_saved(
        &artifact(source)
            .expect("configured payments")
            .into_bytes()
            .expect("save"),
    );
    let rates = Segment::Member("rates".into());
    let total = label(&p, "total");
    for (year, expected) in [(2024, 27), (2026, 24)] {
        for replace in [true, false] {
            let mut input = Input::default();
            input.supply_instant(
                p.key(&[Segment::Member("filed".into())])
                    .expect("filing date"),
                date(year, 1),
            );
            if replace {
                input.supply(
                    p.key(std::slice::from_ref(&rates)).expect("rates"),
                    ReqVal::Rows(2),
                );
            }
            for n in [1, 2] {
                let mut path = vec![
                    rates.clone(),
                    Segment::Position(n),
                    Segment::Member("rate".into()),
                ];
                input.supply(p.key(&path).expect("rate"), ReqVal::Num(from_i64(n as i64)));
                path.pop();
                path.push(Segment::Member("payments".into()));
                if n == 1 {
                    input.supply(p.key(&path).expect("payments"), ReqVal::Rows(1));
                }
                path.push(Segment::Position(1));
                path.push(Segment::Member("levy".into()));
                assert!(p.key(&path).is_none());
                path.pop();
                path.push(Segment::Member("amount".into()));
                input.supply(
                    p.key(&path).expect("amount"),
                    ReqVal::Num(from_i64(n as i64 * 10)),
                );
            }
            let a = p.evaluate(input).expect("intake");
            assert_eq!(integer(&a, total), expected);
        }
    }
}

#[test]
fn selectable_nested_input_rejects_incompatible_list_types() {
    let source = "spec tariff 2023
data fees: number list
rule charge: fees -> count
spec tariff 2025
data fees: text list
rule charge: fees -> count
spec annual_return
data filed: date
uses band: tariff -> effective filed
data rates: band list
rule total: rates -> sum charge";
    let Err(Error::Source(issue)) = artifact(source) else {
        panic!("one caller key cannot supply two element types")
    };
    let at = issue.source.unwrap();
    let message = issue.message;
    assert!(
        message.contains("The supplied list has an incompatible data type."),
        "{at:?} {message}"
    );
}

#[test]
fn selectable_nested_child_fallbacks_must_agree_on_open_row_positions() {
    let source = "spec payment
data amount: number
data code: number
spec tariff 2023
uses payment
data payments: payment list -> add code: 5
rule charge: payments -> sum amount
spec tariff 2025
uses payment
data payments: payment list -> add code: 5 -> add code: 10
rule charge: payments -> sum amount
spec annual_return
data filed: date
uses band: tariff -> effective filed
data rates: band list
rule total: rates -> sum charge";
    let Err(Error::Source(issue)) = artifact(source) else {
        panic!("the open positions cannot share a fallback")
    };
    let at = issue.source.unwrap();
    let message = issue.message;
    assert!(message.contains("payments"), "{at:?} {message}");
    assert!(source[at.start..at.end].contains("code: 10"));
}

#[test]
fn selectable_nested_list_added_by_a_later_version_cannot_replace_an_import() {
    let source = "spec payment
data amount: number
spec tariff 2023
rule charge: 0
spec tariff 2024
uses payments: payment
rule charge: payments.amount
spec tariff 2025
uses payment
data payments: payment list
rule charge: payments -> sum amount
spec annual_return
data filed: date
uses band: tariff -> effective filed
data rates: band list
rule total: rates -> sum charge";
    let Err(Error::Source(issue)) = artifact(source) else {
        panic!("one caller key cannot be a list and an instance")
    };
    let at = issue.source.unwrap();
    let message = issue.message;
    assert!(message.contains("payments"), "{at:?} {message}");
    assert!(source[at.start..at.end].contains("payments: payment list"));
}
