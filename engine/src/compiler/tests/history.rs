use super::*;

const STAFF: &str = "spec allowance
rule amount: 10
spec allowance 2026-07-01
rule amount: 20
spec employee
data active: boolean
data eligible: boolean
uses allowance
rule premium: 0 unless eligible then allowance.amount
rule qualifies: active or premium > 0
rule exempt: active and premium > 0
spec annual_return
uses employee
data staff: employee list
rule payroll: staff -> where active -> sum premium
rule opening: (staff -> first).premium
rule closing: (staff -> last).premium
rule positive: staff -> where(active and premium > 0) -> count
rule some: 0 unless staff -> any qualifies then 1
rule every: 0 unless staff -> all exempt then 1";

fn payroll(source: &str, rule: &str) -> ExecutionPlan {
    let a = compile_history(
        "payroll.lemma",
        source,
        History {
            selection: Selection {
                repository: None,
                name: "annual_return",
                instant: date(2026, 1),
            },
            end: date(2027, 1),
            rule,
            shared: &[],
            consumer: None,
        },
        &ResourceLimits::representation(),
    )
    .expect("payroll");
    let saved = a.into_bytes().expect("save payroll");
    ExecutionPlan::from_bytes(&saved, saved.len()).expect("reload payroll")
}

fn field(month: u32, pos: usize, name: &str) -> Vec<Segment> {
    vec![
        Segment::Application(format!("annual_return@{}", date(2026, month))),
        Segment::Member("staff".into()),
        Segment::Position(pos),
        Segment::Member(name.into()),
    ]
}

fn employees(p: &ExecutionPlan, rows: &[(bool, Option<bool>)]) -> Input {
    let mut input = Input::default();
    for month in [1, 7] {
        input.supply(
            p.key(&field(month, 1, "active")[..2]).expect("staff"),
            ReqVal::Rows(rows.len()),
        );
        for (i, &(active, eligible)) in rows.iter().enumerate() {
            for (name, value) in [("active", Some(active)), ("eligible", eligible)] {
                if let Some(flag) = value {
                    input.supply(
                        p.key(&field(month, i + 1, name)).expect("employee"),
                        ReqVal::Bool(flag),
                    );
                }
            }
        }
    }
    input
}

#[test]
fn filters_and_direct_reads_keep_the_selected_employee() {
    for (rule, selected, amount) in [
        ("payroll", 1, 10),
        ("positive", 1, 1),
        ("opening", 1, 10),
        ("closing", 2, 10),
    ] {
        let p = payroll(STAFF, rule);
        for eligible in [false, true] {
            let mut rows = [(true, None), (false, None)];
            rows[selected - 1].1 = Some(eligible);
            let mut a = p.evaluate(employees(&p, &rows)).expect("staff");
            let want = if eligible {
                vec![
                    (date(2026, 1), date(2026, 7), amount),
                    (
                        date(2026, 7),
                        date(2027, 1),
                        if rule == "positive" { 1 } else { 20 },
                    ),
                ]
            } else {
                vec![(date(2026, 1), date(2027, 1), 0)]
            };
            assert_eq!(periods(&p, &mut a), want, "{rule}");
            let reads = a
                .explain(label(&p, "total"))
                .unwrap()
                .expect("payroll reads");
            let heap = a.heap();
            let consulted = reads.iter().any(|e| {
                let path = path_segments(
                    heap,
                    instance_path(heap, frame_instance(heap, e.place.frame)),
                );
                p.caller_path(&path)
                    .expect("source")
                    .contains(&Segment::Application("allowance".into()))
            });
            assert_eq!(consulted, eligible, "{rule}");
        }
    }
}

#[test]
fn quantifiers_stop_after_the_deciding_employee() {
    for (rule, deciding, result) in [("some", true, 1), ("every", false, 0)] {
        let p = payroll(STAFF, rule);
        for flag in [None, Some(true)] {
            let input = employees(&p, &[(deciding, None), (!deciding, flag)]);
            let mut a = p.evaluate(input).expect("staff");
            assert_eq!(
                periods(&p, &mut a),
                vec![(date(2026, 1), date(2027, 1), result)]
            );
        }
        let mut a = p
            .evaluate(employees(&p, &[(!deciding, Some(true))]))
            .expect("single employee");
        assert_eq!(
            periods(&p, &mut a),
            vec![
                (date(2026, 1), date(2026, 7), 1),
                (date(2026, 7), date(2027, 1), 1)
            ]
        );
        let mut empty = p.evaluate(employees(&p, &[])).expect("no employees");
        assert_eq!(
            periods(&p, &mut empty),
            vec![(date(2026, 1), date(2027, 1), 1 - result)]
        );
    }
}

#[test]
fn written_row_bindings_follow_only_selected_rows_and_never_request_replacements() {
    let source = "spec allowance
rule amount: 10
spec allowance 2026-07-01
rule amount: 20
spec employee
data active: boolean
data premium: number
spec annual_return
uses employee
uses allowance
data staff: employee list
  -> add active: false, premium: allowance.amount
  -> add active: true, premium: 30
rule payroll: staff -> where active -> sum premium
rule opening: (staff -> first).premium";
    let configured = source
        .replace(
            "data premium: number",
            "data premium: number\ndata rate: number",
        )
        .replace(
            "data staff: employee list",
            "uses enrolled: employee -> with rate: 1\ndata staff: enrolled list",
        );
    for plan in [source, &configured] {
        let p = payroll(plan, "payroll");
        let mut a = p.evaluate(Input::default()).expect("selected rows");
        assert_eq!(
            periods(&p, &mut a),
            vec![(date(2026, 1), date(2027, 1), 30)]
        );
        let p = payroll(plan, "opening");
        let mut a = p.evaluate(Input::default()).expect("first employee");
        assert_eq!(
            periods(&p, &mut a),
            vec![
                (date(2026, 1), date(2026, 7), 10),
                (date(2026, 7), date(2027, 1), 20)
            ]
        );
        let mut input = employees(&p, &[(true, None)]);
        input.supply(
            p.key(&field(1, 1, "premium")).expect("premium"),
            ReqVal::Num(from_i64(40)),
        );
        let mut a = p.evaluate(input).expect("replacement employee");
        assert_eq!(
            periods(&p, &mut a),
            vec![(date(2026, 1), date(2027, 1), 40)]
        );
    }
}

#[test]
fn a_bound_schedule_uses_the_callers_guard_only_for_selected_rows() {
    let source = "spec allowance
rule amount: 10
spec allowance 2026-07-01
rule amount: 20
spec employee
data active: boolean
data eligible: boolean
data premium: number
rule payable: 0 unless eligible then premium
spec annual_return
data holiday: boolean
uses allowance
rule extra: 0 unless holiday then allowance.amount
uses enrolled: employee -> with premium: extra
data staff: enrolled list
rule payroll: staff -> where active -> sum payable";
    let p = payroll(source, "payroll");
    for (eligible, holiday) in [(false, None), (true, Some(false)), (true, Some(true))] {
        let mut input = employees(&p, &[(false, None), (true, Some(eligible))]);
        if let Some(flag) = holiday {
            for month in [1, 7] {
                let key = [
                    field(month, 1, "active")[0].clone(),
                    Segment::Member("holiday".into()),
                ];
                input.supply(p.key(&key).expect("holiday"), ReqVal::Bool(flag));
            }
        }
        let mut a = p.evaluate(input).expect("payroll");
        if holiday == Some(true) {
            assert_eq!(
                periods(&p, &mut a),
                vec![
                    (date(2026, 1), date(2026, 7), 10),
                    (date(2026, 7), date(2027, 1), 20)
                ]
            );
        } else {
            assert_eq!(periods(&p, &mut a), vec![(date(2026, 1), date(2027, 1), 0)]);
        }
    }
}

#[test]
fn only_missing_eligibility_of_a_selected_row_prevents_discovery() {
    let p = payroll(STAFF, "payroll");
    let mut a = p
        .evaluate(employees(&p, &[(false, None), (true, None)]))
        .expect("staff");
    for name in ["total", "periods"] {
        let l = label(&p, name);
        assert!(matches!(a.outcome(l), Some(Outcome::Violation(_))));
        let (needed, _) = a.query(l).unwrap().expect("unknown eligibility");
        assert!(needed.spells(&p.key(&field(1, 2, "eligible")).expect("selected")));
        assert!(!needed.spells(&p.key(&field(1, 1, "eligible")).expect("filtered")));
    }
}

#[test]
fn counting_rows_does_not_force_their_dynamic_pin() {
    let source = "spec filing
rule filed: 2023-02-01
spec filing 2026-07-01
rule filed: 2025-02-01
spec tariff 2023
rule amount: 10
spec tariff 2025
rule amount: 20
spec annual_return
uses filing
uses band: tariff -> effective filing.filed
data rates: band list -> add band
rule size: rates -> count
rule charge: rates -> sum amount";
    let p = payroll(source, "size");
    let mut a = p.evaluate(Input::default()).expect("count");
    assert_eq!(periods(&p, &mut a), vec![(date(2026, 1), date(2027, 1), 1)]);
    let p = payroll(source, "charge");
    let mut a = p.evaluate(Input::default()).expect("rate");
    assert_eq!(
        periods(&p, &mut a),
        vec![
            (date(2026, 1), date(2026, 7), 10),
            (date(2026, 7), date(2027, 1), 20)
        ]
    );
}

#[test]
fn list_defaults_follow_only_the_positions_the_consumer_reads() {
    let source = "spec allowance
rule amount: 10
spec allowance 2026-07-01
rule amount: 20
spec annual_return
uses allowance
rule premium: allowance.amount
data charges: number list -> add 10 -> add premium
rule payroll: charges -> sum
rule opening: charges -> first
rule closing: charges -> last
rule capped: charges -> top 1 -> sum
rule size: charges -> count
rule filtered: charges -> where > 10 -> count
rule some: 0 unless charges -> any > 5 then 1
rule every: 0 unless charges -> all > 10 then 1
rule higher: 0 unless charges -> any > 10 then 1";
    for (rule, first, last) in [
        ("payroll", 20, Some(30)),
        ("opening", 10, None),
        ("closing", 10, Some(20)),
        ("size", 2, None),
        ("capped", 10, None),
        ("filtered", 0, Some(1)),
        ("some", 1, None),
        ("every", 0, None),
        ("higher", 0, Some(1)),
    ] {
        let p = payroll(source, rule);
        let mut a = p.evaluate(Input::default()).expect("default values");
        let expected = if let Some(second) = last {
            vec![
                (date(2026, 1), date(2026, 7), first),
                (date(2026, 7), date(2027, 1), second),
            ]
        } else {
            vec![(date(2026, 1), date(2027, 1), first)]
        };
        assert_eq!(periods(&p, &mut a), expected, "{rule}");
        let mut input = Input::default();
        let path = [
            Segment::Application(format!("annual_return@{}", date(2026, 1))),
            Segment::Member("charges".into()),
        ];
        input
            .values
            .extend([ReqVal::Num(from_i64(10)), ReqVal::Num(from_i64(10))]);
        input.supply(p.key(&path).expect("charges"), ReqVal::List(vec![0, 1]));
        let mut replaced = p.evaluate(input).expect("replaced list");
        assert_eq!(
            periods(&p, &mut replaced),
            vec![(date(2026, 1), date(2027, 1), first)],
            "{rule}"
        );
        if rule == "payroll" {
            let keys = replaced.keys(&path);
            assert_eq!(keys.len(), 2);
            let marker = &keys[1];
            assert_eq!(p.caller_path(marker).expect("public key"), path);
            let (_, known) = replaced
                .query(label(&p, "total"))
                .unwrap()
                .expect("dependencies");
            assert!(known.spells(marker));
            let mut private = Input::default();
            private.supply(marker.clone(), ReqVal::Bool(false));
            assert!(p.evaluate(private).is_err());
        }
    }
}

#[test]
fn scalar_default_consults_the_unit_rate_unless_supplied() {
    let source = "spec exchange
rule rate: 3
spec exchange 2026-07-01
rule rate: 4
spec annual_return
uses exchange
data money: measure
  -> unit eur: 1
  -> unit gbp: exchange.rate
data payment: money -> default 10 gbp
rule payable: payment as eur as number";
    let p = payroll(source, "payable");
    let mut a = p.evaluate(Input::default()).expect("default amount");
    assert_eq!(
        periods(&p, &mut a),
        vec![
            (date(2026, 1), date(2026, 7), 30),
            (date(2026, 7), date(2027, 1), 40)
        ]
    );
    let mut input = Input::default();
    let application = Segment::Application(format!("annual_return@{}", date(2026, 1)));
    input.paths.push(
        p.key(std::slice::from_ref(&application))
            .expect("annual return"),
    );
    input.supply(
        p.key(&[application, Segment::Member("payment".into())])
            .expect("payment"),
        ReqVal::Amount(
            from_i64(30),
            vec![crate::runtime::eval::request::ReqFactor {
                path: 0,
                measure: 1,
                unit: 0,
                exponent: 1,
            }],
        ),
    );
    let mut a = p.evaluate(input).expect("replacement payment");
    assert_eq!(
        periods(&p, &mut a),
        vec![(date(2026, 1), date(2027, 1), 30)]
    );
}

#[test]
fn an_appended_schedule_keeps_its_position_after_an_input_replacement() {
    let source = "spec allowance
rule amount: 10
spec allowance 2026-07-01
rule amount: 20
spec annual_return
uses allowance
data charges: number list
rule instalments: charges -> add allowance.amount
rule opening: instalments -> first
rule closing: instalments -> last
rule combined: instalments -> sum";
    for (rule, supplied, expected) in [
        ("opening", false, vec![10, 20]),
        ("opening", true, vec![5]),
        ("closing", true, vec![10, 20]),
        ("combined", true, vec![15, 25]),
    ] {
        let p = payroll(source, rule);
        let mut input = Input::default();
        if supplied {
            input.values.push(ReqVal::Num(from_i64(5)));
            for month in [1, 7] {
                let key = [
                    Segment::Application(format!("annual_return@{}", date(2026, month))),
                    Segment::Member("charges".into()),
                ];
                input.supply(p.key(&key).expect("charges"), ReqVal::List(vec![0]));
            }
        }
        let mut a = p.evaluate(input).expect("instalments");
        let actual = periods(&p, &mut a)
            .into_iter()
            .map(|(_, _, amount)| amount)
            .collect::<Vec<_>>();
        assert_eq!(actual, expected, "{rule}");
    }
}

#[test]
fn nested_lists_use_the_override_of_the_exact_instance() {
    let source = "spec allowance
rule amount: 10
spec allowance 2026-07-01
rule amount: 20
spec employer
uses allowance
data charges: number list -> add allowance.amount
spec annual_return
uses local: employer
uses remote: employer
rule payroll: (local.charges -> sum) + (remote.charges -> sum)";
    let p = payroll(source, "payroll");
    for both in [false, true] {
        let mut input = Input::default();
        input.values.push(ReqVal::Num(from_i64(10)));
        for month in [1, 7] {
            for name in if both {
                vec!["local", "remote"]
            } else {
                vec!["local"]
            } {
                let key = [
                    Segment::Application(format!("annual_return@{}", date(2026, month))),
                    Segment::Application(name.into()),
                    Segment::Member("charges".into()),
                ];
                input.supply(p.key(&key).expect("charges"), ReqVal::List(vec![0]));
            }
        }
        let mut a = p.evaluate(input).expect("employers");
        let expected = if both {
            vec![(date(2026, 1), date(2027, 1), 20)]
        } else {
            vec![
                (date(2026, 1), date(2026, 7), 20),
                (date(2026, 7), date(2027, 1), 30),
            ]
        };
        assert_eq!(periods(&p, &mut a), expected);
    }
}

#[test]
fn branch_specific_defaults_skip_unread_conditions_in_a_lazy_suffix() {
    let source = "spec allowance
rule amount: 10
spec allowance 2026-07-01
rule amount: 20
spec annual_return
uses allowance
data eligible: boolean
data family: boolean
rule premium: 0 unless eligible then allowance.amount
data allowances: number list -> add 5 -> add premium
data rebates: number list -> add allowance.amount
rule charges: rebates unless family then allowances
rule opening: charges -> first";
    let p = payroll(source, "opening");
    for family in [true, false] {
        let mut input = Input::default();
        for month in [1, 7] {
            let key = [
                Segment::Application(format!("annual_return@{}", date(2026, month))),
                Segment::Member("family".into()),
            ];
            input.supply(p.key(&key).expect("family"), ReqVal::Bool(family));
        }
        let mut a = p.evaluate(input).expect("chosen list");
        let expected = if family {
            vec![(date(2026, 1), date(2027, 1), 5)]
        } else {
            vec![
                (date(2026, 1), date(2026, 7), 10),
                (date(2026, 7), date(2027, 1), 20),
            ]
        };
        assert_eq!(periods(&p, &mut a), expected);
    }
}

#[test]
fn shared_time_retains_its_local_type_in_every_period() {
    let source = "spec annual_return
data clock: time
rule charge: 0 unless clock > 09:00 then 10
spec annual_return 2026-07-01
data clock: time
rule charge: 0 unless clock > 09:00 then 20";
    let p = load_saved(
        &compile_history(
            "hours.lemma",
            source,
            History {
                selection: Selection {
                    repository: None,
                    name: "annual_return",
                    instant: date(2026, 1),
                },
                end: date(2027, 1),
                rule: "charge",
                shared: &["clock"],
                consumer: None,
            },
            &ResourceLimits::representation(),
        )
        .expect("shared time")
        .into_bytes()
        .expect("save"),
    );
    let mut input = Input::default();
    let clock = input.time(10 * 3_600_000_000);
    input.supply(
        p.key(&[Segment::Member("clock".into())])
            .expect("shared clock"),
        clock,
    );
    let mut a = p.evaluate(input).expect("shared clock");
    assert_eq!(
        periods(&p, &mut a),
        vec![
            (date(2026, 1), date(2026, 7), 10),
            (date(2026, 7), date(2027, 1), 20)
        ]
    );
}

#[test]
fn a_measure_type_annotation_does_not_consult_the_target_rate() {
    let source = "spec exchange
rule rate: 3
spec exchange 2026-07-01
rule rate: 4
spec annual_return
uses exchange
data money: measure
  -> unit eur: 1
  -> unit gbp: exchange.rate
rule amount: 10 eur as gbp
rule payable: amount as eur as number
rule converted: 10 as gbp as eur as number";
    let p = payroll(source, "payable");
    let mut a = p.evaluate(Input::default()).expect("eur");
    assert_eq!(
        periods(&p, &mut a),
        vec![(date(2026, 1), date(2027, 1), 10)]
    );
    let p = payroll(source, "converted");
    let mut a = p.evaluate(Input::default()).expect("gbp");
    assert_eq!(
        periods(&p, &mut a),
        vec![
            (date(2026, 1), date(2026, 7), 30),
            (date(2026, 7), date(2027, 1), 40)
        ]
    );
}

#[test]
fn partially_and_wholly_uncovered_intervals_report_the_requested_start() {
    for version in ["2026-03-01", "2027-01-01", "2028-07-01"] {
        let source =
            format!("spec annual_return {version}\ndata income: number\nrule tax: income * 20%");
        let p = payroll(&source, "tax");
        assert!(p.sources().definitions[0].applications.is_empty());
        let mut a = p.evaluate(Input::default()).expect("uncovered history");
        for name in ["periods", "total"] {
            let rule = label(&p, name);
            let Some(Outcome::Violation(v)) = a.outcome(rule) else {
                panic!("expected a coverage violation for {name}");
            };
            let &[source] = a.heap().sources_of(v) else {
                panic!("one coverage violation")
            };
            let Cell::Source(_, Req::Stated(crate::runtime::goal::VERSIONS_DO_NOT_COVER, args)) =
                a.heap().cells[source]
            else {
                panic!("missing root coverage");
            };
            let &[lower] = a.heap().ids_of(args) else {
                panic!("one date")
            };
            assert_eq!(
                small_integer(&num_of(a.heap(), lower).expect("start")),
                Some(i128::from(date(2026, 1) / 1_000_000))
            );
            let reads = a.explain(rule).unwrap().expect("coverage");
            let heap = a.heap();
            assert!(reads.iter().all(|e| path_segments(
                heap,
                instance_path(heap, frame_instance(heap, e.place.frame))
            )
            .is_empty()));
        }
    }
}

#[test]
fn an_unrelated_change_does_not_make_a_missing_amount_a_period_guard() {
    let source = "spec allowance
data sum_due: number
spec allowance 2026-07-01
data sum_due: number
spec exemption
rule amount: 10
spec exemption 2026-03-01
rule amount: 20
spec employee
data active: boolean
uses allowance
rule positive: false unless active then allowance.sum_due > 0
spec annual_return
uses employee
uses exemption
data staff: employee list -> add active: true
rule payroll: 0 unless staff -> any positive then 1";
    let p = payroll(source, "payroll");
    let mut a = p.evaluate(Input::default()).expect("partial return");
    let l = label(&p, "periods");
    let Some(Outcome::Val(id)) = a.outcome(l) else {
        panic!("periods must depend only on eligibility")
    };
    assert_eq!(crate::runtime::eval::cells::list_len(a.heap(), id), Some(2));
    let Some(Outcome::Val(start)) = a.outcome_at(&period_path(2, "start")).unwrap() else {
        panic!("July")
    };
    assert_eq!(
        small_integer(&num_of(a.heap(), start).expect("start")),
        Some(i128::from(date(2026, 7)))
    );
    assert!(matches!(
        a.outcome(label(&p, "total")),
        Some(Outcome::Violation(_))
    ));
}

#[test]
fn written_and_requested_rows_route_their_own_list_override_markers() {
    let source = "spec allowance
rule amount: 10
spec allowance 2026-07-01
rule amount: 20
spec employee
data active: boolean
uses allowance
data charges: number list -> add allowance.amount
rule payable: charges -> sum
spec annual_return
uses employee
data staff: employee list -> add active: true -> add active: false
rule payroll: (staff -> first).payable";
    let p = payroll(source, "payroll");
    for replacement in [true, false] {
        for supplied in [1, 2] {
            let path = field(1, supplied, "charges");
            let mut input = Input::default();
            input.values.push(ReqVal::Num(from_i64(10)));
            input.supply(p.key(&path).expect("charges"), ReqVal::List(vec![0]));
            if replacement {
                input.supply(p.key(&path[..2]).expect("staff"), ReqVal::Rows(2));
            }
            let mut a = p.evaluate(input).expect("row");
            let keys = a.keys(&path);
            assert_eq!(keys.len(), 2);
            assert_eq!(p.caller_path(&keys[1]).expect("marker"), path);
            let expected = if supplied == 1 {
                vec![(date(2026, 1), date(2027, 1), 10)]
            } else {
                vec![
                    (date(2026, 1), date(2026, 7), 10),
                    (date(2026, 7), date(2027, 1), 20),
                ]
            };
            assert_eq!(periods(&p, &mut a), expected);
        }
    }
}

#[test]
fn nested_sums_consult_only_the_rate_of_each_visited_outer_row() {
    let source = "spec allowance
rule rate: 10
spec allowance 2026-07-01
rule rate: 20
spec payment
data amount: number
spec employee
uses payment
data eligible: boolean
uses allowance
data payments: payment list -> add amount: 2
rule rate: 1 unless eligible then allowance.rate
spec annual_return
uses employee
data staff: employee list -> add eligible: false -> add eligible: true
rule payroll: staff -> sum (payments -> sum (amount * staff.rate))";
    let p = payroll(source, "payroll");
    for empty in [true, false] {
        let mut input = Input::default();
        if empty {
            input.supply(
                p.key(&field(1, 2, "payments")).expect("payments"),
                ReqVal::Rows(0),
            );
        }
        let mut a = p.evaluate(input).expect("nested payments");
        let expected = if empty {
            vec![(date(2026, 1), date(2027, 1), 2)]
        } else {
            vec![
                (date(2026, 1), date(2026, 7), 22),
                (date(2026, 7), date(2027, 1), 42),
            ]
        };
        assert_eq!(periods(&p, &mut a), expected);
    }
}

#[test]
fn an_unconditional_root_change_precedes_a_missing_guard_on_a_later_schedule() {
    for version in ["2026-03-01", "2026-07-01"] {
        let source = format!(
            "spec allowance
rule amount: 10
spec allowance {version}
rule amount: 20
spec annual_return
data eligible: boolean
uses allowance
rule tax: 0 unless eligible then allowance.amount
spec annual_return 2026-03-01
rule tax: 30"
        );
        let p = payroll(&source, "tax");
        let mut a = p.evaluate(Input::default()).expect("partial return");
        let list = label(&p, "periods");
        let Some(Outcome::Val(id)) = a.outcome(list) else {
            panic!("March is unconditional")
        };
        assert_eq!(crate::runtime::eval::cells::list_len(a.heap(), id), Some(2));
        let Some(Outcome::Val(second)) = a.outcome_at(&period_path(2, "amount")).unwrap() else {
            panic!("known second period")
        };
        assert_eq!(
            small_integer(&num_of(a.heap(), second).expect("tax")),
            Some(30)
        );
        let total = label(&p, "total");
        assert!(matches!(a.outcome(total), Some(Outcome::Violation(_))));
        let key = p
            .key(&[
                Segment::Application(format!("annual_return@{}", date(2026, 1))),
                Segment::Member("eligible".into()),
            ])
            .expect("eligibility");
        assert!(a
            .query(total)
            .unwrap()
            .expect("missing eligibility")
            .0
            .spells(&key));
    }
}

#[test]
fn calendar_calls_keep_row_arguments_in_the_callers_scope() {
    let source = "spec employee
data joined: date
data ended: date
spec annual_return
uses employee
data staff: employee list
rule recent: staff -> where(joined in past calendar month) -> count
rule service: staff -> sum ((joined...ended) as month as number)
rule days: staff -> sum (((joined + 1 month + 1 day) - joined) / 1 day)";
    let p = compile(
        "return.lemma",
        source,
        Selection {
            repository: None,
            name: "annual_return",
            instant: 0,
        },
        &ResourceLimits::representation(),
    )
    .expect("calendar calls")
    .load()
    .expect("calendar plan");
    let key = |pos, name: &str| {
        p.key(&[
            Segment::Member("staff".into()),
            Segment::Position(pos),
            Segment::Member(name.into()),
        ])
        .expect("employee")
    };
    let mut missing = Input::default();
    missing.supply(
        p.key(&[Segment::Member("staff".into())]).expect("staff"),
        ReqVal::Rows(1),
    );
    let mut partial = p.evaluate(missing).expect("missing dates");
    for rule in ["days", "service", "recent"] {
        let (needed, _) = partial
            .query(label(&p, rule))
            .unwrap()
            .expect("calendar inputs");
        assert!(needed.spells(&key(1, "joined")), "{rule}");
    }
    let mut input = Input::default();
    input.supply(
        p.key(&[Segment::Member("staff".into())]).expect("staff"),
        ReqVal::Rows(2),
    );
    input.supply_instant(
        p.key(&[Segment::Member("now".into())]).expect("clock"),
        date(2024, 3),
    );
    input.supply_instant(key(1, "joined"), date(2024, 2) - 86_400_000_000);
    input.supply_instant(key(2, "joined"), date(2024, 3) - 86_400_000_000);
    input.supply_instant(key(1, "ended"), date(2024, 3) - 86_400_000_000);
    input.supply_instant(key(2, "ended"), date(2024, 4));
    let a = p.evaluate(input).expect("employment dates");
    assert_eq!(integer(&a, label(&p, "recent")), 1);
    assert_eq!(integer(&a, label(&p, "service")), 2);
    assert_eq!(integer(&a, label(&p, "days")), 60);
}

#[test]
fn calendar_guard_reads_only_visited_rows_when_finding_history_boundaries() {
    let source = "spec allowance
rule amount: 10
spec allowance 2026-07-01
rule amount: 20
spec payment
data issued: date
spec employee
uses payment
data joined: date
data payments: payment list -> add issued: 2026-02-28
uses allowance
spec annual_return
uses employee
data staff: employee list
rule payroll: staff -> sum (payments -> where(issued >= staff.joined + 1 month) -> sum staff.allowance.amount)";
    let p = payroll(source, "payroll");
    for active in [true, false] {
        let mut input = Input::default();
        for month in [1, 7] {
            input.supply(
                p.key(&field(month, 1, "joined")[..2]).expect("staff"),
                ReqVal::Rows(2),
            );
            input.supply_instant(
                p.key(&field(month, 1, "joined")).expect("joining date"),
                date(2026, 2) - if active { 86_400_000_000 } else { 0 },
            );
            input.supply(
                p.key(&field(month, 2, "payments")).expect("payments"),
                ReqVal::Rows(0),
            );
        }
        let mut a = p.evaluate(input).expect("employment");
        let expected = if active {
            vec![
                (date(2026, 1), date(2026, 7), 10),
                (date(2026, 7), date(2027, 1), 20),
            ]
        } else {
            vec![(date(2026, 1), date(2027, 1), 0)]
        };
        assert_eq!(periods(&p, &mut a), expected);
    }
}

#[test]
fn temporal_siblings_inherit_the_exact_pin_and_keep_independent_business_dates() {
    let source = DYNAMIC
        .replace("spec annual_return\n", "spec annual_return 2023\n")
        .replace(
            "uses tariff -> effective filed\nrule rate: tariff.due\nrule days: tariff.elapsed",
            "uses current_tax: tariff
uses prior: tariff 2023-06-01
uses chosen: tariff -> effective filed
uses bound_tax: tariff -> with as_of: 2023-06-01
rule current_due: current_tax.due
rule prior_due: prior.due
rule chosen_due: chosen.due
rule bound_due: bound_tax.due
rule bound_days: bound_tax.elapsed
rule prior_days: prior.elapsed
rule days: current_tax.elapsed + prior.elapsed + chosen.elapsed",
        );
    let july = date(2026, 7) + 14 * 86_400_000_000;
    let june = date(2023, 6);
    let compiled = compile(
        "rates.lemma",
        &source,
        Selection {
            repository: None,
            name: "annual_return",
            instant: july,
        },
        &ResourceLimits::representation(),
    )
    .expect("three selection domains");
    let p = load_saved(&compiled.into_bytes().expect("save selections"));
    let as_of = |name: &str| {
        [
            Segment::Application(name.into()),
            Segment::Member("as_of".into()),
        ]
    };
    let request = || {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("filed".into())])
                .expect("filing date"),
            june,
        );
        input
    };
    let mut partial = p.evaluate(request()).expect("missing observation dates");
    let days = label(&p, "days");
    let needed = partial.query(days).unwrap().expect("demand").0;
    let mut input = request();
    for (name, instant) in [("prior", july), ("chosen", june), ("current_tax", june)] {
        let path = as_of(name);
        let keys = p.keys(&path);
        assert_eq!(
            keys.iter().filter(|k| needed.spells(k)).count(),
            1,
            "{name}"
        );
        input.supply_instant(p.key(&path).expect("observation date"), instant);
    }
    let mut a = p.evaluate(input).expect("local observation dates");
    for (rule, amount, version) in [
        ("prior_due", 12, 2023),
        ("chosen_due", 12, 2023),
        ("current_due", 22, 2025),
        ("bound_due", 22, 2025),
    ] {
        let l = label(&p, rule);
        assert_eq!(integer(&a, l), amount);
        let reads = a.trace(l).unwrap().expect("selected versions");
        for (spec, start) in [("tariff", date(version, 1)), ("adjustment", date(2023, 4))] {
            assert!(
                reads.iter().any(|entry| entry.identity.name == spec
                    && entry.identity.effective_from == Some(start)),
                "{rule} consults {spec}"
            );
        }
    }
    let elapsed = i128::from((july - june) / 86_400_000_000);
    assert_eq!(integer(&a, days), elapsed);
    assert_eq!(integer(&a, label(&p, "prior_days")), elapsed);
    assert_eq!(integer(&a, label(&p, "bound_days")), 0);
}

#[test]
fn temporal_row_binding_leaves_each_childs_business_date_open() {
    let source = "spec contract
data as_of: date
rule days: (as_of - 2026-01-01) / 1 day
spec employee
data as_of: date
uses contract
rule worked: (as_of - 2026-01-01) / 1 day
rule payable: worked + contract.days
spec annual_return
data filing: date
uses template: employee -> with as_of: filing
data staff: template list -> add template, template
rule worked: staff -> sum staff.worked
rule payroll: staff -> sum payable";
    let p = load_saved(
        &artifact(source)
            .expect("row dates")
            .into_bytes()
            .expect("save"),
    );
    let mut a = p.evaluate(Input::default()).expect("missing dates");
    let filing = p.key(&[Segment::Member("filing".into())]).expect("filing");
    let worked = a.query(label(&p, "worked")).unwrap().expect("employees").0;
    let payroll = a.query(label(&p, "payroll")).unwrap().expect("contracts").0;
    assert!(worked.spells(&filing));
    assert!(payroll.spells(&filing));
    let mut input = Input::default();
    input.supply_instant(filing, date(2026, 2));
    for (pos, month) in [(1, 2), (2, 3)] {
        let path = [
            Segment::Member("staff".into()),
            Segment::Position(pos),
            Segment::Application("contract".into()),
            Segment::Member("as_of".into()),
        ];
        let key = a.key(&path).expect("delivered contract date");
        assert!(!worked.spells(&key));
        assert!(payroll.spells(&key));
        input.supply_instant(p.key(&path).expect("contract date"), date(2026, month));
    }
    let a = p.evaluate(input).expect("contract dates");
    assert_eq!(integer(&a, label(&p, "payroll")), 2 * 31 + 31 + 59);
}

#[test]
fn clipped_history_keeps_version_paths_and_separates_same_start_payments() {
    let source = "spec allowance
data dependants: number
rule amount: dependants * 10
spec allowance 2026-03-01
data dependants: number
rule amount: dependants * 20
spec rate
rule due: 30
spec rate 2026-07-01
rule due: 40
spec mortgage
uses rate
data payment: 0
rule amount: rate.due - payment
spec annual_return
data children: boolean
uses allowance
uses bank: mortgage
uses mutual: mortgage
uses fixed: mortgage 2026-01-01
rule family: 0 unless children then allowance.amount
rule tax: bank.amount + mutual.amount + fixed.amount + family
spec settlement
rule payable: periods -> sum version.tax";
    let feb = date(2026, 2);
    let mar = date(2026, 3);
    let jul = date(2026, 7);
    let aug = date(2026, 8);
    let selection = Selection {
        repository: None,
        name: "annual_return",
        instant: feb,
    };
    let compiled = compile_history(
        "mortgage.lemma",
        source,
        History {
            selection,
            end: aug,
            rule: "tax",
            shared: &["children"],
            consumer: Some(Selection {
                name: "settlement",
                ..selection
            }),
        },
        &ResourceLimits::representation(),
    )
    .expect("clipped contributions");
    let p = load_saved(&compiled.into_bytes().expect("save contributions"));
    let root = |start| Segment::Application(format!("annual_return@{start}"));
    let key = |start, name: &str, field: &str| {
        p.key(&[
            root(start),
            Segment::Application(name.into()),
            Segment::Member(field.into()),
        ])
        .expect("period key")
    };
    let payable = label(&p, "payable");
    for children in [false, true] {
        let mut input = Input::default();
        input.supply(
            p.key(&[Segment::Member("children".into())])
                .expect("eligibility"),
            ReqVal::Bool(children),
        );
        for (lender, amount) in [("bank", 7), ("mutual", 4)] {
            input.supply(key(jul, lender, "payment"), ReqVal::Num(from_i64(amount)));
        }
        if children {
            for start in [feb, mar, jul] {
                input.supply(
                    key(start, "allowance", "dependants"),
                    ReqVal::Num(from_i64(1)),
                );
            }
        }
        let mut a = p.evaluate(input).expect("payments");
        let expected = if children {
            vec![(feb, mar, 100), (mar, jul, 110), (jul, aug, 119)]
        } else {
            vec![(feb, jul, 90), (jul, aug, 99)]
        };
        assert_eq!(periods(&p, &mut a), expected);
        assert_eq!(integer(&a, payable), expected.iter().map(|t| t.2).sum());
        let (needed, known) = a.query(payable).unwrap().expect("period demand");
        let trace = a.trace(payable).unwrap().expect("contribution reads");
        assert_eq!(
            trace.iter().any(|e| e.identity.name == "allowance"),
            children
        );
        assert_eq!(
            trace
                .iter()
                .any(|e| trace.instance(e).first() == Some(&root(mar))),
            children
        );
        for (pos, (start, _, _)) in expected.into_iter().enumerate() {
            let Some(Outcome::Val(v)) = a.outcome_at(&period_path(pos + 1, "version")).unwrap()
            else {
                panic!("selected version")
            };
            let h = a.heap();
            let inst =
                crate::runtime::eval::cells::instance_of_value(h, v).expect("version instance");
            assert_eq!(
                p.caller_path(&path_segments(h, instance_path(h, inst)))
                    .expect("version path"),
                [root(start)]
            );
            let count = key(start, "allowance", "dependants");
            assert!(!needed.spells(&count));
            assert_eq!(known.spells(&count), children);
            for lender in ["bank", "mutual", "fixed"] {
                let path = [
                    root(start),
                    Segment::Application(lender.into()),
                    Segment::Application("rate".into()),
                ];
                let version = (start == jul && lender != "fixed").then_some(jul);
                assert!(
                    trace
                        .iter()
                        .any(|e| trace.instance(e) == path && e.identity.effective_from == version),
                    "{lender} at {start}"
                );
            }
        }
    }
}

#[test]
fn same_zero_contribution_and_memo_keep_consultations_distinct() {
    let source = "spec allowance
rule amount: 0
spec allowance 2026-03-01
rule amount: 0
spec annual_return
data children: boolean
uses allowance
rule credit: allowance.amount
rule tax: 0 unless children then credit";
    let compiled = compile_histories(
        "allowance.lemma",
        source,
        History {
            selection: Selection {
                repository: None,
                name: "annual_return",
                instant: date(2026, 1),
            },
            end: date(2027, 1),
            rule: "tax",
            shared: &["children"],
            consumer: None,
        },
        &[HistoryOutput {
            rule: "credit",
            periods: "credits",
            total: "credit_total",
        }],
        &ResourceLimits::representation(),
    )
    .expect("two calculations");
    let p = load_saved(&compiled.into_bytes().expect("save calculations"));
    let eligibility = [Segment::Member("children".into())];
    let march = Segment::Application(format!("annual_return@{}", date(2026, 3)));
    for children in [None, Some(false), Some(true)] {
        let mut input = Input::default();
        if let Some(flag) = children {
            input.supply(
                p.key(&eligibility).expect("eligibility"),
                ReqVal::Bool(flag),
            );
        }
        let mut a = p.evaluate(input).expect("return");
        let direct = label(&p, "credit_total");
        let tax = label(&p, "total");
        assert_eq!(integer(&a, direct), 0);
        let Some(Outcome::Val(rows)) = a.outcome(label(&p, "credits")) else {
            panic!("unconditional list")
        };
        assert_eq!(
            crate::runtime::eval::cells::list_len(a.heap(), rows),
            Some(2)
        );
        if let Some(active) = children {
            assert_eq!(integer(&a, tax), 0);
            let jan = date(2026, 1);
            let mar = date(2026, 3);
            let end = date(2027, 1);
            assert_eq!(
                periods(&p, &mut a),
                if active {
                    vec![(jan, mar, 0), (mar, end, 0)]
                } else {
                    vec![(jan, end, 0)]
                }
            );
        } else {
            for rule in [tax, label(&p, "periods")] {
                let sources = a.violations(rule).unwrap().expect("unresolved eligibility");
                assert_eq!(sources.len(), 1);
                assert_eq!(sources[0].path, eligibility);
                assert!(matches!(sources[0].requirement, Req::Present));
            }
        }
        for (rule, read) in [(direct, true), (tax, children == Some(true))] {
            let trace = a.trace(rule).unwrap().expect("consultations");
            assert_eq!(trace.iter().any(|e| e.identity.name == "allowance"), read);
            assert_eq!(
                trace
                    .iter()
                    .any(|e| trace.instance(e).first() == Some(&march)),
                read
            );
        }
    }
}

#[test]
fn recursive_component_history_consults_the_nested_rows_own_schedule() {
    let source = "spec surcharge
rule amount: 10
spec surcharge 2026-07-01
rule amount: 20
spec annual_return
uses surcharge
data taxable: boolean
data components: annual_return list
rule charge: 0 unless taxable then surcharge.amount
rule subtotal: charge + (components -> sum components.subtotal)";
    let p = payroll(source, "subtotal");
    for taxable in [false, true] {
        let mut input = Input::default();
        for month in [1, 7] {
            let mut path = vec![Segment::Application(format!(
                "annual_return@{}",
                date(2026, month)
            ))];
            let leaf = 2;
            for depth in 0..=leaf {
                path.push(Segment::Member("taxable".into()));
                input.supply(
                    p.key(&path).expect("tax status"),
                    ReqVal::Bool(depth == leaf && taxable),
                );
                path.pop();
                if depth < leaf {
                    path.push(Segment::Member("components".into()));
                    input.supply(p.key(&path).expect("components"), ReqVal::Rows(1));
                    path.push(Segment::Position(1));
                }
            }
        }
        let mut a = p.evaluate(input).expect("component tree");
        let expected = if taxable {
            vec![
                (date(2026, 1), date(2026, 7), 10),
                (date(2026, 7), date(2027, 1), 20),
            ]
        } else {
            vec![(date(2026, 1), date(2027, 1), 0)]
        };
        assert_eq!(periods(&p, &mut a), expected);
    }
}

#[test]
fn recursive_quantifier_stops_before_a_later_rows_change() {
    let source = "spec surcharge
rule amount: 10
spec surcharge 2026-07-01
rule amount: 20
spec annual_return
uses surcharge
data exempt: boolean
data taxable: boolean
data components: annual_return list
rule qualifies: exempt or (taxable and surcharge.amount > 0) or (components -> any components.qualifies)
rule score: 0 unless qualifies then 1";
    let p = payroll(source, "score");
    for stop in [false, true] {
        let mut input = Input::default();
        for month in [1, 7] {
            let root = Segment::Application(format!("annual_return@{}", date(2026, month)));
            let list = Segment::Member("components".into());
            input.supply(
                p.key(&[root.clone(), list.clone()]).expect("components"),
                ReqVal::Rows(2),
            );
            for (row, exempt, taxable) in [(0, false, false), (1, stop, false), (2, false, true)] {
                let mut path = vec![root.clone()];
                if row > 0 {
                    path.extend([list.clone(), Segment::Position(row)]);
                }
                for (field, flag) in [("exempt", exempt), ("taxable", taxable)] {
                    path.push(Segment::Member(field.into()));
                    input.supply(
                        p.key(&path).expect("component condition"),
                        ReqVal::Bool(flag),
                    );
                    path.pop();
                }
            }
        }
        let mut a = p.evaluate(input).expect("component tree");
        let expected = if stop {
            vec![(date(2026, 1), date(2027, 1), 1)]
        } else {
            vec![
                (date(2026, 1), date(2026, 7), 1),
                (date(2026, 7), date(2027, 1), 1),
            ]
        };
        assert_eq!(periods(&p, &mut a), expected);
    }
}

const COMPONENT_CHARGES: &str = "spec levy
rule amount: 10
spec levy 2026-03-01
rule amount: 20
spec premium
rule amount: 30
spec premium 2026-07-01
rule amount: 40
spec annual_return
uses levy
uses premium
data taxable: false
data insured: false
data components: annual_return list
rule duty: 0 unless taxable then levy.amount
rule charge: 0 unless insured then premium.amount";

fn component_charges(p: &ExecutionPlan, rows: &[(u32, &[&str])]) -> Input {
    let mut input = Input::default();
    for &(month, fields) in rows {
        let mut path = vec![
            Segment::Application(format!("annual_return@{}", date(2026, month))),
            Segment::Member("components".into()),
        ];
        input.supply(
            p.key(&path).expect("components"),
            ReqVal::Rows(fields.len()),
        );
        for (i, &field) in fields.iter().enumerate() {
            path.extend([Segment::Position(i + 1), Segment::Member(field.into())]);
            input.supply(p.key(&path).expect("charge"), ReqVal::Bool(true));
            path.truncate(2);
        }
    }
    input
}

#[test]
fn recursive_sum_advances_across_both_changes_or_skips_an_unused_schedule() {
    let source = format!(
        "{COMPONENT_CHARGES}
rule subtotal: duty + charge + (components -> sum components.subtotal)"
    );
    let p = payroll(&source, "subtotal");
    let jan = date(2026, 1);
    let mar = date(2026, 3);
    let jul = date(2026, 7);
    let end = date(2027, 1);
    for two in [false, true] {
        let first = if two {
            &["insured", "taxable"][..]
        } else {
            &["insured"][..]
        };
        let input = component_charges(
            &p,
            &[(1, first), (3, &["insured", "taxable"]), (7, &["insured"])],
        );
        let mut a = p.evaluate(input).expect("component charges");
        let expected = if two {
            vec![(jan, mar, 40), (mar, jul, 50), (jul, end, 40)]
        } else {
            vec![(jan, jul, 30), (jul, end, 40)]
        };
        assert_eq!(periods(&p, &mut a), expected);
        let trace = a.trace(label(&p, "total")).unwrap().expect("demand");
        assert_eq!(trace.iter().any(|e| e.identity.name == "levy"), two);
    }
}

#[test]
fn recursive_quantifiers_follow_the_first_deciding_schedule_across_two_changes() {
    for rules in [
        "rule qualifies: duty > 0 or charge > 0 or (components -> any components.qualifies)
rule score: 0 unless qualifies then 1",
        "rule qualifies: duty is 0 and charge is 0 and (components -> all components.qualifies)
rule score: 1 unless qualifies then 0",
    ] {
        let source = format!("{COMPONENT_CHARGES}\n{rules}");
        let p = payroll(&source, "score");
        let jan = date(2026, 1);
        let mar = date(2026, 3);
        let jul = date(2026, 7);
        let end = date(2027, 1);
        for (first, second, expected) in [
            ("insured", "taxable", vec![(jan, jul, 1), (jul, end, 1)]),
            (
                "taxable",
                "insured",
                vec![(jan, mar, 1), (mar, jul, 1), (jul, end, 1)],
            ),
        ] {
            let input = component_charges(
                &p,
                &[(1, &[first, second]), (3, &["insured"]), (7, &["insured"])],
            );
            let mut a = p.evaluate(input).expect("component charges");
            assert_eq!(periods(&p, &mut a), expected);
            let trace = a.trace(label(&p, "total")).unwrap().expect("demand");
            assert_eq!(
                trace.iter().any(|e| e.identity.name == "levy"),
                first == "taxable"
            );
            assert!(!trace
                .iter()
                .any(|e| trace.instance(e).contains(&Segment::Position(2))));
        }
    }
}

#[test]
fn dynamic_unit_history_reads_the_selected_versions_rate_only() {
    let source = "spec exchange
rule current_rate: 3
spec exchange 2026-07-01
rule current_rate: 4
spec tariff 2023
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: 2
spec tariff 2025
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
spec annual_return
data filed: date
uses exchange
uses band: tariff
  -> effective filed
  -> with rate: exchange.current_rate
rule amount: 3 band.money.gbp as band.money.eur as number";
    let p = payroll(source, "amount");
    for year in [2024, 2026] {
        let mut input = Input::default();
        for month in [1, 7] {
            let path = [
                Segment::Application(format!("annual_return@{}", date(2026, month))),
                Segment::Member("filed".into()),
            ];
            input.supply_instant(p.key(&path).expect("filing date"), date(year, 1));
        }
        let mut a = p.evaluate(input).expect("selected rate");
        let expected = if year == 2024 {
            vec![(date(2026, 1), date(2027, 1), 6)]
        } else {
            vec![
                (date(2026, 1), date(2026, 7), 9),
                (date(2026, 7), date(2027, 1), 12),
            ]
        };
        assert_eq!(periods(&p, &mut a), expected);
    }
}

#[test]
fn repository_input_is_shared_after_history_reload() {
    let p = payroll(
        "global spec policy
data rate: number
spec annual_return
uses policy
rule amount: policy.rate
spec annual_return 2026-07-01
uses policy
rule amount: 2 * policy.rate",
        "amount",
    );
    let mut input = Input::default();
    input.supply(
        p.key(&[
            Segment::Application("policy".into()),
            Segment::Member("rate".into()),
        ])
        .expect("shared rate"),
        ReqVal::Num(from_i64(3)),
    );
    let mut answer = p.evaluate(input).expect("evaluate history");
    assert_eq!(
        periods(&p, &mut answer),
        vec![
            (date(2026, 1), date(2026, 7), 3),
            (date(2026, 7), date(2027, 1), 6)
        ]
    );
}

#[test]
fn repository_default_tracks_only_demanded_exchange_changes() {
    let p = payroll(
        "spec exchange
rule rate: 3
spec exchange 2026-07-01
rule rate: 4
global spec pricing
uses exchange
data money: measure -> unit eur: 1 -> unit gbp: exchange.rate
data fee: money -> default 1 gbp
rule euros: fee as eur as number
spec annual_return
uses pricing
rule amount: pricing.euros",
        "amount",
    );
    let mut answer = p.evaluate(Input::default()).expect("default");
    assert_eq!(
        periods(&p, &mut answer),
        vec![
            (date(2026, 1), date(2026, 7), 3),
            (date(2026, 7), date(2027, 1), 4)
        ]
    );
    let mut input = Input::default();
    let owner = p
        .key(&[
            Segment::Application(format!("annual_return@{}", date(2026, 1))),
            Segment::Application("pricing".into()),
        ])
        .expect("pricing");
    let (measure, unit) = p.unit_at(&owner, "eur").expect("currency");
    input.paths.push(owner);
    input.supply(
        p.key(&[
            Segment::Application("pricing".into()),
            Segment::Member("fee".into()),
        ])
        .expect("fee"),
        ReqVal::Amount(
            from_i64(3),
            vec![crate::runtime::eval::request::ReqFactor {
                path: 0,
                measure,
                unit,
                exponent: 1,
            }],
        ),
    );
    let mut answer = p.evaluate(input).expect("replacement");
    assert_eq!(
        periods(&p, &mut answer),
        vec![(date(2026, 1), date(2027, 1), 3)]
    );
}
