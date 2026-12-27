use super::*;

const OFFER: &str = "spec annual_return
data rates: number list
rule offered: rates
data tier: number -> options offered
data tiers: number list -> options offered
rule result: tier
rule total: tiers -> sum";

#[test]
fn rule_options_check_one_value_and_each_supplied_list_item() {
    let plan = load_saved(&artifact(OFFER).expect("offers").into_bytes().expect("save"));
    let key = |name: &str| plan.key(&[Segment::Member(name.into())]).expect("input");
    let result = label(&plan, "result");
    let total = label(&plan, "total");
    let open = plan.evaluate(Input::default()).expect("open");
    let sources = open.violations(result).unwrap().expect("tier");
    assert_eq!(sources.len(), 1);
    assert_eq!(sources[0].path, [Segment::Member("tier".into())]);
    assert!(matches!(sources[0].requirement, Req::Present));
    assert_eq!(integer(&open, total), 0);
    for accepted in [true, false] {
        let mut input = Input::default();
        for n in [2, 3, 7] {
            input.values.push(ReqVal::Num(from_i64(n)));
        }
        input.supply(key("rates"), ReqVal::List(vec![0, 1]));
        input.supply(
            key("tier"),
            ReqVal::Num(from_i64(if accepted { 2 } else { 7 })),
        );
        input.supply(
            key("tiers"),
            ReqVal::List(if accepted { vec![0, 1] } else { vec![1, 2] }),
        );
        let answer = plan.evaluate(input).expect("selection");
        if accepted {
            assert_eq!(integer(&answer, result), 2);
            assert_eq!(integer(&answer, total), 5);
        } else {
            for (rule, name) in [(result, "tier"), (total, "tiers")] {
                let sources = answer.violations(rule).unwrap().expect("selection");
                assert_eq!(sources.len(), 1);
                assert_eq!(sources[0].path, [Segment::Member(name.into())]);
                assert!(
                    matches!(sources[0].requirement,Req::Stated(crate::runtime::goal::OPTIONS,args) if args.len==0)
                );
            }
        }
    }
}

#[test]
fn range_options_require_both_endpoints_after_ordering() {
    let source = "spec annual_return
data band: number range -> options 5...10, 10...15
rule result: band as number";
    let p = load(artifact(source).expect("bands"));
    for (lo, hi) in [(10, 5), (5, 12), (3, 10)] {
        let mut input = Input::default();
        input
            .values
            .extend([ReqVal::Num(from_i64(lo)), ReqVal::Num(from_i64(hi))]);
        input.supply(
            p.key(&[Segment::Member("band".into())]).expect("band"),
            ReqVal::Range(0, 1),
        );
        let a = p.evaluate(input).expect("range");
        let rule = label(&p, "result");
        if lo == 10 {
            assert_eq!(integer(&a, rule), 5);
        } else {
            let sources = a.violations(rule).unwrap().expect("range");
            assert!(
                matches!(sources[0].requirement, Req::Stated(crate::runtime::goal::OPTIONS,args) if args.len==2)
            );
        }
    }
}

#[test]
fn rule_options_use_the_declaring_instance_and_combine_with_literals() {
    let source = "spec pricing
data rates: number list
rule offered: rates
data tier: number -> options offered -> option 8
spec annual_return
uses shop: pricing
rule offered: number list -> add 11
data chosen: shop.tier
rule result: chosen";
    let p = load(artifact(source).expect("imported options"));
    for n in [3, 8, 11] {
        let mut input = Input::default();
        input.values.push(ReqVal::Num(from_i64(3)));
        input.supply(
            p.key(&[
                Segment::Application("shop".into()),
                Segment::Member("rates".into()),
            ])
            .expect("rates"),
            ReqVal::List(vec![0]),
        );
        input.supply(
            p.key(&[Segment::Member("chosen".into())]).expect("chosen"),
            ReqVal::Num(from_i64(n)),
        );
        let a = p.evaluate(input).expect("selected rate");
        let rule = label(&p, "result");
        if n == 11 {
            let failures = a.violations(rule).unwrap().expect("tier");
            assert_eq!(failures.len(), 1);
            assert_eq!(failures[0].path, [Segment::Member("chosen".into())]);
            assert!(
                matches!(failures[0].requirement, Req::Stated(crate::runtime::goal::OPTIONS,args) if args.len==1)
            );
        } else {
            assert_eq!(integer(&a, rule), i128::from(n));
        }
    }
}

#[test]
fn option_rule_violations_only_matter_without_a_match() {
    let src = "spec annual_return
data extra: number
rule offered: number list -> add extra, 5
data tier: number -> options offered
rule result: tier";
    let p = load(artifact(src).expect("optional offer"));
    for n in [5, 7] {
        let mut input = Input::default();
        input.supply(
            p.key(&[Segment::Member("tier".into())]).expect("tier"),
            ReqVal::Num(from_i64(n)),
        );
        let a = p.evaluate(input).expect("offer");
        let rule = label(&p, "result");
        if n == 5 {
            assert_eq!(integer(&a, rule), 5);
        } else {
            let sources = a.violations(rule).unwrap().expect("tier");
            assert_eq!(sources.len(), 1);
            assert!(matches!(sources[0].requirement, Req::Present));
            assert_eq!(sources[0].path, [Segment::Member("extra".into())]);
        }
    }
}

#[test]
fn option_rules_apply_to_date_inputs_alongside_literal_date_options() {
    let src = "spec annual_return
rule offered: date list -> add 2025-01-01
data filed: date -> options offered -> option 2026-01-01 -> default 2025-01-01
rule result: filed";
    let p = load(artifact(src).expect("filing dates"));
    let a = p.evaluate(Input::default()).expect("filing date");
    assert_eq!(
        a.date(label(&p, "result")).expect("date").to_rfc3339(),
        "2025-01-01T00:00:00+00:00"
    );
    assert!(matches!(
        artifact(&src.replace("option 2026-01-01", "option 2026-13-01")),
        Err(Error::Parse(_)) | Err(Error::Source { .. })
    ));
}

#[test]
fn scalar_constraint_validation_rejects_bad_types_and_option_sources() {
    for invalid in [
        OFFER.replace("rule offered: rates", "rule offered: rates -> sum"),
        OFFER.replace("rule offered: rates", "rule offered: text list"),
        OFFER.replace("options offered", "options rates"),
        OFFER.replace("options offered", "options 4, offered"),
        OFFER.replace("options offered", "options 4, 4"),
        OFFER.replace("options offered", "options missing"),
        OFFER.replace(
            "number list -> options offered",
            "number list -> minimum 3.5",
        ),
        OFFER.replace("number list -> options offered", "number list -> length 3"),
        "spec annual_return\ndata discount: ratio -> precision 0.01".into(),
        "spec annual_return\ndata length: number -> length 3".into(),
        "spec annual_return\ndata rate: number -> precision 0".into(),
        "spec annual_return\ndata band: number range -> options 1...4 -> default 1...5".into(),
    ] {
        assert!(
            matches!(artifact(&invalid), Err(Error::Source { .. })),
            "expected a located error for {invalid}"
        );
    }
}

#[test]
fn a_small_precision_step_stays_exact() {
    let source = "spec annual_return
data margin: number -> precision 0.000000000000000000000000000000000000001 -> default 2.5
rule result: margin * 2";
    let p = load(artifact(source).expect("exact precision step"));
    let a = p.evaluate(Input::default()).expect("margin");
    assert_eq!(integer(&a, label(&p, "result")), 5);
}

#[test]
fn an_imported_minimum_uses_the_declaring_exchange_rate() {
    use crate::runtime::eval::request::ReqFactor;
    let src = "spec pricing
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data charge: money -> minimum 5 gbp
spec annual_return
uses shop: pricing
data billed: shop.charge
rule result: billed as shop.money.eur as number";
    let p = load(artifact(src).expect("shop minimum"));
    let shop = [Segment::Application("shop".into())];
    let (measure, unit) = p
        .sources()
        .definitions
        .iter()
        .flat_map(|d| &d.sizes)
        .find_map(|(&k, v)| (v.name == "eur").then_some(k))
        .expect("euro");
    for rate in [None, Some(2), Some(3)] {
        let mut input = Input::default();
        input.paths.push(p.key(&shop).expect("shop"));
        input.supply(
            p.key(&[Segment::Member("billed".into())]).expect("invoice"),
            ReqVal::Amount(
                from_i64(12),
                vec![ReqFactor {
                    path: 0,
                    measure,
                    unit,
                    exponent: 1,
                }],
            ),
        );
        let rate_path = [
            Segment::Application("shop".into()),
            Segment::Member("rate".into()),
        ];
        if let Some(rate) = rate {
            input.supply(
                p.key(&rate_path).expect("exchange rate"),
                ReqVal::Num(from_i64(rate)),
            );
        }
        let answer = p.evaluate(input).expect("invoice");
        let rule = label(&p, "result");
        let sources = answer.violations(rule).unwrap().expect("charge");
        match rate {
            None => {
                assert_eq!(sources.len(), 1);
                assert_eq!(sources[0].path, rate_path);
                assert!(matches!(sources[0].requirement, Req::Present));
            }
            Some(2) => assert_eq!(integer(&answer, rule), 12),
            Some(_) => {
                assert_eq!(sources.len(), 1);
                assert_eq!(sources[0].path, [Segment::Member("billed".into())]);
                assert!(matches!(
                    sources[0].requirement,
                    Req::Stated(crate::runtime::goal::MINIMUM, _)
                ));
            }
        }
    }
}

#[test]
fn declared_ratio_units_scale_literals_only() {
    let source = "spec annual_return
data fee: ratio -> unit basis_point: 10000 -> minimum 20 basis_point -> default 50 basis_point
rule points: (fee as basis_point as number) * 10000
rule percent: (25% as percent as number) * 100
rule converted: (0.25 as basis_point as number) * 10000
rule spread: ((10 basis_point...60 basis_point) as basis_point as number) * 10000
rule direct: ((10 basis_point...60 basis_point) as number) * 10000";
    let p = load(artifact(source).expect("fees"));
    let a = p.evaluate(Input::default()).expect("fees");
    for (name, expected) in [
        ("points", 50),
        ("percent", 25),
        ("converted", 2500),
        ("spread", 50),
        ("direct", 50),
    ] {
        assert_eq!(integer(&a, label(&p, name)), expected);
    }
}

#[test]
fn qualified_ratio_units_and_inherited_bounds_use_the_declaring_scale() {
    let source = "spec pricing
data fee: ratio -> unit point: 10000 -> minimum 10 point
spec annual_return
uses shop: pricing
data discount: ratio -> unit point: 100
data commission: shop.fee -> default 1%
rule amount: (commission as shop.fee.point as number) * 10000
rule surcharge: (50 shop.point as number) * 10000
rule discount_amount: (50 discount.point as number) * 100";
    let p = load(artifact(source).expect("fees"));
    let a = p.evaluate(Input::default()).expect("fees");
    assert_eq!(integer(&a, label(&p, "amount")), 100);
    assert_eq!(integer(&a, label(&p, "surcharge")), 50);
    assert_eq!(integer(&a, label(&p, "discount_amount")), 50);
    assert!(matches!(
        artifact(&source.replace("50 shop.point", "50 point")),
        Err(Error::Source { .. })
    ));
}

#[test]
fn only_positive_literal_factors_can_declare_ratio_units() {
    for declaration in [
        "ratio -> unit point: 0",
        "ratio -> unit point: factor",
        "ratio -> unit point: 100 -> unit point: 10000",
        "number -> unit point: 100",
    ] {
        let source = format!("spec annual_return\ndata factor: 100\ndata fee: {declaration}");
        assert!(
            matches!(artifact(&source), Err(Error::Source { .. })),
            "expected a located error for {declaration}"
        );
    }
}

#[test]
fn selected_parent_applies_only_the_active_bounds_before_child_checks() {
    let source = "spec pricing
data units: number -> minimum 2
spec pricing 2025
data minimum_units: number -> minimum 8
data units: minimum_units -> maximum 12
spec annual_return
data filed: date
uses shop: pricing -> effective filed
data sample: shop.units -> maximum 10
rule amount: sample";
    let p = load_saved(
        &artifact(source)
            .expect("pricing schedule")
            .into_bytes()
            .expect("save"),
    );
    let amount = label(&p, "amount");
    let field = [Segment::Member("sample".into())];
    let filed = [Segment::Member("filed".into())];
    for (year, n, goal) in [
        (2024, 5, None),
        (2025, 5, Some(crate::runtime::goal::MINIMUM)),
        (2025, 9, None),
        (2025, 11, Some(crate::runtime::goal::MAXIMUM)),
    ] {
        let mut input = Input::default();
        input.supply_instant(p.key(&filed).expect("filed"), date(year, 1));
        input.supply(p.key(&field).expect("quantity"), ReqVal::Num(from_i64(n)));
        let a = p.evaluate(input).expect("price");
        if let Some(goal) = goal {
            let failures = a.violations(amount).unwrap().expect("quantity");
            assert_eq!(failures.len(), 1);
            assert_eq!(failures[0].path, field);
            assert!(matches!(failures[0].requirement, Req::Stated(id,_) if *id==goal));
        } else {
            assert_eq!(integer(&a, amount), i128::from(n));
        }
    }
    let mut input = Input::default();
    input.supply(p.key(&field).expect("quantity"), ReqVal::Num(from_i64(5)));
    let a = p.evaluate(input).expect("unknown filing");
    assert_eq!(
        a.violations(amount).unwrap().expect("filing")[0].path,
        filed
    );
    assert!(matches!(
        artifact(&source.replace(
            "data units: minimum_units -> maximum 12",
            "data units: text"
        )),
        Err(Error::Source { .. })
    ));
}

#[test]
fn selected_parent_options_may_use_a_rule_absent_from_other_versions() {
    let source = "spec pricing
data units: number -> options 1, 2
spec pricing 2025
data tier: number -> default 3
rule offered: number list -> add tier, 4
data units: number -> options offered
spec annual_return
data filed: date
uses shop: pricing -> effective filed
data samples: shop.units list
rule amount: samples -> sum";
    let p = load(artifact(source).expect("selected offers"));
    for (year, n, accept) in [
        (2024, 2, true),
        (2025, 2, false),
        (2025, 3, true),
        (2024, 3, false),
    ] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("filed".into())]).expect("filing"),
            date(year, 1),
        );
        let path = [Segment::Member("samples".into())];
        input.values.push(ReqVal::Num(from_i64(n)));
        input.supply(
            p.key(&path).expect("samples"),
            ReqVal::List(vec![input.values.len() - 1]),
        );
        let a = p.evaluate(input).expect("invoice");
        let amount = label(&p, "amount");
        if accept {
            assert!(
                a.violations(amount).unwrap().expect("amount").is_empty(),
                "{year} {n} {:?}",
                a.violations(amount).unwrap().expect("amount")[0].path
            );
            assert_eq!(integer(&a, amount), i128::from(n));
        } else {
            let failures = a.violations(amount).unwrap().expect("offer");
            assert_eq!(failures[0].path, path);
            assert!(matches!(
                failures[0].requirement,
                Req::Stated(crate::runtime::goal::OPTIONS, _)
            ));
        }
    }
}

#[test]
fn selected_parent_amounts_read_only_the_active_versions_local_units() {
    let source = "spec pricing
data money: measure -> unit eur: 1
data fee: money -> minimum 5 eur
spec pricing 2025
data rate: number -> default 2
data currency: measure -> unit eur: 1 -> unit gbp: rate
data fee: currency -> minimum 5 gbp
spec annual_return
data filed: date
uses shop: pricing -> effective filed
data price: shop.fee -> default 8 shop.eur
rule total: price as shop.eur as number";
    let p = load(artifact(source).expect("local bounds"));
    for year in [2024, 2026] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("filed".into())]).expect("filing"),
            date(year, 1),
        );
        let a = p.evaluate(input).expect("price");
        let total = label(&p, "total");
        if year == 2024 {
            assert_eq!(integer(&a, total), 8);
        } else {
            let failures = a.violations(total).unwrap().expect("fee");
            assert_eq!(failures[0].path, [Segment::Member("price".into())]);
            assert!(matches!(
                failures[0].requirement,
                Req::Stated(crate::runtime::goal::MINIMUM, _)
            ));
        }
    }
}

#[test]
fn strict_bounds_exclude_equality_and_preserve_inclusive_bounds() {
    use crate::{data, Engine, Requirement};
    let mut engine = Engine::new();
    engine
        .load(
            "spec admission
data age: number -> above 18 -> below 65
data years: number -> minimum 18 -> maximum 65
rule eligible_age: age
rule service: years",
        )
        .unwrap();
    let plan = engine.plan("admission").unwrap();
    for (age, expected) in [
        (17, Some(Requirement::Above)),
        (18, Some(Requirement::Above)),
        (19, None),
        (64, None),
        (65, Some(Requirement::Below)),
        (66, Some(Requirement::Below)),
    ] {
        let answer = plan
            .evaluate("2026", "2026", data! {"age":age,"years":age})
            .unwrap();
        assert_eq!(
            answer["eligible_age"]
                .violations()
                .first()
                .map(|v| &v.requirement),
            expected.as_ref()
        );
        assert_eq!(
            answer["service"].value().is_some(),
            (18..=65).contains(&age)
        );
    }
}

#[test]
fn strict_bounds_check_samples_and_empty_intersections() {
    for declaration in [
        "number -> above 4 -> maximum 4",
        "number -> minimum 4 -> below 4",
        "number -> above 4 -> below 4",
        "number -> above 4 -> default 4",
        "number -> below 4 -> option 4",
        "number -> below 4 -> suggest 4",
        "date -> above 2025-01-01 -> default 2025-01-01",
        "number range -> below 0",
        "number range -> lower 1 -> upper 5 -> above 4",
        "number range -> above 4 -> maximum 4",
        "number range -> below 4 -> default 1...5",
    ] {
        let source =
            format!("spec annual_return\ndata payment: {declaration}\nrule result: payment");
        assert!(
            matches!(artifact(&source), Err(Error::Source { .. })),
            "{declaration}"
        );
    }
}

#[test]
fn saved_strict_ranges_check_width_independently_of_inherited_endpoints() {
    use crate::runtime::goal;
    let source = "spec annual_return
data score: number -> above 0 -> below 100
data band: score range -> above 5 -> below 10
rule result: band as number";
    let p = load_saved(&artifact(source).unwrap().into_bytes().unwrap());
    for (lo, hi, expected) in [
        (0, 7, Some(goal::LOWER_EXCLUSIVE)),
        (93, 100, Some(goal::UPPER_EXCLUSIVE)),
        (1, 6, Some(goal::ABOVE)),
        (1, 11, Some(goal::BELOW)),
        (1, 8, None),
    ] {
        let mut input = Input::default();
        input
            .values
            .extend([ReqVal::Num(from_i64(lo)), ReqVal::Num(from_i64(hi))]);
        input.supply(
            p.key(&[Segment::Member("band".into())]).unwrap(),
            ReqVal::Range(0, 1),
        );
        let answer = p.evaluate(input).unwrap();
        let rule = label(&p, "result");
        if let Some(goal) = expected {
            assert!(
                matches!(answer.violations(rule).unwrap().unwrap()[0].requirement,Req::Stated(g,_) if *g == goal)
            );
        } else {
            assert_eq!(integer(&answer, rule), 7);
        }
    }
}

#[test]
fn format_two_message_ids_are_not_strict_bounds() {
    let source = r#"spec annual_return
rule result: veto "Return is closed""#;
    let mut doc: serde_json::Value =
        serde_json::from_slice(&artifact(source).unwrap().into_bytes().unwrap()).unwrap();
    doc["format"] = 2.into();
    for expr in doc["expressions"].as_array_mut().unwrap() {
        if let Some(args) = expr.get_mut("Violate") {
            if args[0] == crate::runtime::goal::FIRST_MESSAGE {
                args[0] = 17.into();
            }
        }
    }
    let p = load_saved(&serde_json::to_vec(&doc).unwrap());
    let a = p.evaluate(Input::default()).unwrap();
    assert_eq!(
        a.violations(label(&p, "result")).unwrap().unwrap()[0].message,
        Some("Return is closed")
    );
}
