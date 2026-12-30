use super::*;
use crate::runtime::ir::syntax::Op;

const QUOTE: &str = "spec annual_return
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
  -> unit lot: 100 gbp
data distance: measure
  -> unit meter: 1
data price: measure
  -> unit wholesale: 10 sterling
  -> unit sterling: gbp / meter
  -> unit retail: eur / meter
data exposure: measure
  -> unit position: sterling * meter^2
  -> unit reference: eur * meter
rule traded: 2 lot as eur as number
rule sale: 3 wholesale as retail as number
rule result: 4 position as reference as number";

#[test]
fn aliases_and_expanded_products_read_the_original_rate() {
    let plan = load_saved(
        &artifact(QUOTE)
            .expect("price table")
            .into_bytes()
            .expect("save"),
    );
    let path = [Segment::Member("rate".into())];
    for rate in [None, Some(0), Some(-2), Some(3)] {
        let mut input = Input::default();
        if let Some(n) = rate {
            input.supply(plan.key(&path).expect("rate"), ReqVal::Num(from_i64(n)));
        }
        let answer = plan.evaluate(input).expect("quote");
        for (name, expected) in [("traded", 600), ("sale", 90), ("result", 12)] {
            let rule = label(&plan, name);
            if rate == Some(3) {
                assert_eq!(integer(&answer, rule), expected);
                continue;
            }
            let sources = answer.violations(rule).unwrap().expect("rule");
            let [source] = sources.as_slice() else {
                panic!("one rate source")
            };
            if rate.is_none() {
                assert!(matches!(source.requirement, Req::Present));
                assert_eq!(source.path, path);
            } else {
                let Req::ScalePositive(m, u, _) = source.requirement else {
                    panic!("nonpositive rate")
                };
                assert_eq!(plan.sources().definitions[0].sizes[&(*m, *u)].name, "gbp");
                assert!(source.path.is_empty());
            }
        }
    }
}

#[test]
fn rate_quotients_keep_both_rates_in_written_order() {
    let src = "spec exchange
data ask: number
data bid: number
data money: measure
  -> unit eur: 1
  -> unit gbp: ask
  -> unit usd: bid
spec annual_return
uses purchase: exchange
uses sale: exchange
data distance: measure
  -> unit meter: 1
data adjusted: measure
  -> unit cross: sale.gbp / sale.usd * meter
  -> unit same_rate: purchase.gbp / purchase.gbp * meter
  -> unit nominal: 1 meter
rule result: 6 cross as nominal as number
rule unchanged: 6 same_rate as nominal as number";
    let p = load(artifact(src).expect("cross rates"));
    let path = |name: &str, rate: &str| {
        [
            Segment::Application(name.into()),
            Segment::Member(rate.into()),
        ]
    };
    let a = p.evaluate(Input::default()).expect("open rates");
    let result = label(&p, "result");
    let unchanged = label(&p, "unchanged");
    let sources = a.violations(result).unwrap().expect("cross");
    assert_eq!(sources.len(), 2);
    assert_eq!(sources[0].path, path("sale", "ask"));
    assert_eq!(sources[1].path, path("sale", "bid"));
    assert_eq!(
        a.violations(unchanged).unwrap().expect("same rate")[0].path,
        path("purchase", "ask")
    );
    let mut input = Input::default();
    for (name, rate, n) in [
        ("sale", "ask", 3),
        ("sale", "bid", 2),
        ("purchase", "ask", 4),
    ] {
        input.supply(
            p.key(&path(name, rate)).expect("rate"),
            ReqVal::Num(from_i64(n)),
        );
    }
    let a = p.evaluate(input).expect("supplied rates");
    assert_eq!(integer(&a, result), 9);
    assert_eq!(integer(&a, unchanged), 6);
    let separate = src.replace("sale.usd", "purchase.usd").replace(
        "  -> unit nominal:",
        "  -> unit paired: 2 cross\n  -> unit nominal:",
    );
    let separate = format!("{separate}\nrule scaled: 6 paired as nominal as number");
    let separate = load(artifact(&separate).expect("two instances"));
    let result = label(&separate, "result");
    let open = separate.evaluate(Input::default()).expect("open rates");
    let sources = open.violations(result).unwrap().expect("both instances");
    assert_eq!(sources.len(), 2);
    assert_eq!(sources[0].path, path("sale", "ask"));
    assert_eq!(sources[1].path, path("purchase", "bid"));
    let mut input = Input::default();
    for (name, rate, n) in [("sale", "ask", 4), ("purchase", "bid", 2)] {
        input.supply(
            separate.key(&path(name, rate)).expect("rate"),
            ReqVal::Num(from_i64(n)),
        );
    }
    let a = separate.evaluate(input).expect("cross");
    assert_eq!(integer(&a, result), 12);
    assert_eq!(integer(&a, label(&separate, "scaled")), 24);
    let mut invalid = Input::default();
    for (name, rate, n) in [("sale", "ask", 2), ("purchase", "bid", 0)] {
        invalid.supply(
            separate.key(&path(name, rate)).expect("rate"),
            ReqVal::Num(from_i64(n)),
        );
    }
    let invalid = separate.evaluate(invalid).expect("refused rate");
    let failures = invalid.violations(result).unwrap().expect("cross");
    assert_eq!(failures.len(), 1);
    assert_eq!(failures[0].path, [Segment::Application("purchase".into())]);
    assert!(matches!(failures[0].requirement, Req::ScalePositive(..)));
    let other_scale = load(artifact(&src.replace("meter: 1", "meter: 2")).expect("non-unit basis"));
    let missing = other_scale.evaluate(Input::default()).expect("open rates");
    let failures = missing
        .violations(label(&other_scale, "result"))
        .unwrap()
        .expect("cross");
    assert_eq!(failures.len(), 2);
    assert_eq!(failures[0].path, path("sale", "ask"));
    assert_eq!(failures[1].path, path("sale", "bid"));
}

#[test]
fn bare_alias_cycles_report_each_declaration() {
    let src = "spec annual_return
data money: measure
  -> unit eur: 1
  -> unit sterling: gbp
  -> unit gbp: sterling
rule result: 2 eur";
    let Err(Error::Cycle(spans)) = artifact(src) else {
        panic!("alias cycle")
    };
    assert_eq!(spans.len(), 2);
    for (span, name) in spans.iter().zip(["sterling:", "gbp:"]) {
        assert!(src[span.start..span.end].contains(name));
    }
}

#[test]
fn nested_powers_raise_the_coefficient_with_the_unit() {
    let src = "spec annual_return
data distance: measure
  -> unit meter: 1
data area: measure
  -> unit plot: 2.5 meter^2
data moment: measure
  -> unit double_plot: 4 plot^2
  -> unit fourth: meter^4
rule result: 3 double_plot as fourth as number";
    let p = load(artifact(src).expect("moments"));
    let answer = p.evaluate(Input::default()).expect("moment of area");
    assert_eq!(integer(&answer, label(&p, "result")), 75);
}

#[test]
fn inverse_factors_cannot_erase_the_first_exact_limit_failure() {
    let src = "spec annual_return
data distance: measure
  -> unit meter: 1
  -> unit astronomical: 10000000000000000000000000000
data volume: measure
  -> unit block: astronomical^64
data length: measure
  -> unit span: block^8 / block^8 * meter
rule result: 1 span";
    let p = load(artifact(src).expect("power"));
    let answer = p.evaluate(Input::default()).expect("bounded computation");
    let failures = answer
        .violations(label(&p, "result"))
        .unwrap()
        .expect("span");
    assert_eq!(failures.len(), 1);
    assert!(matches!(
        failures[0].requirement,
        Req::WithinExactLimit(Op::Pow)
    ));
    let overflowing_product = src.replace("block^8 /", "block^4 * block^4 /");
    let p = load(artifact(&overflowing_product).expect("product"));
    let answer = p.evaluate(Input::default()).expect("bounded computation");
    let failures = answer
        .violations(label(&p, "result"))
        .unwrap()
        .expect("span");
    assert_eq!(failures.len(), 1);
    assert!(matches!(
        failures[0].requirement,
        Req::WithinExactLimit(Op::Mul)
    ));
    let mixed = src.replace("rule result", "  -> unit standard: 1 meter\nrule result");
    let p = load(artifact(&mixed).expect("different factors"));
    let answer = p.evaluate(Input::default()).expect("preserved power");
    let failures = answer
        .violations(label(&p, "result"))
        .unwrap()
        .expect("span");
    assert_eq!(failures.len(), 1);
    assert!(matches!(
        failures[0].requirement,
        Req::WithinExactLimit(Op::Pow)
    ));
    let p = load(artifact(&mixed.replace("meter: 1", "meter: 2")).expect("private basis"));
    let answer = p.evaluate(Input::default()).expect("original power");
    let failures = answer
        .violations(label(&p, "result"))
        .unwrap()
        .expect("span");
    assert_eq!(failures.len(), 1);
    assert!(matches!(
        failures[0].requirement,
        Req::WithinExactLimit(Op::Pow)
    ));
}

#[test]
fn an_alias_uses_the_absolute_rate_even_when_the_literal_unit_is_not_one() {
    let source = QUOTE.replace("eur: 1", "eur: 2");
    let plan = load(artifact(&source).expect("non-unit basis"));
    let mut input = Input::default();
    input.supply(
        plan.key(&[Segment::Member("rate".into())]).expect("rate"),
        ReqVal::Num(from_i64(3)),
    );
    let answer = plan.evaluate(input).expect("rate");
    assert_eq!(integer(&answer, label(&plan, "traded")), 300);
}

#[test]
fn reciprocal_alias_coefficients_preserve_an_intermediate_multiplication_failure() {
    use crate::runtime::math::{
        naturals::{from_u64, power_of_two},
        rationals::ratio,
    };
    let src = QUOTE
        .replace("10 sterling", "0.5 doubled\n  -> unit doubled: 2 sterling")
        .replace("3 wholesale", "1 wholesale");
    let p = load_saved(
        &artifact(&src)
            .expect("alias chain")
            .into_bytes()
            .expect("save"),
    );
    let key = p.key(&[Segment::Member("rate".into())]).expect("rate");
    let mut input = Input::default();
    input.supply(
        key,
        ReqVal::Num(ratio(false, power_of_two(32767), from_u64(1))),
    );
    let answer = p.evaluate(input).expect("largest binary power");
    let failures = answer.violations(label(&p, "sale")).unwrap().expect("sale");
    assert_eq!(failures.len(), 1);
    assert!(matches!(
        failures[0].requirement,
        Req::WithinExactLimit(Op::Mul)
    ));
    assert!(failures[0].path.is_empty());
}

#[test]
fn nested_imported_rates_keep_their_declaring_instance() {
    let source = "spec exchange
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
spec annual_return
uses purchase: exchange
uses sale: exchange
data distance: measure
  -> unit meter: 1
data price: measure
  -> unit wholesale: 10 sale.gbp / meter
data exposure: measure
  -> unit position: wholesale * meter^2
  -> unit reference: purchase.eur * meter
rule result: 3 position as reference as number";
    let p = load(artifact(source).expect("imported basis"));
    let rule = label(&p, "result");
    let path = [
        Segment::Application("sale".into()),
        Segment::Member("rate".into()),
    ];
    let answer = p.evaluate(Input::default()).expect("no rates");
    let failures = answer.violations(rule).unwrap().expect("position");
    assert_eq!(failures.len(), 1);
    assert_eq!(failures[0].path, path);
    let mut input = Input::default();
    input.supply(p.key(&path).expect("sale rate"), ReqVal::Num(from_i64(3)));
    let answer = p.evaluate(input).expect("sale");
    assert_eq!(integer(&answer, rule), 90);
}

const WEIGHTED: &str = "spec exchange
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
spec annual_return
uses east: exchange
uses west: exchange
uses central: exchange
data exposure: measure
  -> unit weighted: west.gbp * east.gbp * central.gbp^2
  -> unit reference: east.eur^4
rule result: 1 weighted as reference as number";

#[test]
fn three_instances_read_all_sizes_in_order_before_arithmetic() {
    use crate::runtime::math::{
        naturals::{from_u64, power_of_two},
        rationals::{ratio, same},
    };
    let p = load_saved(
        &artifact(WEIGHTED)
            .expect("multi-instance product")
            .into_bytes()
            .expect("save"),
    );
    let rule = label(&p, "result");
    let path = |name: &str| {
        [
            Segment::Application(name.into()),
            Segment::Member("rate".into()),
        ]
    };
    let input = |rates: Vec<_>| {
        let mut input = Input::default();
        for (name, n) in ["west", "east", "central"].into_iter().zip(rates) {
            input.supply(p.key(&path(name)).expect("rate"), ReqVal::Num(n));
        }
        input
    };
    let answer = p.evaluate(Input::default()).expect("open rates");
    let sources = answer.violations(rule).unwrap().expect("exposure");
    assert_eq!(sources.len(), 3);
    for (source, name) in sources.iter().zip(["west", "east", "central"]) {
        assert_eq!(source.path, path(name));
        assert!(matches!(source.requirement, Req::Present));
    }
    let huge = || ratio(false, power_of_two(32767), from_u64(1));
    let answer = p
        .evaluate(input(vec![huge(), from_i64(2)]))
        .expect("missing third rate");
    let sources = answer.violations(rule).unwrap().expect("exposure");
    assert_eq!(sources.len(), 1);
    assert_eq!(sources[0].path, path("central"));
    assert!(matches!(sources[0].requirement, Req::Present));
    let answer = p
        .evaluate(input(vec![huge(), from_i64(2), from_i64(0)]))
        .expect("invalid third rate");
    let sources = answer.violations(rule).unwrap().expect("exposure");
    assert_eq!(sources.len(), 1);
    assert_eq!(sources[0].path, [Segment::Application("central".into())]);
    assert!(matches!(sources[0].requirement, Req::ScalePositive(..)));

    let answer = p
        .evaluate(input(vec![huge(), from_i64(2), huge()]))
        .expect("early multiplication");
    let sources = answer.violations(rule).unwrap().expect("exposure");
    assert_eq!(sources.len(), 1);
    assert!(matches!(
        sources[0].requirement,
        Req::WithinExactLimit(Op::Mul)
    ));
    assert!(sources[0].path.is_empty());

    let answer = p
        .evaluate(input(vec![from_i64(1), from_i64(2), huge()]))
        .expect("late power");
    let sources = answer.violations(rule).unwrap().expect("exposure");
    assert_eq!(sources.len(), 1);
    assert!(matches!(
        sources[0].requirement,
        Req::WithinExactLimit(Op::Pow)
    ));
    assert!(sources[0].path.is_empty());

    let answer = p
        .evaluate(input(vec![huge(), from_i64(1), from_i64(1)]))
        .expect("largest binary power");
    let Some(Outcome::Val(value)) = answer.outcome(rule) else {
        panic!("exact product")
    };
    assert!(same(
        &num_of(answer.heap(), value).expect("exposure"),
        &huge()
    ));
    let answer = p
        .evaluate(input(vec![from_i64(2), from_i64(3), from_i64(4)]))
        .expect("three rates");
    assert_eq!(integer(&answer, rule), 96);
}

#[test]
fn negative_powers_across_instances_use_the_written_exponent() {
    let source = WEIGHTED
        .replace("east.gbp * central.gbp^2", "east.gbp^3 / central.gbp^2")
        .replace("east.eur^4", "east.eur^2");
    let p = load(artifact(&source).expect("inverse square"));
    let mut input = Input::default();
    for (name, n) in [("west", 2), ("east", 6), ("central", 4)] {
        let key = p
            .key(&[
                Segment::Application(name.into()),
                Segment::Member("rate".into()),
            ])
            .expect("rate");
        input.supply(key, ReqVal::Num(from_i64(n)));
    }
    let answer = p.evaluate(input).expect("three rates");
    assert_eq!(integer(&answer, label(&p, "result")), 27);
}

#[test]
fn private_unit_basis_does_not_change_the_caller_unit_table() {
    use crate::runtime::eval::request::ReqFactor;
    let src = "spec annual_return
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
data distance: measure
  -> unit meter: 2
data duration: measure
  -> unit minute: 60
data adjusted: measure
  -> unit crossed: gbp / gbp * meter
  -> unit nominal: 1 meter
data requested: distance -> default 1 meter
rule result: 3 crossed as nominal as number
rule reading: requested as meter as number
rule currency: 1 eur as eur as number";
    let compiled = artifact(src).expect("adjusted distance");
    let sizes = &compiled.sources.definitions[0].sizes;
    let private = sizes
        .iter()
        .filter(|(_, decl)| decl.name.starts_with(crate::runtime::BASIS_PREFIX))
        .map(|(&key, _)| key)
        .collect::<Vec<_>>();
    let &[basis] = private.as_slice() else {
        panic!("one hidden basis")
    };
    let meter = sizes
        .iter()
        .find_map(|(&key, decl)| (decl.name == "meter").then_some(key))
        .expect("meter");
    assert_eq!(basis.0, meter.0);
    let p = load_saved(&compiled.into_bytes().expect("save"));
    let names = &p.sources().definitions[0].sizes;
    let baseline = load(artifact(&src.replace("meter: 2", "meter: 1")).expect("literal basis"));
    assert!(names
        .iter()
        .map(|(key, decl)| (key, &decl.name))
        .eq(baseline.sources().definitions[0]
            .sizes
            .iter()
            .map(|(key, decl)| (key, &decl.name))));
    assert!(names.contains_key(&meter));
    assert!(!names.contains_key(&basis));
    let input = |(measure, unit)| {
        let mut input = Input::default();
        input.paths.push(vec![]);
        input.supply(
            p.key(&[Segment::Member("requested".into())])
                .expect("distance"),
            ReqVal::Amount(
                from_i64(5),
                vec![ReqFactor {
                    path: 0,
                    measure,
                    unit,
                    exponent: 1,
                }],
            ),
        );
        input.supply(
            p.key(&[Segment::Member("rate".into())]).expect("rate"),
            ReqVal::Num(from_i64(2)),
        );
        input
    };
    assert!(matches!(
        p.evaluate(input(basis)),
        Err(RequestError::InvalidValue(0))
    ));
    let mut answer = p.evaluate(input(meter)).expect("public unit");
    assert_eq!(integer(&answer, label(&p, "reading")), 5);
    assert_eq!(integer(&answer, label(&p, "result")), 3);
    let currency = answer
        .trace(label(&p, "currency"))
        .unwrap()
        .expect("unrelated currency");
    assert!(currency
        .iter()
        .flat_map(|step| &step.origins)
        .all(|origin| origin.declaration != "distance"));
    let trace = answer.trace(label(&p, "result")).unwrap().expect("trace");
    assert!(trace
        .iter()
        .flat_map(|step| &step.origins)
        .all(|origin| !origin.declaration.starts_with(crate::runtime::BASIS_PREFIX)));
    assert!(trace
        .iter()
        .flat_map(|step| &step.origins)
        .any(|origin| origin.declaration == "distance"));
}

#[test]
fn private_basis_preserves_the_largest_binary_denominator() {
    use crate::runtime::math::{
        naturals::{from_u64, power_of_two},
        rationals::{ratio, same},
    };
    let src = WEIGHTED
        .replace("eur: 1", "eur: 2")
        .replace("1 weighted as reference as number", "1 weighted");
    let p = load_saved(
        &artifact(&src)
            .expect("multi-instance product")
            .into_bytes()
            .expect("save"),
    );
    let smallest = ratio(false, from_u64(1), power_of_two(32767));
    let mut input = Input::default();
    for (name, n) in [
        ("west", smallest.clone()),
        ("east", from_i64(1)),
        ("central", from_i64(1)),
    ] {
        let key = p
            .key(&[
                Segment::Application(name.into()),
                Segment::Member("rate".into()),
            ])
            .expect("rate");
        input.supply(key, ReqVal::Num(n));
    }
    let answer = p.evaluate(input).expect("exact amount");
    let Some(Outcome::Val(amount)) = answer.outcome(label(&p, "result")) else {
        panic!("exact product")
    };
    assert!(same(
        &num_of(answer.heap(), amount).expect("exposure"),
        &smallest
    ));
}

#[test]
fn amount_literals_keep_the_import_path_and_reject_independent_bare_rates() {
    let source = "spec pricing
data rate: number
data money: measure
  -> unit eur: 1
  -> unit gbp: rate
spec invoice
uses shop: pricing
data currency: shop.money
spec annual_return
uses first_bill: invoice
uses second_bill: invoice
rule total: (3 first_bill.shop.money.gbp + 2 second_bill.shop.gbp) as eur as number";
    let p = load(artifact(source).expect("two stores"));
    let total = label(&p, "total");
    let path = |name: &str| {
        [
            Segment::Application(name.into()),
            Segment::Application("shop".into()),
            Segment::Member("rate".into()),
        ]
    };
    let invoice = |p: &ExecutionPlan, rates: &[(&str, i64)]| {
        let mut input = Input::default();
        for &(name, rate) in rates {
            input.supply(
                p.key(&path(name)).expect("rate"),
                ReqVal::Num(from_i64(rate)),
            );
        }
        input
    };
    let rates = [("first_bill", 2), ("second_bill", 5)];
    for (i, (name, _)) in rates.iter().enumerate() {
        let sources = p.evaluate(invoice(&p, &rates[..i])).expect("open invoice");
        assert_eq!(
            sources.violations(total).unwrap().expect("missing rates")[0].path,
            path(name)
        );
    }
    assert_eq!(
        integer(&p.evaluate(invoice(&p, &rates)).expect("total"), total),
        16
    );
    let ambiguous = source.replace("first_bill.shop.money.gbp", "gbp");
    let Err(Error::Source(issue)) = artifact(&ambiguous) else {
        panic!("expected ambiguous unit")
    };
    let message = issue.message;
    assert!(message.contains("first_bill.shop.money.gbp"));
    assert!(message.contains("second_bill.shop.money.gbp"));
    let single = ambiguous
        .replace("uses second_bill: invoice\n", "")
        .replace("second_bill.shop.gbp", "gbp");
    let p = load(artifact(&single).expect("one store"));
    let input = invoice(&p, &[("first_bill", 3)]);
    assert_eq!(
        integer(&p.evaluate(input).expect("total"), label(&p, "total")),
        15
    );
}

const SELECTED_AMOUNT: &str = "spec pricing 2023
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
spec annual_return
data filed: date
uses shop: pricing -> effective filed
rule surcharge: 4 shop.money.gbp as shop.eur as number
rule price: shop.billed as gbp as number
rule local: 4 gbp as eur as number";

#[test]
fn selected_amounts_read_only_the_effective_exchange_rate() {
    let p = load(artifact(SELECTED_AMOUNT).expect("pricing"));
    for (year, rate) in [(2024, 2), (2026, 3)] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("filed".into())])
                .expect("filing date"),
            date(year, 1),
        );
        let answer = p.evaluate(input).expect("invoice");
        assert_eq!(integer(&answer, label(&p, "surcharge")), 4 * rate);
        assert_eq!(integer(&answer, label(&p, "local")), 4 * rate);
        assert_eq!(integer(&answer, label(&p, "price")), 12 / rate);
    }
    let missing = SELECTED_AMOUNT.replace("gbp: rate", "usd: rate");
    let Err(Error::Source(issue)) = artifact(&missing) else {
        panic!("missing selected unit")
    };
    let message = issue.message;
    assert!(
        message.contains("2025") && message.contains("gbp"),
        "{message}"
    );
}

#[test]
fn child_measure_extends_its_parent_without_changing_dimension() {
    let source = "spec annual_return
data bundle: price -> unit dozen: 12 cent
data price: money -> unit cent: 0.01 eur
data money: measure -> unit eur: 1
data bill: money -> default 1 eur
rule total: (bill + 2 bundle.dozen) as price.cent as number";
    let p = load(artifact(source).expect("extended currency"));
    assert_eq!(
        integer(
            &p.evaluate(Input::default()).expect("invoice"),
            label(&p, "total")
        ),
        124
    );
    assert!(matches!(
        artifact(&source.replace("cent: 0.01 eur", "eur: 0.01")),
        Err(Error::Source(_))
    ));
}

#[test]
fn imported_child_measure_preserves_the_original_exchange_rate() {
    let source = "spec pricing
data rate: number
data money: measure -> unit eur: 1 -> unit gbp: rate
spec annual_return
uses shop: pricing
data price: shop.money -> unit penny: 0.01 gbp
rule total: (100 penny + 1 shop.money.gbp + 1 gbp) as price.eur as number";
    let p = load(artifact(source).expect("imported currency"));
    let total = label(&p, "total");
    let path = [
        Segment::Application("shop".into()),
        Segment::Member("rate".into()),
    ];
    let a = p.evaluate(Input::default()).expect("missing rate");
    assert_eq!(a.violations(total).unwrap().expect("rate")[0].path, path);
    for rate in [0, -1, 2] {
        let mut input = Input::default();
        input.supply(p.key(&path).expect("rate"), ReqVal::Num(from_i64(rate)));
        let a = p.evaluate(input).expect("invoice");
        if rate == 2 {
            assert_eq!(integer(&a, total), 6);
        } else {
            let failures = a.violations(total).unwrap().expect("exchange");
            assert!(matches!(failures[0].requirement, Req::ScalePositive(..)));
            assert_eq!(failures[0].path[0], path[0]);
        }
    }
}

#[test]
fn compound_unit_uses_each_selected_version_at_its_original_size() {
    let source = format!(
        "{SELECTED_AMOUNT}
data length: measure -> unit meter: 1
data cost: measure -> unit cost_per_meter: shop.money.gbp / meter
rule total: (2 cost_per_meter * 3 meter) as shop.money.eur as number"
    );
    let p = load(artifact(&source).expect("rate"));
    for (year, expected) in [(2024, 12), (2026, 18)] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("filed".into())])
                .expect("filing date"),
            date(year, 1),
        );
        assert_eq!(
            integer(&p.evaluate(input).expect("cost"), label(&p, "total")),
            expected
        );
    }
}

#[test]
fn imported_child_extends_a_derived_parent_without_losing_its_rate() {
    let source = "spec pricing
data rate: number
data money: measure -> unit eur: 1 -> unit gbp: rate
data length: measure -> unit meter: 1
data cost: measure -> unit cost_per_meter: gbp / meter
spec annual_return
uses shop: pricing
data fee: shop.cost -> unit cost_per_kilometer: 0.001 cost_per_meter
rule total: (1000 cost_per_kilometer * 2 shop.meter) as shop.eur as number";
    let p = load(artifact(source).expect("imported derived price"));
    let total = label(&p, "total");
    let path = [
        Segment::Application("shop".into()),
        Segment::Member("rate".into()),
    ];
    let a = p.evaluate(Input::default()).expect("missing rate");
    assert_eq!(a.violations(total).unwrap().expect("rate")[0].path, path);
    let mut input = Input::default();
    input.supply(p.key(&path).expect("rate"), ReqVal::Num(from_i64(3)));
    assert_eq!(integer(&p.evaluate(input).expect("price"), total), 6);
}

#[test]
fn selected_member_keeps_its_measure_when_the_type_name_changes() {
    let source = SELECTED_AMOUNT
        .replace("shop.money.gbp", "shop.gbp")
        .replace(
            "data money: measure\n  -> unit eur: 1\n  -> unit gbp: rate\ndata billed: money",
            "data currency: measure\n  -> unit eur: 1\n  -> unit gbp: rate\ndata billed: currency",
        );
    let p = load(artifact(&source).expect("renamed measure"));
    for (year, amount) in [(2024, 6), (2026, 4)] {
        let mut input = Input::default();
        input.supply_instant(
            p.key(&[Segment::Member("filed".into())])
                .expect("filing date"),
            date(year, 1),
        );
        assert_eq!(
            integer(&p.evaluate(input).expect("amount"), label(&p, "price")),
            amount
        );
    }
    let missing = source.replace("shop.gbp", "shop.money.gbp");
    let Err(Error::Source(issue)) = artifact(&missing) else {
        panic!("missing selected type")
    };
    let message = issue.message;
    assert!(
        message.contains("2025") && message.contains("money"),
        "{message}"
    );
}

#[test]
fn selected_shorthand_must_be_unambiguous_in_every_version() {
    let source = SELECTED_AMOUNT.replace(
        "data rate: number",
        "data other: measure -> unit gbp: 7\ndata rate: number",
    );
    let Err(Error::Source(issue)) = artifact(&source) else {
        panic!("ambiguous gbp")
    };
    let message = issue.message;
    assert!(
        message.contains("ambiguous") && message.contains("gbp"),
        "{message}"
    );
    let qualified = source
        .replace("as gbp as number", "as shop.money.gbp as number")
        .replace("4 gbp as eur", "4 shop.money.gbp as eur");
    load(artifact(&qualified).expect("qualified unit"));
}

#[test]
fn compound_factors_keep_the_measure_of_each_unit_label() {
    let source = "spec annual_return
data duration: measure
  -> unit second: 1
  -> unit microsecond: 0.000001
  -> unit week: 604800
  -> trait duration
data length: measure
  -> unit meter: 1
  -> unit kilometer: 1000
data money: measure -> unit eur: 1
data rate: measure -> unit eur_per_week: eur/week
data speed: measure -> unit meters_per_second: meter/second
rule cost: (10 eur_per_week * 2 week) as eur as number
rule distance: (3 meters_per_second * 4 second) as meter as number";
    let plan = load_saved(
        &artifact(source)
            .expect("unit dimensions")
            .into_bytes()
            .expect("save"),
    );
    let answer = plan
        .evaluate(Input::default())
        .expect("storage and distance");
    assert_eq!(integer(&answer, label(&plan, "cost")), 20);
    assert_eq!(integer(&answer, label(&plan, "distance")), 12);
}

#[test]
fn elapsed_time_and_ratio_scaling_use_typed_arithmetic() {
    let source = "spec annual_return
uses lemma units
data closed: 2024-01-02T03:30:00Z
rule elapsed: (closed - 2024-01-01T23:30:00Z) as minute as number
rule clock: ((closed as time) - 01:00:00) as minute as number
rule reduced: elapsed * (50% - 25%)";
    let plan = load(artifact(source).expect("typed durations"));
    let answer = plan.evaluate(Input::default()).expect("elapsed time");
    for (name, minutes) in [("elapsed", 240), ("clock", 150), ("reduced", 60)] {
        assert_eq!(integer(&answer, label(&plan, name)), minutes);
    }
}

#[test]
fn invalid_arithmetic_points_to_the_authored_operation() {
    for expression in [
        "true + false",
        "4 + 30%",
        "2 eur mod 3",
        "2 eur ^ rate",
        "2 eur ^ 0.5",
        "2024-01-01T03:30:00Z - 01:00:00",
        "true + 2024-01-01T03:30:00+02:00",
        "true + 2%%",
        "true + 2 permille",
    ] {
        let source = format!("spec annual_return\ndata money: measure -> unit eur: 1\ndata rate: 3\nrule result: {expression}");
        let Err(Error::Source(issue)) = artifact(&source) else {
            panic!("expected a planning error for {expression}");
        };
        let at = issue.source.unwrap();
        assert_eq!(&source[at.start..at.end], expression);
    }
}

#[test]
fn unnamed_dimensions_must_cancel_before_the_result() {
    for expression in [
        "(2 meter * 3 meter) + (4 meter * 5 meter)",
        "2 meter * 3 meter",
    ] {
        let source = format!(
            "spec annual_return\ndata distance: measure -> unit meter: 1\nrule surface: {expression}"
        );
        let Err(Error::Source(issue)) = artifact(&source) else {
            panic!("expected an unnamed result for {expression}");
        };
        let at = issue.source.unwrap();
        let message = issue.message;
        assert_eq!(&source[at.start..at.end], expression);
        assert_eq!(
            message,
            "anonymous intermediate at rule boundary: declare a measure with matching units"
        );
    }
    artifact("spec annual_return\ndata distance: measure -> unit meter: 1\nrule width: (2 meter * 3 meter) / 3 meter").expect("named length");
}
