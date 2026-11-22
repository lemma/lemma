//! Core IR tests, written directly as core terms (phase 1 of `plan-unified-graph-poc.md`).

use std::collections::{BTreeMap, BTreeSet};

use crate::rational::rational_new;

use super::check::{check, CoreErrorKind};
use super::eval::{evaluate, Evaluation, Request, RequestValue, RuleReport};
use super::term::{
    parse_date, DefId, FoldKind, Op, Predicate, ProgramBuilder, Scale, TermId, Type,
};
use super::value::{Outcome, Value, VetoReason};

pub fn number(numer: i64, denom: i64) -> Value {
    Value::Number(rational_new(numer, denom))
}

fn ratio_percent(percent: i64) -> Value {
    Value::Ratio(rational_new(percent, 100))
}

pub fn provided(value: Value) -> RequestValue {
    RequestValue::Value(value)
}

pub fn request(now: &str, data: Vec<(&str, RequestValue)>) -> Request {
    Request {
        now: parse_date(now),
        data: data
            .into_iter()
            .map(|(key, value)| (key.to_string(), value))
            .collect(),
    }
}

pub fn keys(list: &[&str]) -> BTreeSet<String> {
    list.iter().map(|key| key.to_string()).collect()
}

fn run(builder: ProgramBuilder, root: DefId, request: &Request) -> Evaluation {
    let checked = check(builder.finish()).expect("the test program passes the static semantics");
    evaluate(&checked, root, request)
}

pub fn rule<'a>(evaluation: &'a Evaluation, name: &str) -> &'a RuleReport {
    evaluation
        .results
        .iter()
        .find(|result| result.name == name)
        .expect("the test names an existing rule")
}

fn missing(list: &[&str]) -> Outcome {
    Outcome::Veto(VetoReason::Missing(keys(list)))
}

/// `order_discount` from `cli/documentation/reference/readme.md`: last matching branch wins.
fn order_discount() -> (ProgramBuilder, DefId) {
    let mut b = ProgramBuilder::new();
    let spec = b.def("order_discount");
    let quantity = b.param(spec, "quantity", Type::Number, None, vec![]);
    let not_vip = b.boolean(false);
    let is_vip = b.param(spec, "is_vip", Type::Bool, Some(not_vip), vec![]);
    let discount = b.result(spec, "discount");
    let zero = b.percent(0, 1);
    let ten = b.percent(10, 1);
    let twenty = b.percent(20, 1);
    let twenty_five = b.percent(25, 1);
    let n10 = b.number(10, 1);
    let n50 = b.number(50, 1);
    let at_least_10 = b.op(Op::Ge, vec![quantity, n10]);
    let at_least_50 = b.op(Op::Ge, vec![quantity, n50]);
    let body = b.choose(
        zero,
        vec![
            (at_least_10, ten),
            (at_least_50, twenty),
            (is_vip, twenty_five),
        ],
    );
    b.define(discount, body);
    (b, spec)
}

#[test]
fn last_matching_branch_wins() {
    let (b, spec) = order_discount();
    let data = request(
        "2025-01-01",
        vec![
            ("quantity", provided(number(75, 1))),
            ("is_vip", provided(Value::Bool(true))),
        ],
    );
    let evaluation = run(b, spec, &data);
    assert_eq!(
        rule(&evaluation, "discount").outcome,
        Outcome::Val(ratio_percent(25))
    );
}

#[test]
fn missing_condition_asks_for_its_key() {
    let (b, spec) = order_discount();
    let evaluation = run(b, spec, &request("2025-01-01", vec![]));
    let discount = rule(&evaluation, "discount");
    assert_eq!(discount.outcome, missing(&["quantity"]));
    assert_eq!(discount.missing, keys(&["quantity"]));
}

/// `price * quantity unless price is veto then 0` (`CORE.md` 3.2).
pub fn order_line() -> (
    ProgramBuilder,
    DefId,
    super::term::TermId,
    super::term::TermId,
) {
    let mut b = ProgramBuilder::new();
    let spec = b.def("order_line");
    let price = b.param(spec, "price", Type::Number, None, vec![]);
    let quantity = b.param(spec, "quantity", Type::Number, None, vec![]);
    let line_total = b.result(spec, "line_total");
    let product = b.op(Op::Mul, vec![price, quantity]);
    let price_is_veto = b.is_veto(price);
    let zero = b.number(0, 1);
    let body = b.choose(product, vec![(price_is_veto, zero)]);
    b.define(line_total, body);
    (b, spec, product, price_is_veto)
}

#[test]
fn is_veto_catches_missing_data_and_reports_nothing_missing() {
    let (b, spec, _, _) = order_line();
    let evaluation = run(
        b,
        spec,
        &request("2025-01-01", vec![("quantity", provided(number(3, 1)))]),
    );
    let line_total = rule(&evaluation, "line_total");
    assert_eq!(line_total.outcome, Outcome::Val(number(0, 1)));
    assert!(line_total.missing.is_empty());
    assert_eq!(line_total.open, keys(&["price"]));
}

#[test]
fn providing_the_caught_key_changes_the_result() {
    let (b, spec, _, _) = order_line();
    let data = request(
        "2025-01-01",
        vec![
            ("quantity", provided(number(3, 1))),
            ("price", provided(number(2, 1))),
        ],
    );
    let evaluation = run(b, spec, &data);
    assert_eq!(
        rule(&evaluation, "line_total").outcome,
        Outcome::Val(number(6, 1))
    );
}

#[test]
fn demanded_set_holds_the_branch_taken_and_not_the_default() {
    let (b, spec, product, price_is_veto) = order_line();
    let evaluation = run(
        b,
        spec,
        &request("2025-01-01", vec![("quantity", provided(number(3, 1)))]),
    );
    let terms: Vec<_> = evaluation
        .demanded
        .iter()
        .map(|demand| demand.term)
        .collect();
    assert!(terms.contains(&price_is_veto));
    assert!(!terms.contains(&product));
}

#[test]
fn vetoed_rule_asks_for_the_key_that_can_produce_a_value() {
    let mut b = ProgramBuilder::new();
    let spec = b.def("priced");
    let price = b.param(spec, "price", Type::Number, None, vec![]);
    let priced = b.result(spec, "priced");
    let no_price = b.veto(Some("no price"));
    let price_is_veto = b.is_veto(price);
    let has_price = b.op(Op::Not, vec![price_is_veto]);
    let body = b.choose(no_price, vec![(has_price, price)]);
    b.define(priced, body);
    let evaluation = run(b, spec, &request("2025-01-01", vec![]));
    let priced = rule(&evaluation, "priced");
    assert_eq!(
        priced.outcome,
        Outcome::Veto(VetoReason::User(Some("no price".to_string())))
    );
    assert_eq!(priced.missing, keys(&["price"]));
}

#[test]
fn a_definitive_veto_takes_precedence_over_missing_data() {
    let mut b = ProgramBuilder::new();
    let spec = b.def("precedence");
    let a = b.param(spec, "a", Type::Number, None, vec![]);
    let divisor = b.param(spec, "divisor", Type::Number, None, vec![]);
    let total = b.result(spec, "total");
    let one = b.number(1, 1);
    let quotient = b.op(Op::Div, vec![one, divisor]);
    let body = b.op(Op::Add, vec![a, quotient]);
    b.define(total, body);
    let evaluation = run(
        b,
        spec,
        &request("2025-01-01", vec![("divisor", provided(number(0, 1)))]),
    );
    let total = rule(&evaluation, "total");
    assert!(matches!(
        total.outcome,
        Outcome::Veto(VetoReason::Computation(_))
    ));
    assert!(total.missing.is_empty());
}

#[test]
fn and_without_absorbing_operand_asks_for_the_operand_that_could_absorb() {
    let mut b = ProgramBuilder::new();
    let spec = b.def("junction");
    let x = b.param(spec, "x", Type::Bool, None, vec![]);
    let vetoed = b.result(spec, "vetoed");
    let decided = b.result(spec, "decided");
    let veto_a = b.veto(Some("a"));
    let no = b.boolean(false);
    let vetoed_body = b.and(vec![veto_a, x]);
    let decided_body = b.and(vec![no, x]);
    b.define(vetoed, vetoed_body);
    b.define(decided, decided_body);
    let evaluation = run(b, spec, &request("2025-01-01", vec![]));
    let vetoed = rule(&evaluation, "vetoed");
    assert_eq!(
        vetoed.outcome,
        Outcome::Veto(VetoReason::User(Some("a".to_string())))
    );
    assert_eq!(vetoed.missing, keys(&["x"]));
    let decided = rule(&evaluation, "decided");
    assert_eq!(decided.outcome, Outcome::Val(Value::Bool(false)));
    assert!(decided.open.is_empty());
}

pub fn sealing_program() -> (ProgramBuilder, DefId) {
    let mut b = ProgramBuilder::new();
    let inner = b.def("inner");
    let x = b.param(inner, "x", Type::Number, None, vec![]);
    let two = b.number(2, 1);
    let y = b.param(inner, "y", Type::Number, Some(two), vec![]);
    let total = b.result(inner, "total");
    let sum = b.op(Op::Add, vec![x, y]);
    b.define(total, sum);
    let outer = b.def("outer");
    let forty_two = b.number(42, 1);
    let i = b.result(outer, "i");
    let i_body = b.apply(inner, "i", vec![(0, forty_two)]);
    b.define(i, i_body);
    let j = b.result(outer, "j");
    let j_body = b.apply(inner, "j", vec![]);
    b.define(j, j_body);
    let ri = b.result(outer, "ri");
    let ri_body = b.project(i, "total");
    b.define(ri, ri_body);
    let rj = b.result(outer, "rj");
    let rj_body = b.project(j, "total");
    b.define(rj, rj_body);
    (b, outer)
}

#[test]
fn sealed_arguments_and_open_parameters_by_path() {
    let (b, outer) = sealing_program();
    let checked = check(b.finish()).expect("program checks");

    let sealed = evaluate(
        &checked,
        outer,
        &request("2025-01-01", vec![("i.x", provided(number(7, 1)))]),
    );
    assert_eq!(rule(&sealed, "ri").outcome, Outcome::Val(number(44, 1)));
    assert_eq!(rule(&sealed, "rj").outcome, missing(&["j.x"]));
    assert_eq!(rule(&sealed, "rj").missing, keys(&["j.x"]));

    let open = evaluate(
        &checked,
        outer,
        &request(
            "2025-01-01",
            vec![
                ("j.x", provided(number(1, 1))),
                ("j.y", provided(number(5, 1))),
            ],
        ),
    );
    assert_eq!(rule(&open, "rj").outcome, Outcome::Val(number(6, 1)));
}

pub struct Globals {
    pub builder: ProgramBuilder,
    pub rates: DefId,
    pub purchase: DefId,
    pub order: DefId,
    pub order_test: DefId,
    pub global_rates: super::term::ImplicitId,
}

pub fn globals_program() -> Globals {
    let mut b = ProgramBuilder::new();
    let rates = b.def("rates");
    b.param(rates, "usd_per_eur", Type::Number, None, vec![]);
    b.param(rates, "margin", Type::Number, None, vec![]);
    let global_rates = b.global(rates);

    let purchase = b.def("purchase");
    let price = b.param(purchase, "price", Type::Number, None, vec![]);
    let price_usd = b.result(purchase, "price_usd");
    let read_rates = b.implicit(global_rates);
    let usd_per_eur = b.project(read_rates, "usd_per_eur");
    let price_usd_body = b.op(Op::Mul, vec![price, usd_per_eur]);
    b.define(price_usd, price_usd_body);

    let order = b.def("order");
    let hundred = b.number(100, 1);
    let p = b.result(order, "p");
    let p_body = b.apply(purchase, "p", vec![(0, hundred)]);
    b.define(p, p_body);
    let order_total = b.result(order, "total");
    let order_total_body = b.project(p, "price_usd");
    b.define(order_total, order_total_body);

    let order_test = b.def("order_test");
    let rate = b.number(5, 4);
    let outer_margin = b.project(read_rates, "margin");
    let provider = b.apply(rates, "rates", vec![(0, rate), (1, outer_margin)]);
    b.provide(order_test, global_rates, provider);
    let o = b.result(order_test, "o");
    let o_body = b.apply(order, "o", vec![]);
    b.define(o, o_body);
    let test_total = b.result(order_test, "total");
    let test_total_body = b.project(o, "total");
    b.define(test_total, test_total_body);
    let test_margin = b.result(order_test, "margin");
    let test_margin_body = b.project(read_rates, "margin");
    b.define(test_margin, test_margin_body);
    Globals {
        builder: b,
        rates,
        purchase,
        order,
        order_test,
        global_rates,
    }
}

#[test]
fn globals_with_a_provider_and_fields_read_from_outside() {
    let Globals {
        builder,
        order,
        order_test,
        ..
    } = globals_program();
    let checked = check(builder.finish()).expect("program checks");
    let plain = evaluate(
        &checked,
        order,
        &request(
            "2025-01-01",
            vec![("global.rates.usd_per_eur", provided(number(2, 1)))],
        ),
    );
    assert_eq!(rule(&plain, "total").outcome, Outcome::Val(number(200, 1)));

    let provided_rates = evaluate(&checked, order_test, &request("2025-01-01", vec![]));
    assert_eq!(
        rule(&provided_rates, "total").outcome,
        Outcome::Val(number(125, 1))
    );
    assert_eq!(
        rule(&provided_rates, "margin").outcome,
        missing(&["global.rates.margin"])
    );
}

pub fn payroll() -> (ProgramBuilder, DefId) {
    let mut b = ProgramBuilder::new();
    let employee = b.def("employee");
    let money = b.family(employee);
    let eur = b.unit(money, "eur", Scale::Literal(rational_new(1, 1)));
    let salary = b.param(employee, "salary", Type::Measure(money), None, vec![]);
    let bonus = b.result(employee, "bonus");
    let ten_percent = b.percent(10, 1);
    let bonus_body = b.op(Op::Mul, vec![salary, ten_percent]);
    b.define(bonus, bonus_body);

    let payroll = b.def("payroll");
    let staff = b.param(
        payroll,
        "staff",
        Type::List(Box::new(Type::Instance(employee))),
        None,
        vec![],
    );
    let rows = b.rows(staff);
    let row = b.binder("row");
    let row_ref = b.bound(row);
    let row_bonus = b.project(row_ref, "bonus");
    let total = b.fold(FoldKind::Sum, rows, row, row_bonus);
    let total_eur = b.result(payroll, "total_bonus_eur");
    let total_eur_body = b.in_unit(total, money, eur);
    b.define(total_eur, total_eur_body);
    let count = b.result(payroll, "headcount");
    let count_body = b.fold(FoldKind::Count, rows, row, row_bonus);
    b.define(count, count_body);
    let row_salary = b.project(row_ref, "salary");
    let threshold = b.measure(9_200, 1, money, eur, Some(row_ref));
    let above = b.op(Op::Gt, vec![row_salary, threshold]);
    let high_earners = b.filter(rows, row, above);
    let top = b.first(high_earners);
    let top_bonus = b.result(payroll, "top_bonus_eur");
    let top_bonus_value = b.project(top, "bonus");
    let top_bonus_body = b.in_unit(top_bonus_value, money, eur);
    b.define(top_bonus, top_bonus_body);
    (b, payroll)
}

pub fn eur(magnitude: i64) -> RequestValue {
    RequestValue::Measure {
        magnitude: rational_new(magnitude, 1),
        unit: 0,
    }
}

#[test]
fn instance_list_folds_filters_and_rows_by_path() {
    let (b, spec) = payroll();
    let data = request(
        "2025-01-01",
        vec![
            ("staff", RequestValue::Rows(2)),
            ("staff.1.salary", eur(9_000)),
            ("staff.2.salary", eur(9_500)),
        ],
    );
    let evaluation = run(b, spec, &data);
    assert_eq!(
        rule(&evaluation, "total_bonus_eur").outcome,
        Outcome::Val(number(1_850, 1))
    );
    assert_eq!(
        rule(&evaluation, "headcount").outcome,
        Outcome::Val(number(2, 1))
    );
    assert_eq!(
        rule(&evaluation, "top_bonus_eur").outcome,
        Outcome::Val(number(950, 1))
    );
}

#[test]
fn missing_row_field_is_keyed_by_row_number() {
    let (b, spec) = payroll();
    let data = request(
        "2025-01-01",
        vec![
            ("staff", RequestValue::Rows(2)),
            ("staff.1.salary", eur(9_000)),
        ],
    );
    let evaluation = run(b, spec, &data);
    let total = rule(&evaluation, "total_bonus_eur");
    assert_eq!(total.outcome, missing(&["staff.2.salary"]));
    assert_eq!(total.missing, keys(&["staff.2.salary"]));
    assert_eq!(
        rule(&evaluation, "headcount").outcome,
        Outcome::Val(number(2, 1))
    );
}

pub fn part_program() -> (ProgramBuilder, DefId) {
    let mut b = ProgramBuilder::new();
    let part = b.def("part");
    let components = b.param(
        part,
        "components",
        Type::List(Box::new(Type::Instance(part))),
        None,
        vec![],
    );
    let own_cost = b.param(part, "own_cost", Type::Number, None, vec![]);
    let one = b.number(1, 1);
    b.param(part, "quantity", Type::Number, Some(one), vec![]);
    let unit_cost = b.result(part, "unit_cost");
    b.declare_type(unit_cost, Type::Number);
    let rows = b.rows(components);
    let child = b.binder("child");
    let child_ref = b.bound(child);
    let child_quantity = b.project(child_ref, "quantity");
    let child_cost = b.project(child_ref, "unit_cost");
    let line = b.op(Op::Mul, vec![child_quantity, child_cost]);
    let children = b.fold(FoldKind::Sum, rows, child, line);
    let body = b.op(Op::Add, vec![own_cost, children]);
    b.define(unit_cost, body);
    (b, part)
}

#[test]
fn self_list_recursion_is_structural_over_request_rows() {
    let (b, part) = part_program();
    let data = request(
        "2025-01-01",
        vec![
            ("own_cost", provided(number(100, 1))),
            ("components", RequestValue::Rows(2)),
            ("components.1.own_cost", provided(number(10, 1))),
            ("components.1.quantity", provided(number(2, 1))),
            ("components.2.own_cost", provided(number(5, 1))),
            ("components.2.components", RequestValue::Rows(1)),
            ("components.2.components.1.own_cost", provided(number(1, 1))),
        ],
    );
    let evaluation = run(b, part, &data);
    assert_eq!(
        rule(&evaluation, "unit_cost").outcome,
        Outcome::Val(number(126, 1))
    );
}

pub fn trip() -> (ProgramBuilder, DefId) {
    let mut b = ProgramBuilder::new();
    let trip = b.def("trip");
    let zero = b.number(0, 1);
    let mid_rate = b.param(
        trip,
        "mid_rate",
        Type::Number,
        None,
        vec![Predicate::Minimum(zero)],
    );
    let two_percent = b.number(2, 100);
    let margin = b.param(trip, "margin", Type::Number, Some(two_percent), vec![]);
    let gbp_scale = b.result(trip, "gbp_scale");
    let one = b.number(1, 1);
    let one_plus_margin = b.op(Op::Add, vec![one, margin]);
    let gbp_scale_body = b.op(Op::Mul, vec![mid_rate, one_plus_margin]);
    b.define(gbp_scale, gbp_scale_body);
    let money = b.family(trip);
    let eur = b.unit(money, "eur", Scale::Literal(rational_new(1, 1)));
    let gbp = b.unit(money, "gbp", Scale::Term(gbp_scale));
    let hotel = b.result(trip, "hotel");
    let hotel_body = b.measure(120, 1, money, gbp, None);
    b.define(hotel, hotel_body);
    let train = b.result(trip, "train");
    let train_body = b.measure(45, 1, money, eur, None);
    b.define(train, train_body);
    let total = b.result(trip, "total_eur");
    let sum = b.op(Op::Add, vec![hotel, train]);
    let total_body = b.in_unit(sum, money, eur);
    b.define(total, total_body);
    let train_eur = b.result(trip, "train_eur");
    let train_eur_body = b.in_unit(train, money, eur);
    b.define(train_eur, train_eur_body);
    let hotel_gbp = b.result(trip, "hotel_gbp");
    let hotel_as_gbp = b.as_unit(sum, money, gbp);
    let hotel_gbp_body = b.in_unit(hotel_as_gbp, money, gbp);
    b.define(hotel_gbp, hotel_gbp_body);
    (b, trip)
}

#[test]
fn dynamic_scale_is_an_ordinary_dependency() {
    let (b, spec) = trip();
    let data = request("2025-01-01", vec![("mid_rate", provided(number(115, 100)))]);
    let evaluation = run(b, spec, &data);
    assert_eq!(
        rule(&evaluation, "total_eur").outcome,
        Outcome::Val(number(18_576, 100))
    );
    assert_eq!(
        rule(&evaluation, "hotel_gbp").outcome,
        Outcome::Val(number(18_576 * 1000, 100 * 1173))
    );
}

#[test]
fn a_scale_the_value_does_not_need_is_not_demanded() {
    let (b, spec) = trip();
    let evaluation = run(b, spec, &request("2025-01-01", vec![]));
    assert_eq!(
        rule(&evaluation, "train_eur").outcome,
        Outcome::Val(number(45, 1))
    );
    let total = rule(&evaluation, "total_eur");
    assert_eq!(total.outcome, missing(&["mid_rate"]));
    assert_eq!(total.missing, keys(&["mid_rate"]));
}

pub fn loan_program() -> (ProgramBuilder, DefId) {
    let mut b = ProgramBuilder::new();
    let effective = b.effective();
    let loan = b.def("loan");
    let principal = b.param(loan, "principal", Type::Number, None, vec![]);
    let rate = b.result(loan, "rate");
    let no_rate = b.veto(Some("no rate in force"));
    let read_effective = b.implicit(effective);
    let from_2024 = b.date("2024-01-01");
    let from_2025 = b.date("2025-01-01");
    let since_2024 = b.op(Op::Ge, vec![read_effective, from_2024]);
    let since_2025 = b.op(Op::Ge, vec![read_effective, from_2025]);
    let three = b.percent(3, 1);
    let four = b.percent(4, 1);
    let rate_body = b.choose(no_rate, vec![(since_2024, three), (since_2025, four)]);
    b.define(rate, rate_body);
    let interest = b.result(loan, "interest");
    let interest_body = b.op(Op::Mul, vec![principal, rate]);
    b.define(interest, interest_body);
    (b, loan)
}

#[test]
fn time_dependent_rate_reads_the_version_instant() {
    let (b, loan) = loan_program();
    let checked = check(b.finish()).expect("program checks");

    let current = evaluate(
        &checked,
        loan,
        &request(
            "2025-03-01",
            vec![("principal", provided(number(1_000, 1)))],
        ),
    );
    assert_eq!(
        rule(&current, "interest").outcome,
        Outcome::Val(number(40, 1))
    );

    let before = evaluate(
        &checked,
        loan,
        &request(
            "2023-06-01",
            vec![("principal", provided(number(1_000, 1)))],
        ),
    );
    assert_eq!(
        rule(&before, "interest").outcome,
        Outcome::Veto(VetoReason::User(Some("no rate in force".to_string())))
    );
}

#[test]
fn refinement_failures_are_invalid_data_or_computation() {
    let mut b = ProgramBuilder::new();
    let inner = b.def("inner");
    let zero = b.number(0, 1);
    let hundred_twenty = b.number(120, 1);
    let age = b.param(
        inner,
        "age",
        Type::Number,
        None,
        vec![Predicate::Minimum(zero), Predicate::Maximum(hundred_twenty)],
    );
    let adult = b.result(inner, "adult");
    let eighteen = b.number(18, 1);
    let adult_body = b.op(Op::Ge, vec![age, eighteen]);
    b.define(adult, adult_body);
    let outer = b.def("outer");
    let minus_five = b.number(-5, 1);
    let bound = b.result(outer, "bound");
    let bound_body = b.apply(inner, "bound", vec![(0, minus_five)]);
    b.define(bound, bound_body);
    let bound_adult = b.result(outer, "bound_adult");
    let bound_adult_body = b.project(bound, "adult");
    b.define(bound_adult, bound_adult_body);
    let checked = check(b.finish()).expect("program checks");

    let invalid = evaluate(
        &checked,
        inner,
        &request("2025-01-01", vec![("age", provided(number(-1, 1)))]),
    );
    assert!(matches!(
        &rule(&invalid, "adult").outcome,
        Outcome::Veto(VetoReason::InvalidData { key, .. }) if key == "age"
    ));

    let computed = evaluate(&checked, outer, &request("2025-01-01", vec![]));
    assert!(matches!(
        rule(&computed, "bound_adult").outcome,
        Outcome::Veto(VetoReason::Computation(_))
    ));
}

#[test]
fn the_one_cycle_check_reports_members_and_span() {
    let mut b = ProgramBuilder::new();
    let spec = b.def("cyclic");
    let r1 = b.result(spec, "r1");
    let r2 = b.result(spec, "r2");
    b.at(3, 1);
    let one = b.number(1, 1);
    let r1_body = b.op(Op::Add, vec![r2, one]);
    b.define(r1, r1_body);
    let two = b.number(2, 1);
    let r2_body = b.op(Op::Mul, vec![r1, two]);
    b.define(r2, r2_body);
    let errors = check(b.finish()).err().expect("a cycle is a static error");
    assert_eq!(errors.len(), 1);
    assert_eq!(
        errors[0].kind,
        CoreErrorKind::Cycle(vec!["cyclic.r1".to_string(), "cyclic.r2".to_string()])
    );
    assert_eq!(errors[0].to_string(), "3:1: cycle: cyclic.r1 -> cyclic.r2");
}

#[test]
fn an_argument_that_reads_its_own_instance_is_a_cycle() {
    let mut b = ProgramBuilder::new();
    let inner = b.def("inner");
    let x = b.param(inner, "x", Type::Number, None, vec![]);
    let y = b.result(inner, "y");
    b.define(y, x);
    let outer = b.def("outer");
    let i = b.result(outer, "i");
    let own_y = b.project(i, "y");
    let i_body = b.apply(inner, "i", vec![(0, own_y)]);
    b.define(i, i_body);
    let errors = check(b.finish())
        .err()
        .expect("reading the instance being built is a cycle");
    assert!(
        matches!(&errors[0].kind, CoreErrorKind::Cycle(members) if members == &vec!["outer.i".to_string()])
    );
}

#[test]
fn applying_a_definition_inside_itself_is_a_cycle() {
    let mut b = ProgramBuilder::new();
    let spec = b.def("again");
    let me = b.result(spec, "me");
    let body = b.apply(spec, "me", vec![]);
    b.define(me, body);
    let errors = check(b.finish())
        .err()
        .expect("self-application outside a self-list is a cycle");
    assert!(matches!(&errors[0].kind, CoreErrorKind::Cycle(_)));
}

#[test]
fn a_scale_that_reads_its_own_measure_is_a_cycle() {
    let mut b = ProgramBuilder::new();
    let spec = b.def("circular_scale");
    let money = b.family(spec);
    let eur = b.unit(money, "eur", Scale::Literal(rational_new(1, 1)));
    let gbp_scale = b.result(spec, "gbp_scale");
    let gbp = b.unit(money, "gbp", Scale::Term(gbp_scale));
    let hundred_gbp = b.measure(100, 1, money, gbp, None);
    let body = b.in_unit(hundred_gbp, money, eur);
    b.define(gbp_scale, body);
    let errors = check(b.finish())
        .err()
        .expect("a scale that holds its own measure is a cycle");
    assert!(matches!(&errors[0].kind, CoreErrorKind::Cycle(_)));
}

#[test]
fn type_errors_and_constant_vetoes_are_static_errors() {
    let mut b = ProgramBuilder::new();
    let spec = b.def("bad_types");
    let r = b.result(spec, "r");
    let one = b.number(1, 1);
    let text = b.text("one");
    let body = b.op(Op::Add, vec![one, text]);
    b.define(r, body);
    let errors = check(b.finish())
        .err()
        .expect("number plus text is a type error");
    assert!(matches!(&errors[0].kind, CoreErrorKind::Type(_)));

    let mut b = ProgramBuilder::new();
    let spec = b.def("constant");
    let r = b.result(spec, "r");
    let one = b.number(1, 1);
    let zero = b.number(0, 1);
    let body = b.op(Op::Div, vec![one, zero]);
    b.define(r, body);
    let errors = check(b.finish())
        .err()
        .expect("a literal division by zero is a static error");
    assert!(matches!(&errors[0].kind, CoreErrorKind::ConstantVeto(_)));
}

#[test]
fn terms_are_hash_consed() {
    let mut b = ProgramBuilder::new();
    let first = b.number(7, 1);
    let count = b.term_count();
    let second = b.number(7, 1);
    assert_eq!(first, second);
    assert_eq!(b.term_count(), count);
}

/// A small deterministic generator, so the property test needs no dependency.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }
}

struct Generated {
    numbers: Vec<super::term::TermId>,
    booleans: Vec<super::term::TermId>,
}

fn gen_number(
    b: &mut ProgramBuilder,
    rng: &mut Rng,
    pool: &Generated,
    depth: u32,
) -> super::term::TermId {
    let choice = if depth == 0 {
        rng.below(3)
    } else {
        rng.below(7)
    };
    match choice {
        0 => {
            let value = i64::try_from(rng.below(5)).expect("small") - 1;
            b.number(value, 1)
        }
        1 | 2 => {
            pool.numbers[usize::try_from(rng.below(pool.numbers.len() as u64)).expect("small")]
        }
        3 | 4 => {
            let op =
                [Op::Add, Op::Sub, Op::Mul, Op::Div][usize::try_from(rng.below(4)).expect("small")];
            let left = gen_number(b, rng, pool, depth - 1);
            let right = gen_number(b, rng, pool, depth - 1);
            b.op(op, vec![left, right])
        }
        5 => {
            let default = gen_number(b, rng, pool, depth - 1);
            let condition = gen_bool(b, rng, pool, depth - 1);
            let body = gen_number(b, rng, pool, depth - 1);
            b.choose(default, vec![(condition, body)])
        }
        _ => b.veto(Some("generated")),
    }
}

fn gen_bool(
    b: &mut ProgramBuilder,
    rng: &mut Rng,
    pool: &Generated,
    depth: u32,
) -> super::term::TermId {
    let choice = if depth == 0 {
        rng.below(2)
    } else {
        rng.below(7)
    };
    match choice {
        0 => b.boolean(rng.below(2) == 0),
        1 => pool.booleans[usize::try_from(rng.below(pool.booleans.len() as u64)).expect("small")],
        2 => {
            let left = gen_number(b, rng, pool, depth - 1);
            let right = gen_number(b, rng, pool, depth - 1);
            let op = [Op::Gt, Op::Le, Op::Is][usize::try_from(rng.below(3)).expect("small")];
            b.op(op, vec![left, right])
        }
        3 => {
            let operands = (0..2 + rng.below(2))
                .map(|_| gen_bool(b, rng, pool, depth - 1))
                .collect();
            b.and(operands)
        }
        4 => {
            let operands = (0..2 + rng.below(2))
                .map(|_| gen_bool(b, rng, pool, depth - 1))
                .collect();
            b.or(operands)
        }
        5 => {
            let operand = gen_bool(b, rng, pool, depth - 1);
            b.op(Op::Not, vec![operand])
        }
        _ => {
            let operand = gen_number(b, rng, pool, depth - 1);
            b.is_veto(operand)
        }
    }
}

const PARAMS: [&str; 4] = ["p0", "p1", "p2", "flag"];

fn random_value(rng: &mut Rng, key: &str) -> RequestValue {
    if key == "flag" {
        provided(Value::Bool(rng.below(2) == 0))
    } else {
        provided(number(i64::try_from(rng.below(4)).expect("small") - 1, 1))
    }
}

/// Determinism (theorem 3) and stability and intake (theorem 7), on random programs.
#[test]
fn random_programs_are_deterministic_stable_and_honest_about_missing_data() {
    let mut checked_programs = 0;
    for seed in 1..=400u64 {
        let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let mut b = ProgramBuilder::new();
        let spec = b.def("random");
        let mut pool = Generated {
            numbers: (0..3)
                .map(|index| b.param(spec, PARAMS[index], Type::Number, None, vec![]))
                .collect(),
            booleans: vec![b.param(spec, "flag", Type::Bool, None, vec![])],
        };
        for index in 0..4 {
            let result = b.result(spec, &format!("r{index}"));
            let body = if index % 2 == 0 {
                gen_number(&mut b, &mut rng, &pool, 3)
            } else {
                gen_bool(&mut b, &mut rng, &pool, 3)
            };
            b.define(result, body);
            if index % 2 == 0 {
                pool.numbers.push(result);
            } else {
                pool.booleans.push(result);
            }
        }
        let Ok(checked) = check(b.finish()) else {
            continue;
        };
        checked_programs += 1;
        let mut data: BTreeMap<String, RequestValue> = BTreeMap::new();
        for key in PARAMS {
            if rng.below(2) == 0 {
                data.insert(key.to_string(), random_value(&mut rng, key));
            }
        }
        let base = Request {
            now: parse_date("2025-01-01"),
            data: data.clone(),
        };
        let first = evaluate(&checked, spec, &base);
        let second = evaluate(&checked, spec, &base);
        assert_eq!(first, second, "seed {seed}: evaluation is deterministic");

        for _ in 0..4 {
            let mut extended = data.clone();
            for key in PARAMS {
                if !extended.contains_key(key) {
                    extended.insert(key.to_string(), random_value(&mut rng, key));
                }
            }
            let fuller = evaluate(
                &checked,
                spec,
                &Request {
                    now: parse_date("2025-01-01"),
                    data: extended,
                },
            );
            for (before, after) in first.results.iter().zip(&fuller.results) {
                if before.open.is_empty() {
                    assert_eq!(
                        before.outcome, after.outcome,
                        "seed {seed}: '{}' has no open keys, so more data does not change it",
                        before.name
                    );
                }
                if !before.outcome.is_value() && before.missing.is_empty() {
                    assert!(
                        !after.outcome.is_value(),
                        "seed {seed}: '{}' vetoed without missing data, so more data cannot give it a value",
                        before.name
                    );
                }
            }
        }
    }
    assert!(
        checked_programs > 200,
        "most generated programs pass the static semantics"
    );
}

#[test]
fn value_lists_map_and_fold() {
    let mut b = ProgramBuilder::new();
    let spec = b.def("fares");
    let fares = b.result(spec, "fares");
    let fare_values: Vec<_> = [89, 120, 64]
        .iter()
        .map(|fare| b.number(*fare, 1))
        .collect();
    let fares_body = b.list(fare_values);
    b.define(fares, fares_body);
    let fare = b.binder("fare");
    let fare_ref = b.bound(fare);
    let two = b.number(2, 1);
    let doubled_fare = b.op(Op::Mul, vec![fare_ref, two]);
    let doubled = b.map(fares, fare, doubled_fare);
    let highest = b.result(spec, "highest_doubled");
    let doubled_element = b.binder("doubled");
    let doubled_ref = b.bound(doubled_element);
    let highest_body = b.fold(FoldKind::Max, doubled, doubled_element, doubled_ref);
    b.define(highest, highest_body);
    let last_fare = b.result(spec, "last_fare");
    let last_body = b.last(fares);
    b.define(last_fare, last_body);
    let product = b.result(spec, "product");
    let product_body = b.fold(FoldKind::Product, fares, fare, fare_ref);
    b.define(product, product_body);
    let all_cheap = b.result(spec, "all_below_200");
    let limit = b.number(200, 1);
    let below = b.op(Op::Lt, vec![fare_ref, limit]);
    let all_body = b.fold(FoldKind::All, fares, fare, below);
    b.define(all_cheap, all_body);
    let none_is_100 = b.result(spec, "last_is_not_100");
    let hundred = b.number(100, 1);
    let is_not = b.op(Op::IsNot, vec![last_fare, hundred]);
    b.define(none_is_100, is_not);
    let evaluation = run(b, spec, &request("2025-01-01", vec![]));
    assert_eq!(
        rule(&evaluation, "highest_doubled").outcome,
        Outcome::Val(number(240, 1))
    );
    assert_eq!(
        rule(&evaluation, "last_fare").outcome,
        Outcome::Val(number(64, 1))
    );
    assert_eq!(
        rule(&evaluation, "product").outcome,
        Outcome::Val(number(89 * 120 * 64, 1))
    );
    assert_eq!(
        rule(&evaluation, "all_below_200").outcome,
        Outcome::Val(Value::Bool(true))
    );
    assert_eq!(
        rule(&evaluation, "last_is_not_100").outcome,
        Outcome::Val(Value::Bool(true))
    );
}

#[test]
fn option_refinement_rejects_a_provided_value_outside_the_options() {
    let mut b = ProgramBuilder::new();
    let spec = b.def("account");
    let active = b.text("active");
    let inactive = b.text("inactive");
    let status = b.param(
        spec,
        "status",
        Type::Text,
        None,
        vec![Predicate::Options(vec![active, inactive])],
    );
    let is_active = b.result(spec, "is_active");
    let body = b.op(Op::Is, vec![status, active]);
    b.define(is_active, body);
    let checked = check(b.finish()).expect("program checks");
    let valid = evaluate(
        &checked,
        spec,
        &request(
            "2025-01-01",
            vec![("status", provided(Value::Text("inactive".to_string())))],
        ),
    );
    assert_eq!(
        rule(&valid, "is_active").outcome,
        Outcome::Val(Value::Bool(false))
    );
    let invalid = evaluate(
        &checked,
        spec,
        &request(
            "2025-01-01",
            vec![("status", provided(Value::Text("closed".to_string())))],
        ),
    );
    assert!(matches!(
        &rule(&invalid, "is_active").outcome,
        Outcome::Veto(VetoReason::InvalidData { key, .. }) if key == "status"
    ));
}

#[test]
fn now_is_overridable_for_a_dependency_and_does_not_select_versions() {
    let mut b = ProgramBuilder::new();
    let now = b.now();
    let effective = b.effective();
    let clock = b.def("clock");
    let seen_now = b.result(clock, "seen_now");
    let read_now = b.implicit(now);
    b.define(seen_now, read_now);
    let seen_effective = b.result(clock, "seen_effective");
    let read_effective = b.implicit(effective);
    b.define(seen_effective, read_effective);

    let consumer = b.def("consumer");
    let mid_2021 = b.date("2021-06-01");
    b.provide(consumer, now, mid_2021);
    let c = b.result(consumer, "c");
    let c_body = b.apply(clock, "c", vec![]);
    b.define(c, c_body);
    let dependency_now = b.result(consumer, "dependency_now");
    let dependency_now_body = b.project(c, "seen_now");
    b.define(dependency_now, dependency_now_body);
    let dependency_effective = b.result(consumer, "dependency_effective");
    let dependency_effective_body = b.project(c, "seen_effective");
    b.define(dependency_effective, dependency_effective_body);

    let outer = b.def("outer");
    let inner = b.result(outer, "inner");
    let inner_body = b.apply(consumer, "inner", vec![]);
    b.define(inner, inner_body);
    let inner_now = b.result(outer, "inner_now");
    let inner_now_body = b.project(inner, "dependency_now");
    b.define(inner_now, inner_now_body);
    let own_now = b.result(outer, "own_now");
    b.define(own_now, read_now);

    let checked = check(b.finish()).expect("program checks");
    let evaluation = evaluate(&checked, consumer, &request("2026-03-01", vec![]));
    assert_eq!(
        rule(&evaluation, "dependency_now").outcome,
        Outcome::Val(Value::Date(parse_date("2021-06-01").in_zone(0))),
        "the override applies to the dependency's scope"
    );
    assert_eq!(
        rule(&evaluation, "dependency_effective").outcome,
        Outcome::Val(Value::Date(parse_date("2026-03-01").in_zone(0))),
        "overriding now does not change the version instant"
    );

    let outside = evaluate(&checked, outer, &request("2026-03-01", vec![]));
    assert_eq!(
        rule(&outside, "inner_now").outcome,
        Outcome::Val(Value::Date(parse_date("2021-06-01").in_zone(0)))
    );
    assert_eq!(
        rule(&outside, "own_now").outcome,
        Outcome::Val(Value::Date(parse_date("2026-03-01").in_zone(0))),
        "the override does not reach the spec that applies the provider"
    );
}

/// One number parameter `x`, `y`, and a result per expression, for the arithmetic primitives.
fn arithmetic_program(
    build: impl FnOnce(
        &mut ProgramBuilder,
        super::term::TermId,
        super::term::TermId,
    ) -> Vec<(&'static str, super::term::TermId)>,
) -> (ProgramBuilder, DefId) {
    let mut b = ProgramBuilder::new();
    let spec = b.def("arithmetic");
    let x = b.param(spec, "x", Type::Number, None, vec![]);
    let y = b.param(spec, "y", Type::Number, None, vec![]);
    for (name, body) in build(&mut b, x, y) {
        let result = b.result(spec, name);
        b.define(result, body);
    }
    (b, spec)
}

fn with_xy(x: Value, y: Value) -> Request {
    request("2025-01-01", vec![("x", provided(x)), ("y", provided(y))])
}

#[test]
fn power_is_exact_when_rational_and_approximate_when_irrational() {
    let (b, spec) = arithmetic_program(|b, x, y| vec![("power", b.op(Op::Pow, vec![x, y]))]);
    let checked = check(b.finish()).expect("program checks");
    let power = |x: Value, y: Value| {
        rule(&evaluate(&checked, spec, &with_xy(x, y)), "power")
            .outcome
            .clone()
    };
    assert_eq!(
        power(number(2, 1), number(10, 1)),
        Outcome::Val(number(1_024, 1))
    );
    assert_eq!(
        power(number(4, 1), number(1, 2)),
        Outcome::Val(number(2, 1))
    );
    assert_eq!(
        power(number(2, 1), number(-2, 1)),
        Outcome::Val(number(1, 4))
    );
    let root_two = crate::rational::decimal_to_rational(
        "1.4142135623730950488016887242".parse().expect("decimal"),
    )
    .expect("rational");
    assert_eq!(
        power(number(2, 1), number(1, 2)),
        Outcome::Val(Value::Number(root_two)),
        "the square root of two correctly rounded to 28 decimal places (`CORE.md` 8.1)"
    );
    assert!(matches!(
        power(number(-4, 1), number(1, 2)),
        Outcome::Veto(VetoReason::Computation(_))
    ));
    assert!(matches!(
        power(number(2, 1), number(40_000, 1)),
        Outcome::Veto(VetoReason::Computation(_))
    ));
}

#[test]
fn modulo_is_floored_and_takes_the_sign_of_the_divisor() {
    let (b, spec) = arithmetic_program(|b, x, y| vec![("remainder", b.op(Op::Mod, vec![x, y]))]);
    let checked = check(b.finish()).expect("program checks");
    let remainder = |x: i64, y: i64| {
        rule(
            &evaluate(&checked, spec, &with_xy(number(x, 1), number(y, 1))),
            "remainder",
        )
        .outcome
        .clone()
    };
    assert_eq!(remainder(-7, 3), Outcome::Val(number(2, 1)));
    assert_eq!(remainder(7, -3), Outcome::Val(number(-2, 1)));
    assert_eq!(remainder(7, 3), Outcome::Val(number(1, 1)));
    assert!(matches!(
        remainder(7, 0),
        Outcome::Veto(VetoReason::Computation(_))
    ));
}

#[test]
fn rounding_goes_half_away_from_zero_and_to_a_step() {
    use super::term::RoundingMode;
    let (b, spec) = arithmetic_program(|b, x, _| {
        let cent = b.number(1, 100);
        vec![
            ("round", b.round(RoundingMode::Round, x, None)),
            ("floor", b.round(RoundingMode::Floor, x, None)),
            ("ceil", b.round(RoundingMode::Ceil, x, None)),
            ("to_cent", b.round(RoundingMode::Round, x, Some(cent))),
            ("abs", b.op(Op::Abs, vec![x])),
        ]
    });
    let checked = check(b.finish()).expect("program checks");
    let at = |x: Value| evaluate(&checked, spec, &with_xy(x, number(0, 1)));
    let half = at(number(5, 2));
    assert_eq!(rule(&half, "round").outcome, Outcome::Val(number(3, 1)));
    assert_eq!(rule(&half, "floor").outcome, Outcome::Val(number(2, 1)));
    assert_eq!(rule(&half, "ceil").outcome, Outcome::Val(number(3, 1)));
    let negative_half = at(number(-5, 2));
    assert_eq!(
        rule(&negative_half, "round").outcome,
        Outcome::Val(number(-3, 1))
    );
    assert_eq!(
        rule(&negative_half, "floor").outcome,
        Outcome::Val(number(-3, 1))
    );
    assert_eq!(
        rule(&negative_half, "abs").outcome,
        Outcome::Val(number(5, 2))
    );
    assert_eq!(
        rule(&at(number(1_234, 1_000)), "to_cent").outcome,
        Outcome::Val(number(123, 100))
    );
}

#[test]
fn a_measure_rounds_to_a_step_and_takes_its_unit() {
    use super::term::RoundingMode;
    let mut b = ProgramBuilder::new();
    let invoice = b.def("invoice");
    let duration = b.family(invoice);
    let minute = b.unit(duration, "minute", Scale::Literal(rational_new(60, 1)));
    b.unit(duration, "hour", Scale::Literal(rational_new(3_600, 1)));
    let time_worked = b.param(
        invoice,
        "time_worked",
        Type::Measure(duration),
        None,
        vec![],
    );
    let quarter = b.measure(15, 1, duration, minute, None);
    let billed = b.round(RoundingMode::Ceil, time_worked, Some(quarter));
    let billed_minutes = b.result(invoice, "billed_minutes");
    let billed_minutes_body = b.in_unit(billed, duration, minute);
    b.define(billed_minutes, billed_minutes_body);
    let data = request(
        "2025-01-01",
        vec![(
            "time_worked",
            RequestValue::Measure {
                magnitude: rational_new(100, 1),
                unit: minute,
            },
        )],
    );
    let evaluation = run(b, invoice, &data);
    assert_eq!(
        rule(&evaluation, "billed_minutes").outcome,
        Outcome::Val(number(105, 1))
    );
}

#[test]
fn rounding_and_constant_arithmetic_are_checked_statically() {
    use super::term::RoundingMode;
    let mut b = ProgramBuilder::new();
    let spec = b.def("static_checks");
    let money = b.family(spec);
    b.unit(money, "eur", Scale::Literal(rational_new(1, 1)));
    let price = b.param(spec, "price", Type::Measure(money), None, vec![]);
    let r = b.result(spec, "r");
    let body = b.round(RoundingMode::Round, price, None);
    b.define(r, body);
    let errors = check(b.finish())
        .err()
        .expect("rounding a measure needs a step");
    assert!(matches!(&errors[0].kind, CoreErrorKind::Type(_)));

    let mut b = ProgramBuilder::new();
    let spec = b.def("static_checks");
    let x = b.param(spec, "x", Type::Number, None, vec![]);
    let r = b.result(spec, "r");
    let body = b.round(RoundingMode::Round, x, Some(x));
    b.define(r, body);
    let errors = check(b.finish()).err().expect("a step must be a literal");
    assert!(matches!(&errors[0].kind, CoreErrorKind::Type(_)));

    for (op, left, right) in [(Op::Pow, 2, 40_000), (Op::Mod, 7, 0)] {
        let mut b = ProgramBuilder::new();
        let spec = b.def("static_checks");
        let r = b.result(spec, "r");
        let left = b.number(left, 1);
        let right = b.number(right, 1);
        let body = b.op(op, vec![left, right]);
        b.define(r, body);
        let errors = check(b.finish())
            .err()
            .expect("a constant without a value is a static error");
        assert!(
            matches!(&errors[0].kind, CoreErrorKind::ConstantVeto(_)),
            "{op:?}"
        );
    }
}

/// `rate` is 4% from `from` and 3% before.
fn tariff_program(from: &str) -> (ProgramBuilder, DefId) {
    let mut b = ProgramBuilder::new();
    let effective = b.effective();
    let tariff = b.def("tariff");
    let rate = b.result(tariff, "rate");
    let read_effective = b.implicit(effective);
    let from = b.date(from);
    let since = b.op(Op::Ge, vec![read_effective, from]);
    let three = b.percent(3, 1);
    let four = b.percent(4, 1);
    let body = b.choose(three, vec![(since, four)]);
    b.define(rate, body);
    (b, tariff)
}

fn rate_at(from: &str, instant: &str) -> Outcome {
    let (b, tariff) = tariff_program(from);
    rule(&run(b, tariff, &request(instant, vec![])), "rate")
        .outcome
        .clone()
}

#[test]
fn a_date_without_a_zone_takes_the_zone_of_the_effective_date() {
    // 2025-01-01T00:30+01:00 is 2024-12-31T23:30Z.
    assert_eq!(
        rate_at("2025-01-01", "2025-01-01T00:30+01:00"),
        Outcome::Val(ratio_percent(4)),
        "midnight in the request's zone has passed"
    );
    assert_eq!(
        rate_at("2025-01-01", "2024-12-31T19:00-05:00"),
        Outcome::Val(ratio_percent(3)),
        "2025-01-01 is local to the request's -05:00"
    );
    assert_eq!(
        rate_at("2025-01-01", "2024-12-31T23:30"),
        Outcome::Val(ratio_percent(3)),
        "a request without a zone is UTC"
    );
}

#[test]
fn a_date_with_a_zone_is_the_same_instant_for_every_request() {
    // Midnight at +01:00 is 2024-12-31T23:00Z; 2024-12-31T19:00-05:00 is 2025-01-01T00:00Z.
    assert_eq!(
        rate_at("2025-01-01T00:00+01:00", "2024-12-31T19:00-05:00"),
        Outcome::Val(ratio_percent(4))
    );
    assert_eq!(
        rate_at("2025-01-01T00:00+01:00", "2024-12-31T22:30Z"),
        Outcome::Val(ratio_percent(3))
    );
}

#[test]
fn calendar_days_without_a_zone_compare_as_days() {
    let mut b = ProgramBuilder::new();
    let spec = b.def("deadline");
    let due = b.param(spec, "due", Type::Date, None, vec![]);
    let first_of_march = b.date("2025-03-01");
    let on_the_first = b.result(spec, "on_the_first");
    let body = b.op(Op::Is, vec![due, first_of_march]);
    b.define(on_the_first, body);
    let evaluation = run(
        b,
        spec,
        &request(
            "2025-03-01T23:00-08:00",
            vec![("due", provided(Value::Date(parse_date("2025-03-01"))))],
        ),
    );
    assert_eq!(
        rule(&evaluation, "on_the_first").outcome,
        Outcome::Val(Value::Bool(true))
    );
}

/// A calendar day without a zone, a day anchored to another zone and an instant
/// between them are ordered consistently: dates compare as instants (`CORE.md` 3.4).
#[test]
fn dates_of_different_zones_are_ordered_as_instants() {
    let mut b = ProgramBuilder::new();
    let spec = b.def("order");
    let local_day = b.date("2025-01-01");
    let anchored_day = b.date("2025-01-01T00:00+14:00");
    let instant = b.date("2025-01-01T00:00Z");
    let checks = [
        ("anchored_before_instant", Op::Lt, anchored_day, instant),
        ("instant_before_local", Op::Lt, instant, local_day),
        ("anchored_before_local", Op::Lt, anchored_day, local_day),
        ("anchored_is_not_local", Op::IsNot, anchored_day, local_day),
    ];
    for (name, op, left, right) in checks {
        let result = b.result(spec, name);
        let body = b.op(op, vec![left, right]);
        b.define(result, body);
    }
    // The request's zone is -12:00: its 2025-01-01 starts at 2025-01-01T12:00Z, and
    // the +14:00 one at 2024-12-31T10:00Z.
    let evaluation = run(b, spec, &request("2025-01-02T00:00-12:00", vec![]));
    for name in [
        "anchored_before_instant",
        "instant_before_local",
        "anchored_before_local",
        "anchored_is_not_local",
    ] {
        assert_eq!(
            rule(&evaluation, name).outcome,
            Outcome::Val(Value::Bool(true)),
            "{name}"
        );
    }
}

/// `find` is `choose` from the first element (`CORE.md` 7.10): an earlier condition that
/// is missing data vetoes, because the element it guards may be the first match.
#[test]
fn find_vetoes_on_an_earlier_missing_condition() {
    let mut b = ProgramBuilder::new();
    let spec = b.def("first_large");
    let x = b.param(spec, "x", Type::Number, None, vec![]);
    let y = b.param(spec, "y", Type::Number, None, vec![]);
    let list = b.list(vec![x, y]);
    let element = b.binder("value");
    let bound = b.bound(element);
    let three = b.number(3, 1);
    let large = b.op(Op::Gt, vec![bound, three]);
    let found = b.find(list, element, large);
    let result = b.result(spec, "found");
    b.define(result, found);
    let evaluation = run(
        b,
        spec,
        &request("2025-01-01", vec![("y", provided(number(5, 1)))]),
    );
    assert_eq!(rule(&evaluation, "found").outcome, missing(&["x"]));
    assert_eq!(rule(&evaluation, "found").missing, keys(&["x"]));
}

/// The condition that selects the element is part of the open keys (`CORE.md` 10.2):
/// providing what it reads may select another element.
#[test]
fn find_keeps_the_open_keys_of_the_matching_condition() {
    let mut b = ProgramBuilder::new();
    let spec = b.def("pick");
    let flag = b.param(spec, "flag", Type::Bool, None, vec![]);
    let one = b.number(1, 1);
    let two = b.number(2, 1);
    let list = b.list(vec![one, two]);
    let element = b.binder("value");
    let flag_absent = b.is_veto(flag);
    let found = b.find(list, element, flag_absent);
    let result = b.result(spec, "picked");
    b.define(result, found);
    let evaluation = run(b, spec, &request("2025-01-01", vec![]));
    assert_eq!(
        rule(&evaluation, "picked").outcome,
        Outcome::Val(number(1, 1))
    );
    assert_eq!(rule(&evaluation, "picked").open, keys(&["flag"]));
}

/// `pricing` owns `money`: `eur` is the base, `usd` is `usd_rate` euros.
fn pricing_with_usd(b: &mut ProgramBuilder) -> (DefId, super::term::FamilyId, usize, usize) {
    let pricing = b.def("pricing");
    let usd_rate = b.param(pricing, "usd_rate", Type::Number, None, vec![]);
    let money = b.family(pricing);
    let eur = b.unit(money, "eur", Scale::Literal(rational_new(1, 1)));
    let usd = b.unit(money, "usd", Scale::Term(usd_rate));
    b.param(pricing, "price", Type::Measure(money), None, vec![]);
    (pricing, money, eur, usd)
}

#[test]
fn a_parameter_of_another_definitions_dynamic_family_is_sized_by_its_declared_origin() {
    let mut b = ProgramBuilder::new();
    let (_, money, eur, _) = pricing_with_usd(&mut b);
    let shop = b.def("shop");
    let cost = b.param(shop, "cost", Type::Measure(money), None, vec![]);
    let r = b.result(shop, "cost_eur");
    let body = b.in_unit(cost, money, eur);
    b.define(r, body);
    let errors = check(b.finish())
        .err()
        .expect("a parameter of a dynamic family owned elsewhere names its origin");
    assert!(
        errors[0].to_string().contains("must be named through"),
        "{}",
        errors[0]
    );

    let mut b = ProgramBuilder::new();
    let (pricing, money, eur, usd) = pricing_with_usd(&mut b);
    let shop = b.def("shop");
    let p = b.result(shop, "p");
    let p_body = b.apply(pricing, "p", vec![]);
    b.define(p, p_body);
    let cost = b.param(shop, "cost", Type::Measure(money), None, vec![]);
    b.param_origin(cost, p);
    let r = b.result(shop, "cost_eur");
    let body = b.in_unit(cost, money, eur);
    b.define(r, body);
    let data = request(
        "2025-01-01",
        vec![
            ("p.usd_rate", provided(number(3, 2))),
            (
                "cost",
                RequestValue::Measure {
                    magnitude: rational_new(10, 1),
                    unit: usd,
                },
            ),
        ],
    );
    let evaluation = run(b, shop, &data);
    assert_eq!(
        rule(&evaluation, "cost_eur").outcome,
        Outcome::Val(number(15, 1))
    );
}

#[test]
fn a_literal_that_binds_a_parameter_its_scale_reads_is_a_cycle() {
    let mut b = ProgramBuilder::new();
    let pricing = b.def("pricing");
    let money = b.family(pricing);
    let eur = b.unit(money, "eur", Scale::Literal(rational_new(1, 1)));
    let price = b.param(pricing, "price", Type::Measure(money), None, vec![]);
    let rate = b.result(pricing, "usd_rate");
    let rate_body = b.in_unit(price, money, eur);
    b.define(rate, rate_body);
    let usd = b.unit(money, "usd", Scale::Term(rate));
    let shop = b.def("shop");
    let ten_usd = b.callee_measure(10, 1, money, usd);
    let item = b.result(shop, "item");
    let item_body = b.apply(pricing, "item", vec![(0, ten_usd)]);
    b.define(item, item_body);
    let r = b.result(shop, "r");
    let r_body = b.project(item, "price");
    b.define(r, r_body);
    let errors = check(b.finish())
        .err()
        .expect("the bound parameter reads the scale that sizes it");
    assert!(matches!(&errors[0].kind, CoreErrorKind::Cycle(_)));
}

#[test]
fn a_product_is_shown_in_its_familys_fallback_unit_and_sized_by_its_scope() {
    let mut b = ProgramBuilder::new();
    let plot = b.def("plot");
    let length = b.family(plot);
    b.unit(length, "meter", Scale::Literal(rational_new(1, 1)));
    let hectare_size = b.param(plot, "hectare_size", Type::Number, None, vec![]);
    let area = b.family(plot);
    b.family_dimension(area, BTreeMap::from([(length, 2)]));
    let hectare = b.unit(area, "hectare", Scale::Term(hectare_size));
    let are = b.unit(area, "are", Scale::Literal(rational_new(100, 1)));
    let side = b.param(plot, "side", Type::Measure(length), None, vec![]);
    let product = b.op(Op::Mul, vec![side, side]);
    let surface = b.result(plot, "surface");
    b.define(surface, product);
    let in_hectare = b.result(plot, "hectares");
    let in_hectare_body = b.in_unit(product, area, hectare);
    b.define(in_hectare, in_hectare_body);
    let data = request(
        "2025-01-01",
        vec![
            ("hectare_size", provided(number(10_000, 1))),
            (
                "side",
                RequestValue::Measure {
                    magnitude: rational_new(20, 1),
                    unit: 0,
                },
            ),
        ],
    );
    let evaluation = run(b, plot, &data);
    match &rule(&evaluation, "surface").outcome {
        Outcome::Val(Value::Measure(surface)) => {
            assert_eq!(surface.base, rational_new(400, 1));
            assert_eq!(
                surface.unit, are,
                "no unit has factor 1, so the first literal unit"
            );
            assert!(surface.owner.is_some(), "plot owns the area family");
        }
        other => panic!("the surface is a measure, not {other:?}"),
    }
    assert_eq!(
        rule(&evaluation, "hectares").outcome,
        Outcome::Val(number(1, 25))
    );
}

#[test]
fn a_product_with_a_veto_is_a_veto() {
    let mut b = ProgramBuilder::new();
    let spec = b.def("vetoed_product");
    let money = b.family(spec);
    b.unit(money, "eur", Scale::Literal(rational_new(1, 1)));
    let price = b.param(spec, "price", Type::Measure(money), None, vec![]);
    let no_value = b.veto(Some("no rate"));
    let r = b.result(spec, "r");
    let body = b.op(Op::Mul, vec![no_value, price]);
    b.define(r, body);
    let data = request("2025-01-01", vec![("price", eur(5))]);
    let evaluation = run(b, spec, &data);
    assert_eq!(
        rule(&evaluation, "r").outcome,
        Outcome::Veto(VetoReason::User(Some("no rate".to_string())))
    );
}

fn clock(hour: u32) -> crate::date::Time {
    crate::date::Time {
        hour,
        minute: 0,
        second: 0,
        microsecond: 0,
        offset_minutes: None,
    }
}

/// `keys` sorted, or folded by `kind`, with the element itself as the key.
fn ordered_by(
    keys: Vec<super::term::Literal>,
    fold: Option<FoldKind>,
) -> Result<Evaluation, String> {
    let mut b = ProgramBuilder::new();
    let spec = b.def("keys");
    let elements: Vec<_> = keys
        .into_iter()
        .map(|key| b.term(super::term::Term::Literal(key)))
        .collect();
    let list = b.list(elements);
    let key = b.binder("key");
    let key_ref = b.bound(key);
    let body = match fold {
        Some(kind) => b.fold(kind, list, key, key_ref),
        None => b.sort(list, key, key_ref, false),
    };
    let r = b.result(spec, "r");
    b.define(r, body);
    match check(b.finish()) {
        Ok(checked) => Ok(evaluate(&checked, spec, &request("2025-01-01", vec![]))),
        Err(errors) => Err(errors
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("; ")),
    }
}

#[test]
fn sort_min_and_max_keys_must_have_an_ordered_type() {
    use super::term::Literal;
    let unordered = [
        ("boolean", vec![Literal::Bool(true), Literal::Bool(false)]),
        (
            "text",
            vec![
                Literal::Text("small".to_string()),
                Literal::Text("large".to_string()),
            ],
        ),
    ];
    for (name, keys) in unordered {
        let errors = ordered_by(keys.clone(), None).expect_err("an unordered sort key");
        assert!(
            errors.contains(&format!("sort by {name}, which has no order")),
            "{errors}"
        );
        for kind in [FoldKind::Min, FoldKind::Max] {
            let errors = ordered_by(keys.clone(), Some(kind)).expect_err("an unordered key");
            assert!(
                errors.contains(&format!("{kind:?} by {name}, which has no order")),
                "{errors}"
            );
        }
    }
    let times = vec![
        Literal::Time(clock(17)),
        Literal::Time(clock(9)),
        Literal::Time(clock(12)),
    ];
    for (kind, hour) in [(FoldKind::Min, 9), (FoldKind::Max, 17)] {
        let evaluation = ordered_by(times.clone(), Some(kind)).expect("a time is ordered");
        match &rule(&evaluation, "r").outcome {
            Outcome::Val(Value::Time(time)) => assert_eq!(time.hour, hour, "{kind:?}"),
            other => panic!("{kind:?} of times is a time, not {other:?}"),
        }
    }
    ordered_by(times, None).expect("a time is a sort key");
}

#[test]
fn sort_min_and_max_keys_of_ranges_have_no_order() {
    let mut b = ProgramBuilder::new();
    let spec = b.def("keys");
    let low = b.number(1, 1);
    let high = b.number(2, 1);
    let range = b.op(Op::RangeOf, vec![low, high]);
    let list = b.list(vec![range]);
    let key = b.binder("key");
    let key_ref = b.bound(key);
    let sorted = b.sort(list, key, key_ref, false);
    let highest = b.fold(FoldKind::Max, list, key, key_ref);
    let r = b.result(spec, "sorted");
    b.define(r, sorted);
    let s = b.result(spec, "highest");
    b.define(s, highest);
    let errors: Vec<String> = check(b.finish())
        .err()
        .expect("a range is not a key")
        .iter()
        .map(ToString::to_string)
        .collect();
    assert!(
        errors
            .iter()
            .any(|error| error.contains("sort by number range, which has no order")),
        "{errors:?}"
    );
    assert!(
        errors
            .iter()
            .any(|error| error.contains("Max by number range, which has no order")),
        "{errors:?}"
    );
}

fn type_errors(b: ProgramBuilder) -> String {
    check(b.finish())
        .err()
        .expect("the program is invalid")
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join("; ")
}

/// `shop` applies `pricing` twice, as `a` and `b`.
fn two_pricings(
    b: &mut ProgramBuilder,
) -> (DefId, super::term::FamilyId, usize, usize, TermId, TermId) {
    let (pricing, money, eur, usd) = pricing_with_usd(b);
    let shop = b.def("shop");
    let a = b.result(shop, "a");
    let a_body = b.apply(pricing, "a", vec![]);
    b.define(a, a_body);
    let other = b.result(shop, "b");
    let other_body = b.apply(pricing, "b", vec![]);
    b.define(other, other_body);
    (shop, money, eur, usd, a, other)
}

#[test]
fn a_default_of_another_instance_does_not_fit_a_dynamic_parameter() {
    for (default_of_b, fits) in [(false, false), (true, true)] {
        let mut b = ProgramBuilder::new();
        let (shop, money, eur, _, a, other) = two_pricings(&mut b);
        let default = b.project(if default_of_b { other } else { a }, "price");
        let cost = b.param(shop, "cost", Type::Measure(money), Some(default), vec![]);
        b.param_origin(cost, other);
        let r = b.result(shop, "cost_eur");
        let body = b.in_unit(cost, money, eur);
        b.define(r, body);
        if fits {
            check(b.finish()).expect("a default of the parameter's own instance fits");
        } else {
            let errors = type_errors(b);
            assert!(
                errors.contains(
                    "'cost' is sized by the scales of one instance and this value by another's"
                ),
                "{errors}"
            );
        }
    }
}

#[test]
fn a_literal_of_a_dynamic_family_owned_elsewhere_needs_its_sizing_instance() {
    let mut b = ProgramBuilder::new();
    let (shop, money, eur, usd, _, _) = two_pricings(&mut b);
    let loose = b.measure(10, 1, money, usd, None);
    let r = b.result(shop, "r");
    let body = b.in_unit(loose, money, eur);
    b.define(r, body);
    let errors = type_errors(b);
    assert!(
        errors.contains(
            "owned by 'pricing', whose scales are dynamic, needs the instance that sizes it"
        ),
        "{errors}"
    );
}

#[test]
fn a_literal_sized_by_the_instance_it_binds_is_only_an_argument_of_the_owner() {
    let mut b = ProgramBuilder::new();
    let (shop, money, eur, usd, _, _) = two_pricings(&mut b);
    let bound = b.callee_measure(10, 1, money, usd);
    let r = b.result(shop, "r");
    let body = b.in_unit(bound, money, eur);
    b.define(r, body);
    let errors = type_errors(b);
    assert!(
        errors.contains(
            "a literal sized by the instance it binds is only an argument of an application of its family's owner"
        ),
        "{errors}"
    );

    let mut b = ProgramBuilder::new();
    let (pricing, money, eur, usd) = pricing_with_usd(&mut b);
    let ledger = b.def("ledger");
    let p = b.result(ledger, "p");
    let p_body = b.apply(pricing, "p", vec![]);
    b.define(p, p_body);
    let amount = b.param(ledger, "amount", Type::Measure(money), None, vec![]);
    b.param_origin(amount, p);
    let shop = b.def("shop");
    let bound = b.callee_measure(10, 1, money, usd);
    let entry = b.result(shop, "entry");
    let entry_body = b.apply(ledger, "entry", vec![(0, bound)]);
    b.define(entry, entry_body);
    let r = b.result(shop, "r");
    let amount = b.project(entry, "amount");
    let body = b.in_unit(amount, money, eur);
    b.define(r, body);
    let errors = type_errors(b);
    assert!(
        errors.contains(
            "a literal sized by the instance it binds is an argument of 'ledger', which does not own its unit"
        ),
        "{errors}"
    );
}

#[test]
fn a_rounding_step_in_a_dynamic_unit_must_be_sized_by_the_values_instance() {
    use super::term::RoundingMode;
    for (step_of_a, fits) in [(false, false), (true, true)] {
        let mut b = ProgramBuilder::new();
        let (shop, money, eur, usd, a, other) = two_pricings(&mut b);
        let price = b.project(a, "price");
        let step = b.measure(1, 2, money, usd, Some(if step_of_a { a } else { other }));
        let rounded = b.round(RoundingMode::Round, price, Some(step));
        let r = b.result(shop, "rounded_eur");
        let body = b.in_unit(rounded, money, eur);
        b.define(r, body);
        if fits {
            let data = request(
                "2025-01-01",
                vec![
                    ("a.usd_rate", provided(number(2, 1))),
                    ("b.usd_rate", provided(number(3, 1))),
                    (
                        "a.price",
                        RequestValue::Measure {
                            magnitude: rational_new(13, 10),
                            unit: usd,
                        },
                    ),
                ],
            );
            let evaluation = run(b, shop, &data);
            assert_eq!(
                rule(&evaluation, "rounded_eur").outcome,
                Outcome::Val(number(3, 1)),
                "1.3 usd rounds to 1.5 usd, 3 eur at a's rate"
            );
        } else {
            let errors = type_errors(b);
            assert!(
                errors.contains("a rounding step in a unit with a dynamic scale must be sized by the instance that sizes the value"),
                "{errors}"
            );
        }
    }
}

#[test]
fn an_empty_list_default_fits_a_dynamic_list_parameter() {
    let mut b = ProgramBuilder::new();
    let (shop, money, eur, _, _, other) = two_pricings(&mut b);
    let none = b.empty_list(Type::Measure(money));
    let costs = b.param(
        shop,
        "costs",
        Type::List(Box::new(Type::Measure(money))),
        Some(none),
        vec![],
    );
    b.param_origin(costs, other);
    let cost = b.binder("cost");
    let cost_ref = b.bound(cost);
    let total = b.fold(FoldKind::Sum, costs, cost, cost_ref);
    let r = b.result(shop, "total_eur");
    let body = b.in_unit(total, money, eur);
    b.define(r, body);
    let evaluation = run(b, shop, &request("2025-01-01", vec![]));
    assert_eq!(
        rule(&evaluation, "total_eur").outcome,
        Outcome::Val(number(0, 1))
    );
}
