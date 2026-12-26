#![cfg(feature = "compiler")]

use lemma_engine::core::math::{
    naturals::small,
    rationals::{self, Rational},
};
use lemma_engine::core::{
    program::{Member, Node},
    syntax::Op,
};
use lemma_engine::parsing::{ParsedValue, TypeConstraintCommand};
use lemma_engine::{Analysis, Data, Engine, InputValue, Plan, Requirement, Value};
use rust_decimal::Decimal;

const PRICING: &str = r#"spec pricing 2026-01-01

data quantity: number
  -> minimum 1
  -> maximum 100

rule discount:
  0%
  unless quantity >= 10 then 10%
  unless quantity >= 50 then 20%

rule price:
  quantity * 20

rule total:
  price - price * discount
"#;

fn pricing() -> (Engine, Plan) {
    let mut engine = Engine::new();
    engine.load(("pricing.lemma", PRICING)).unwrap();
    let plan = engine.plan("pricing").unwrap();
    (engine, plan)
}

fn exact(actual: &Rational, numerator: u32, denominator: u32) {
    let expected = rationals::parts(&rationals::ratio(
        false,
        small(numerator),
        small(denominator),
    ));
    assert_eq!(actual.is_negative(), expected.is_negative());
    assert_eq!(actual.numerator().limbs, expected.numerator().limbs);
    assert_eq!(actual.denominator().limbs, expected.denominator().limbs);
}

fn check_price(plan: &Plan, quantity: InputValue, percent: u32, cents: u32) {
    let mut data = Data::new();
    data.insert("quantity", quantity);
    let answer = plan.evaluate("2026-01-01", "2026-01-01", data).unwrap();
    let Some(Value::Ratio(discount)) = answer["discount"].value() else {
        panic!("expected a discount ratio")
    };
    exact(&discount, percent, 100);
    let Some(Value::Number(total)) = answer["total"].value() else {
        panic!("expected a total")
    };
    exact(&total, cents, 100);
}

#[test]
fn pricing_thresholds_and_missing_quantity() {
    let (_, plan) = pricing();
    for (quantity, percent, cents) in [
        (1.into(), 0, 2000),
        (Decimal::new(999, 2).into(), 0, 19980),
        (10.into(), 10, 18000),
        (Decimal::new(4999, 2).into(), 10, 89982),
        (50.into(), 20, 80000),
        (InputValue::Fraction(225, 4), 20, 90000),
        (100.into(), 20, 160000),
    ] {
        check_price(&plan, quantity, percent, cents);
    }
    let missing = plan
        .evaluate("2026-01-01", "2026-01-01", Data::new())
        .unwrap();
    let violations = missing["total"].violations();
    assert_eq!(violations.len(), 1);
    assert_eq!(violations[0].path, "quantity");
    assert_eq!(violations[0].requirement, Requirement::Present);
    assert_eq!(
        plan.depends_on("2026-01-01", "total").unwrap(),
        ["discount", "price"]
    );
    assert_eq!(
        plan.needed_by("2026-01-01", "quantity").unwrap(),
        ["discount", "price", "total"]
    );
}

#[test]
fn selection_survives_catalog_replacement() {
    let (mut engine, plan) = pricing();
    let original = plan.analysis("2026-01-01").unwrap();
    engine
        .replace("pricing.lemma", &PRICING.replace("* 20", "* 30"))
        .unwrap();
    check_price(&plan, 10.into(), 10, 18000);
    let replacement = engine.plan("pricing").unwrap();
    price_multiplier(original, 20);
    price_multiplier(replacement.analysis("2026-01-01").unwrap(), 30);
    check_price(&replacement, 10.into(), 10, 27000);
}

fn reference(a: Analysis<'_>, id: usize) -> &Member {
    let program = a.program();
    let Node::Name(label) = program.exprs.nodes[id] else {
        panic!("expected a local reference")
    };
    a.member(program.root, label).unwrap()
}

fn literal(a: Analysis<'_>, id: usize, n: u32, d: u32) {
    let Node::Number(value) = &a.program().exprs.nodes[id] else {
        panic!("expected a number")
    };
    exact(value, n, d);
}

fn ratio(a: Analysis<'_>, id: usize, percent: u32) {
    let Node::Prim(Op::ToRatio, args) = &a.program().exprs.nodes[id] else {
        panic!("expected a ratio")
    };
    let &[number] = args.as_slice() else {
        panic!("expected one operand")
    };
    literal(a, number, percent, 100);
}

fn price_multiplier(a: Analysis<'_>, multiplier: u32) -> &Member {
    let price = a.root_member("price").unwrap();
    let Node::Prim(Op::Mul, operands) = &a.program().exprs.nodes[price.expr] else {
        panic!("expected multiplication")
    };
    let &[quantity, factor] = operands.as_slice() else {
        panic!("expected quantity and price")
    };
    literal(a, factor, multiplier, 1);
    reference(a, quantity)
}

#[test]
fn pricing_structure() {
    let (_, plan) = pricing();
    let a = plan.analysis("2026-01-01").unwrap();
    let p = a.program();
    assert!(std::ptr::eq(
        p,
        plan.analysis("2026-01-01").unwrap().program()
    ));
    assert!(std::ptr::eq(
        a.sources(),
        plan.analysis("2026-01-01").unwrap().sources()
    ));
    let nodes = &p.exprs.nodes;
    let total = a.root_member("ToTal").unwrap();
    let source = &a.sources().definitions[p.root].members[&total.label];
    assert_eq!(source.name, "total");
    assert_eq!(source.occurrences[0].file, "pricing.lemma");
    let Node::Prim(Op::Sub, operands) = &nodes[total.expr] else {
        panic!("expected subtraction")
    };
    let &[first, deduction] = operands.as_slice() else {
        panic!("expected price and deduction")
    };
    let Node::Prim(Op::Mul, operands) = &nodes[deduction] else {
        panic!("expected multiplication")
    };
    let &[second, rate] = operands.as_slice() else {
        panic!("expected price and discount")
    };
    let price = a.root_member("price").unwrap();
    assert!(std::ptr::eq(reference(a, first), price));
    assert!(std::ptr::eq(reference(a, second), price));
    let discount = reference(a, rate);
    assert!(std::ptr::eq(discount, a.root_member("discount").unwrap()));
    let checked = price_multiplier(a, 20);
    let quantity = a.root_member("QUANTITY").unwrap();
    assert_eq!(checked.about, quantity.label);
    assert_eq!(
        a.sources().definitions[p.root].members[&quantity.label].response,
        Some(checked.label)
    );
    let Node::Choose(raw, _, _) = nodes[checked.expr] else {
        panic!("expected a constrained input")
    };
    assert!(std::ptr::eq(reference(a, raw), quantity));
    assert!(matches!(nodes[quantity.expr],Node::Given(label,None) if label == quantity.label));
    assert!(a.root_member("quantity#checked").is_none());
    assert!(a.root_member("missing").is_none());
    let writable: Vec<_> = a.sources().definitions[p.root]
        .members
        .values()
        .filter(|m| plan.input_kind("2026-01-01", &m.name).is_ok())
        .map(|m| m.name.as_str())
        .collect();
    assert_eq!(writable, ["quantity"]);
    let bounds = plan.bounds("2026-01-01", "quantity").unwrap();
    assert_eq!(bounds.len(), 2);
    for (bound, (command, number)) in bounds.iter().zip([
        (TypeConstraintCommand::Minimum, 1),
        (TypeConstraintCommand::Maximum, 100),
    ]) {
        assert_eq!(bound.command, command);
        assert_eq!(bound.value, ParsedValue::Number(number.into()));
    }
    let Node::Choose(default, arms, _) = &nodes[discount.expr] else {
        panic!("expected discount branches")
    };
    ratio(a, *default, 0);
    assert_eq!(arms.len(), 2);
    for (arm, (threshold, percent)) in arms.iter().zip([(10, 10), (50, 20)]) {
        let Node::Prim(Op::Ge, args) = &nodes[arm.condition] else {
            panic!("expected an inclusive threshold")
        };
        let &[operand, limit] = args.as_slice() else {
            panic!("expected a quantity and a threshold")
        };
        assert!(std::ptr::eq(reference(a, operand), checked));
        literal(a, limit, threshold, 1);
        ratio(a, arm.value, percent);
    }
}

const ALIASES: &str = r#"
spec rate 2025-01-01
data amount: number -> default 3
rule net: amount * 2
spec rate 2026-01-01
data amount: number -> default 4
rule net: amount * 3

spec quote 2025
data principal: number -> suggest 7
uses primary: rate -> with amount: principal
uses secondary: rate
uses pinned: rate 2025-06-01
rule result: primary.net + secondary.net + pinned.net
"#;

fn select(source: &str, name: &str, date: &str) -> Plan {
    let mut engine = Engine::new();
    engine.load(source).unwrap();
    let plan = engine.plan(name).unwrap();
    plan.show(date).unwrap();
    plan
}

fn violation(outcome: &lemma_engine::Outcome, path: &str, requirement: Requirement) {
    let causes = outcome.violations();
    assert!(outcome.value().is_none());
    assert_eq!(causes.len(), 1);
    assert_eq!(causes[0].path, path);
    assert_eq!(causes[0].requirement, requirement);
}

#[test]
fn applications_keep_separate_bindings_and_selected_definitions() {
    use lemma_engine::core::program::Argument;
    let plan = select(ALIASES, "quote", "2026");
    let a = plan.analysis("2026-01-01").unwrap();
    let nodes = &a.program().exprs.nodes;
    let application = |name| {
        let member = a.root_member(name).unwrap();
        let expr = if name == "pinned" {
            member.expr
        } else {
            let Node::Choose(default, arms, _) = &nodes[member.expr] else {
                panic!("expected inherited selection")
            };
            assert!(matches!(nodes[*default], Node::Apply(..)));
            let [latest] = arms.as_slice() else {
                panic!("expected one change")
            };
            latest.value
        };
        let Node::Apply(d, label, args) = &nodes[expr] else {
            panic!("expected application")
        };
        let source = &a.sources().definitions[*d];
        let application = &a.sources().definitions[a.program().root].applications[label];
        if name == "pinned" {
            assert_eq!(application, name);
        } else {
            assert_eq!(
                application,
                &format!("{name}@{}", source.identity.effective_from.unwrap())
            );
        }
        assert!(std::ptr::eq(
            plan.identity_at("2026-01-01", name).unwrap(),
            &source.identity
        ));
        assert_eq!(source.identity.name, "rate");
        let amount = a.member(*d, source.label("amount").unwrap()).unwrap();
        (
            amount,
            args.as_slice(),
            source.identity.effective_from.unwrap(),
        )
    };
    let (primary, first, latest) = application("primary");
    let (secondary, second, same) = application("secondary");
    let (pinned, third, old) = application("pinned");
    assert_eq!(primary.expr, secondary.expr);
    assert_eq!(latest, same);
    assert!(old < latest);
    assert_eq!(
        plan.identity_at("2026-01-01", "PRIMARY")
            .unwrap()
            .effective_from,
        Some(latest)
    );
    let &[Argument { label, expr }] = first else {
        panic!("expected one binding")
    };
    assert_eq!(primary.label, label);
    let principal = a.root_member("principal").unwrap();
    assert!(std::ptr::eq(reference(a, expr), principal));
    assert!(matches!(nodes[principal.expr], Node::Given(_, None)));
    assert_eq!(
        plan.suggestion("2026-01-01", "principal"),
        Some(&ParsedValue::Number(7.into()))
    );
    assert!(second.is_empty() && third.is_empty());
    for (m, amount) in [(secondary, 4), (pinned, 3)] {
        let Node::Given(label, Some(id)) = nodes[m.expr] else {
            panic!("expected fallback")
        };
        assert_eq!(label, m.label);
        literal(a, id, amount, 1);
    }
    for path in ["principal", "SeCoNdArY.Amount", "pinned.amount"] {
        assert!(matches!(
            plan.input_kind("2026-01-01", path),
            Ok(lemma_engine::InputKind::Scalar(
                lemma_engine::parsing::PrimitiveKind::Number
            ))
        ));
        assert_eq!(plan.static_options("2026-01-01", path), Some([].as_slice()));
    }
    for path in ["primary.amount", "missing.amount", "secondary.net"] {
        assert!(plan.input_kind("2026-01-01", path).is_err());
        assert_eq!(plan.static_options("2026-01-01", path), None);
    }
    let missing = plan
        .evaluate("2026-01-01", "2026-01-01", Data::new())
        .unwrap();
    violation(&missing["result"], "principal", Requirement::Present);
    let supplied = plan
        .evaluate(
            "2026-01-01",
            "2026-01-01",
            lemma_engine::data! {"principal":5},
        )
        .unwrap();
    assert_eq!(supplied["result"], 33);
    let override_amount = plan
        .evaluate(
            "2026-01-01",
            "2026-01-01",
            lemma_engine::data! {"principal":5,"secondary.amount":2},
        )
        .unwrap();
    assert_eq!(override_amount["result"], 27);
    let prior = select(ALIASES, "quote", "2025-11");
    assert_eq!(
        prior
            .identity_at("2025-11", "secondary")
            .unwrap()
            .effective_from,
        Some(old)
    );
    assert_eq!(
        prior
            .evaluate("2025-11", "2025-11", lemma_engine::data! {"principal":5})
            .unwrap()["result"],
        22
    );
}

#[test]
fn static_options_distinguish_unrestricted_literal_and_request_domains() {
    let plan = select(
        r#"spec rates
data available: number list
rule amounts: available
data choice: number -> options amounts
data standard: number -> options 1.25, 2.5
data offer: standard
data free: number
rule result: choice"#,
        "rates",
        "2026",
    );
    assert_eq!(
        plan.static_options("2026-01-01", "free"),
        Some([].as_slice())
    );
    assert_eq!(
        plan.static_options("2026-01-01", "offer").unwrap(),
        &[
            ParsedValue::Number(Decimal::new(125, 2).into()),
            ParsedValue::Number(Decimal::new(25, 1).into()),
        ]
    );
    assert_eq!(plan.static_options("2026-01-01", "choice"), None);
    assert_eq!(plan.static_options("2026-01-01", "available"), None);
    let a = plan
        .evaluate(
            "2026-01-01",
            "2026-01-01",
            lemma_engine::data! {"available":[3,7]},
        )
        .unwrap();
    assert_eq!(
        a["result"].options("choice").unwrap(),
        [
            lemma_engine::Choice::Literal("3".into()),
            lemma_engine::Choice::Literal("7".into())
        ]
    );
}

#[test]
fn selected_constraints_require_request_data() {
    let plan = select(
        r#"spec pricing
data units: number -> minimum 2
spec pricing 2025
data units: number -> minimum 8
spec annual_return
data filed: date
uses shop: pricing -> effective filed
data sample: shop.units -> maximum 10
rule amount: sample"#,
        "annual_return",
        "2026",
    );
    assert!(plan.identity_at("2026-01-01", "shop").is_none());
    assert!(plan.bounds("2026-01-01", "sample").is_none());
    assert!(plan.static_options("2026-01-01", "shop.units").is_none());
    let run = |date: &str| {
        plan.evaluate(
            "2026-01-01",
            "2026-01-01",
            lemma_engine::data! {"filed":InputValue::Date(date.to_owned()),"sample":5},
        )
        .unwrap()
    };
    assert_eq!(run("2024")["amount"], 5);
    violation(&run("2025")["amount"], "sample", Requirement::Minimum);
}

#[test]
fn base_program_outlives_row_specializations() {
    let plan = select(
        r#"spec payment
data amount: number
spec invoice
uses payment
data payments: payment list
rule total: payments -> sum amount"#,
        "invoice",
        "2026",
    );
    let a = plan.analysis("2026-01-01").unwrap();
    let total = a.root_member("total").unwrap();
    let Node::Sum(..) = a.program().exprs.nodes[total.expr] else {
        panic!("expected row aggregation")
    };
    assert_eq!(
        plan.input_kind("2026-01-01", "payments").unwrap(),
        lemma_engine::InputKind::Rows
    );
    assert!(plan.static_options("2026-01-01", "payments").is_none());
    assert!(plan
        .static_options("2026-01-01", "payments.1.amount")
        .is_none());
    for (count, value) in [(1, 2), (3, 6), (0, 0)] {
        let rows: Vec<_> = (0..count)
            .map(|_| lemma_engine::data! {"amount":2})
            .collect();
        let answer = plan
            .evaluate(
                "2026-01-01",
                "2026-01-01",
                lemma_engine::data! {"payments":rows},
            )
            .unwrap();
        assert_eq!(answer["total"], value);
        assert!(std::ptr::eq(
            a.program(),
            plan.analysis("2026-01-01").unwrap().program()
        ));
        assert!(std::ptr::eq(
            total,
            plan.analysis("2026-01-01")
                .unwrap()
                .root_member("total")
                .unwrap()
        ));
    }
}

#[test]
fn exact_replay_uses_inherited_units_and_decimal_restrictions() {
    let plan = select(
        r#"spec settlement
data account: number
data portion: number
data share: ratio
data currency: measure
  -> unit eur: 1
  -> unit cent: 0.01
  -> minimum 0.01 eur
data price: currency
  -> maximum 10 eur
data rate: number -> precision 0.01
data charge: rate
rule due: price
rule third: portion
rule fraction: share
rule payable: charge"#,
        "settlement",
        "2026",
    );
    assert_eq!(plan.units("2026-01-01", "price").unwrap(), ["eur", "cent"]);
    let bounds = plan.bounds("2026-01-01", "price").unwrap();
    assert_eq!(bounds.len(), 2);
    for (command, magnitude, converted) in [
        (TypeConstraintCommand::Minimum, Decimal::new(1, 2), "1"),
        (TypeConstraintCommand::Maximum, Decimal::from(10), "1000"),
    ] {
        let bound = bounds
            .iter()
            .find(|bound| bound.command == command)
            .unwrap();
        assert_eq!(
            bound.value,
            ParsedValue::NumberWithUnit(magnitude.into(), "eur".to_owned())
        );
        assert_eq!(
            plan.constraint_magnitude("2026-01-01", "price", &bound.value, Some("cent"))
                .as_deref(),
            Some(converted)
        );
    }
    let precision = plan.bounds("2026-01-01", "charge").unwrap();
    assert_eq!(precision.len(), 1);
    assert_eq!(precision[0].command, TypeConstraintCommand::Precision);
    assert_eq!(
        precision[0].value,
        ParsedValue::Number(Decimal::new(1, 2).into())
    );
    let answer = plan
        .evaluate(
            "2026-01-01",
            "2026-01-01",
            lemma_engine::data! {
                "account":42,
                "portion":InputValue::Fraction(1,3),
                "share":InputValue::Percent(Decimal::new(125,1).into()),
                "price":InputValue::Amount(125.into(),"cent".into()),
                "charge":Decimal::new(123,2)
            },
        )
        .unwrap();
    for (name, n, d) in [("account", 42, 1), ("third", 1, 3), ("payable", 123, 100)] {
        let Some(Value::Number(number)) = answer[name].value() else {
            panic!("expected a number for {name}")
        };
        exact(&number, n, d);
    }
    let Some(Value::Ratio(fraction)) = answer["fraction"].value() else {
        panic!("expected percentage")
    };
    exact(&fraction, 1, 8);
    let Some(Value::Amount(amount, dimension)) = answer["due"].value() else {
        panic!("expected currency")
    };
    assert_eq!(dimension.len(), 1);
    assert_eq!(dimension[0].1, 1);
    exact(&amount, 5, 4);
    exact(&answer["due"].amount_in("eur").unwrap(), 5, 4);
    exact(&answer["due"].amount_in("cent").unwrap(), 125, 1);
    let invalid = plan
        .evaluate(
            "2026-01-01",
            "2026-01-01",
            lemma_engine::data! {
                "charge":Decimal::new(1234,3),
                "price":InputValue::Amount(1001.into(),"cent".into())
            },
        )
        .unwrap();
    let Some(Value::Number(rounded)) = invalid["payable"].value() else {
        panic!("expected a rounded number for payable")
    };
    exact(&rounded, 123, 100);
    violation(&invalid["due"], "price", Requirement::Maximum);
}

#[test]
fn request_errors_and_ordered_violations_remain_distinct() {
    let plan = select("spec split\ndata first_amount: number\ndata second_amount: number\nrule total: first_amount + second_amount","split","2026");
    assert!(
        matches!(plan.evaluate("2026","2026",lemma_engine::data!{"first_amount":InputValue::Fraction(1,0)}),
        Err(lemma_engine::Error::InvalidValue {path,..}) if path == "first_amount")
    );
    let answer = plan
        .evaluate("2026-01-01", "2026-01-01", Data::new())
        .unwrap();
    assert!(answer["total"].value().is_none());
    let causes = answer["total"].violations();
    assert_eq!(
        causes
            .iter()
            .map(|cause| (cause.path.as_str(), &cause.requirement))
            .collect::<Vec<_>>(),
        [
            ("first_amount", &Requirement::Present),
            ("second_amount", &Requirement::Present)
        ]
    );
}

#[test]
fn untaken_boolean_branches_are_still_visible() {
    let plan = select(
        r#"spec offer
data eligible: boolean
data approved: boolean
data credit: number
rule reduction:
  0
  unless eligible and approved then credit"#,
        "offer",
        "2026",
    );
    let answer = plan
        .evaluate(
            "2026-01-01",
            "2026-01-01",
            lemma_engine::data! {"eligible":false},
        )
        .unwrap();
    assert_eq!(answer["reduction"], 0);
    assert!(answer["reduction"].open().is_empty());
    let a = plan.analysis("2026-01-01").unwrap();
    let nodes = &a.program().exprs.nodes;
    let Node::Choose(default, arms, _) = &nodes[a.root_member("reduction").unwrap().expr] else {
        panic!("expected choice")
    };
    literal(a, *default, 0, 1);
    let [arm] = arms.as_slice() else {
        panic!("expected one branch")
    };
    let Node::And(terms) = &nodes[arm.condition] else {
        panic!("expected conjunction")
    };
    let &[first, second] = terms.as_slice() else {
        panic!("expected two terms")
    };
    for (expr, name) in [
        (first, "eligible"),
        (second, "approved"),
        (arm.value, "credit"),
    ] {
        assert!(std::ptr::eq(
            reference(a, expr),
            a.root_member(name).unwrap()
        ));
    }
}
