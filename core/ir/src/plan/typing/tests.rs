use super::fixtures::*;
use super::*;
use crate::ir::program::{Argument, Branch, Factor, Node};
use crate::ir::syntax::{Direction, KeyPart, Meas, Op, Part};
use crate::math::rationals;

fn at(p: &Program, d: usize, binders: Vec<Ty>, e: usize) -> Option<Ty> {
    least_type(
        p,
        &Scope {
            definition: d,
            binders,
        },
        e,
    )
}

fn is(t: &Option<Ty>, want: &Ty) -> bool {
    match t {
        Some(x) => same_ty(x, want),
        None => false,
    }
}

/// Definition 0 has `a`, `b` money, `t` time (labels 0, 1, 2), all given, and `xs` (3) a
/// list of instances of definition 1, whose member 0 is a number.
fn two_definitions() -> Program {
    let mut p = base();
    let a = given(&mut p, 0);
    let b = given(&mut p, 1);
    let t = given(&mut p, 2);
    let xs = given(&mut p, 3);
    let n = given(&mut p, 0);
    p.definitions.push(definition(vec![
        member(0, Ty::Elem(money()), 0, a),
        member(1, Ty::Elem(money()), 1, b),
        member(2, Ty::Elem(time()), 2, t),
        member(3, Ty::List(Elem::Inst(vec![1])), 3, xs),
    ]));
    p.definitions
        .push(definition(vec![member(0, Ty::Elem(Elem::Number), 0, n)]));
    p
}

#[test]
fn literals_and_names() {
    let mut p = two_definitions();
    let one = number(&mut p, 1);
    let yes = p.exprs.intern(Node::Boolean(true));
    let a = p.exprs.intern(Node::Name(0));
    let nothing = p.exprs.intern(Node::Name(9));
    let me = p.exprs.intern(Node::SelfInstance);
    let size = p.exprs.intern(Node::SizeOf(0, 0));
    assert!(is(&at(&p, 0, vec![], one), &Ty::Elem(Elem::Number)));
    assert!(is(&at(&p, 0, vec![], yes), &Ty::Elem(Elem::Boolean)));
    assert!(is(&at(&p, 0, vec![], a), &Ty::Elem(money())));
    assert!(at(&p, 0, vec![], nothing).is_none());
    assert!(is(&at(&p, 1, vec![], me), &Ty::Elem(Elem::Inst(vec![1]))));
    assert!(at(&p, 5, vec![], me).is_none());
    assert!(at(&p, 0, vec![], size).is_none());
    let text = p.exprs.intern(Node::Text(vec![0xD800]));
    assert!(at(&p, 0, vec![], text).is_none());
    let text = p.exprs.intern(Node::Text(vec![0x41, 0x10FFFF]));
    assert!(is(&at(&p, 0, vec![], text), &Ty::Elem(Elem::Text)));
}

#[test]
fn subsumption() {
    let mut p = two_definitions();
    let xs = p.exprs.intern(Node::Name(3));
    let scope = Scope {
        definition: 0,
        binders: vec![],
    };
    assert!(typed_as(&p, &scope, xs, &Ty::List(Elem::Inst(vec![1]))));
    assert!(typed_as(&p, &scope, xs, &Ty::List(Elem::Inst(vec![0, 1]))));
    assert!(!typed_as(&p, &scope, xs, &Ty::List(Elem::Inst(vec![0]))));
    assert!(!typed_as(&p, &scope, xs, &Ty::List(Elem::Inst(vec![1, 7]))));
    assert!(!typed_as(&p, &scope, xs, &Ty::Elem(Elem::Number)));
}

#[test]
fn arithmetic() {
    let mut p = two_definitions();
    let a = p.exprs.intern(Node::Name(0));
    let b = p.exprs.intern(Node::Name(1));
    let t = p.exprs.intern(Node::Name(2));
    let sum = p.exprs.intern(Node::Prim(Op::Add, vec![a, b]));
    let bad = p.exprs.intern(Node::Prim(Op::Add, vec![a, t]));
    let rate = p.exprs.intern(Node::Prim(Op::Div, vec![a, t]));
    let two = number(&mut p, 2);
    let square = p.exprs.intern(Node::Prim(Op::Pow, vec![a, two]));
    let one_half = p.exprs.intern(Node::Number(rationals::ratio(
        false,
        crate::math::naturals::from_u64(1),
        crate::math::naturals::from_u64(2),
    )));
    let root = p.exprs.intern(Node::Prim(Op::Pow, vec![a, one_half]));
    let beyond = number(&mut p, 2000);
    let too_much = p.exprs.intern(Node::Prim(Op::Pow, vec![a, beyond]));
    assert!(is(&at(&p, 0, vec![], sum), &Ty::Elem(money())));
    assert!(at(&p, 0, vec![], bad).is_none());
    assert!(is(
        &at(&p, 0, vec![], rate),
        &Ty::Elem(Elem::Measure(Meas::Dimension(vec![(0, 1), (1, -1)])))
    ));
    assert!(is(
        &at(&p, 0, vec![], square),
        &Ty::Elem(Elem::Measure(Meas::Dimension(vec![(0, 2)])))
    ));
    assert!(at(&p, 0, vec![], root).is_none());
    assert!(at(&p, 0, vec![], too_much).is_none());
}

#[test]
fn project_and_apply() {
    let mut p = two_definitions();
    let xs = p.exprs.intern(Node::Name(3));
    let x = p.exprs.intern(Node::First(xs));
    let n = p
        .exprs
        .intern(Node::Project(x, 0, vec![1], Ty::Elem(Elem::Number)));
    let wrong = p
        .exprs
        .intern(Node::Project(x, 0, vec![1], Ty::Elem(money())));
    assert!(is(&at(&p, 0, vec![], x), &Ty::Elem(Elem::Inst(vec![1]))));
    assert!(is(&at(&p, 0, vec![], n), &Ty::Elem(Elem::Number)));
    assert!(at(&p, 0, vec![], wrong).is_none());
    let three = number(&mut p, 3);
    let call = p.exprs.intern(Node::Apply(
        1,
        0,
        vec![Argument {
            label: 0,
            expr: three,
        }],
    ));
    let unbound = p.exprs.intern(Node::Apply(
        1,
        0,
        vec![Argument {
            label: 4,
            expr: three,
        }],
    ));
    let text = p.exprs.intern(Node::Text(vec![65]));
    let ill = p.exprs.intern(Node::Apply(
        1,
        0,
        vec![Argument {
            label: 0,
            expr: text,
        }],
    ));
    assert!(is(&at(&p, 0, vec![], call), &Ty::Elem(Elem::Inst(vec![1]))));
    assert!(at(&p, 0, vec![], unbound).is_none());
    assert!(at(&p, 0, vec![], ill).is_none());
    let outside = p.exprs.intern(Node::Apply(7, 0, vec![]));
    assert!(at(&p, 0, vec![], outside).is_none());
}

#[test]
fn list_operators() {
    let mut p = two_definitions();
    let xs = p.exprs.intern(Node::Name(3));
    let b0 = p.exprs.intern(Node::Binder(0));
    let n = p
        .exprs
        .intern(Node::Project(b0, 0, vec![1], Ty::Elem(Elem::Number)));
    let one = number(&mut p, 1);
    let positive = p.exprs.intern(Node::Prim(Op::Lt, vec![one, n]));
    let map = p.exprs.intern(Node::Map(xs, n));
    let filter = p.exprs.intern(Node::Filter(xs, positive));
    let sort = p.exprs.intern(Node::Sort(xs, n, Direction::Asc));
    let find = p.exprs.intern(Node::Find(xs, positive));
    let any = p.exprs.intern(Node::Any(xs, positive));
    let sum = p.exprs.intern(Node::Sum(xs, n, Elem::Number));
    let sum_money = p.exprs.intern(Node::Sum(xs, n, money()));
    let product = p.exprs.intern(Node::Product(xs, n));
    let escaped = p.exprs.intern(Node::Map(xs, b0));
    let outside = p.exprs.intern(Node::Binder(0));
    assert!(is(&at(&p, 0, vec![], map), &Ty::List(Elem::Number)));
    assert!(is(
        &at(&p, 0, vec![], filter),
        &Ty::List(Elem::Inst(vec![1]))
    ));
    assert!(is(&at(&p, 0, vec![], sort), &Ty::List(Elem::Inst(vec![1]))));
    assert!(is(&at(&p, 0, vec![], find), &Ty::Elem(Elem::Inst(vec![1]))));
    assert!(is(&at(&p, 0, vec![], any), &Ty::Elem(Elem::Boolean)));
    assert!(is(&at(&p, 0, vec![], sum), &Ty::Elem(Elem::Number)));
    assert!(at(&p, 0, vec![], sum_money).is_none());
    assert!(is(&at(&p, 0, vec![], product), &Ty::Elem(Elem::Number)));
    assert!(is(
        &at(&p, 0, vec![], escaped),
        &Ty::List(Elem::Inst(vec![1]))
    ));
    assert!(at(&p, 0, vec![], outside).is_none());
    assert!(is(
        &at(&p, 0, vec![Ty::Elem(Elem::Text)], outside),
        &Ty::Elem(Elem::Text)
    ));
}

#[test]
fn append_joins_instances() {
    let mut p = two_definitions();
    let xs = p.exprs.intern(Node::Name(3));
    let empty0 = p.exprs.intern(Node::List(vec![], Elem::Inst(vec![0])));
    let empty1 = p.exprs.intern(Node::List(vec![], Elem::Inst(vec![1])));
    let numbers = p.exprs.intern(Node::List(vec![], Elem::Number));
    let join = p.exprs.intern(Node::Append(xs, empty0));
    let same = p.exprs.intern(Node::Append(xs, empty1));
    let mixed = p.exprs.intern(Node::Append(xs, numbers));
    let ranks = p.exprs.intern(Node::List(vec![], Elem::Inst(vec![5])));
    let outside = p.exprs.intern(Node::Append(xs, ranks));
    assert!(is(
        &at(&p, 0, vec![], join),
        &Ty::List(Elem::Inst(vec![0, 1]))
    ));
    assert!(is(&at(&p, 0, vec![], same), &Ty::List(Elem::Inst(vec![1]))));
    assert!(at(&p, 0, vec![], mixed).is_none());
    assert!(at(&p, 0, vec![], outside).is_none());
}

#[test]
fn rows_and_binders() {
    let mut p = two_definitions();
    let rows = Ty::List(Elem::Row(0));
    let b0 = p.exprs.intern(Node::Binder(0));
    let b1 = p.exprs.intern(Node::Binder(1));
    let both = p.exprs.intern(Node::Append(b0, b0));
    let mixed = p.exprs.intern(Node::Append(b0, b1));
    let more = vec![rows.clone_for_test(), Ty::List(Elem::Inst(vec![1]))];
    assert!(is(
        &at(&p, 0, more.clone_for_test(), both),
        &Ty::List(Elem::Row(0))
    ));
    assert!(is(
        &at(&p, 1, more.clone_for_test(), both),
        &Ty::List(Elem::Inst(vec![0]))
    ));
    assert!(is(
        &at(&p, 0, more.clone_for_test(), mixed),
        &Ty::List(Elem::Inst(vec![0, 1]))
    ));
}

#[test]
fn choose_violate_range() {
    let mut p = two_definitions();
    let a = p.exprs.intern(Node::Name(0));
    let b = p.exprs.intern(Node::Name(1));
    let yes = p.exprs.intern(Node::Boolean(true));
    let pick = p.exprs.intern(Node::Choose(
        a,
        vec![Branch {
            condition: yes,
            value: b,
        }],
        Ty::Elem(money()),
    ));
    let wrong = p.exprs.intern(Node::Choose(
        a,
        vec![Branch {
            condition: a,
            value: b,
        }],
        Ty::Elem(money()),
    ));
    let stop = p
        .exprs
        .intern(Node::Violate(0, vec![a, yes], Ty::Elem(Elem::Number)));
    let xs = p.exprs.intern(Node::Name(3));
    let bad_goal = p
        .exprs
        .intern(Node::Violate(0, vec![xs], Ty::Elem(Elem::Number)));
    let span = p.exprs.intern(Node::Range(a, b));
    let lo = p.exprs.intern(Node::Lower(span));
    let inside = p.exprs.intern(Node::Member(a, span));
    assert!(is(&at(&p, 0, vec![], pick), &Ty::Elem(money())));
    assert!(at(&p, 0, vec![], wrong).is_none());
    assert!(is(&at(&p, 0, vec![], stop), &Ty::Elem(Elem::Number)));
    assert!(at(&p, 0, vec![], bad_goal).is_none());
    assert!(is(
        &at(&p, 0, vec![], span),
        &Ty::Elem(Elem::Range(crate::ir::syntax::RangeOf::Measure(
            Meas::Dimension(vec![(0, 1)])
        )))
    ));
    assert!(is(&at(&p, 0, vec![], lo), &Ty::Elem(money())));
    assert!(is(&at(&p, 0, vec![], inside), &Ty::Elem(Elem::Boolean)));
    let _ = Part::Text;
}

#[test]
fn units() {
    let mut p = two_definitions();
    let size = number(&mut p, 1);
    p.definitions[1].tables.push(table(0, vec![(7, size)]));
    let me = p.exprs.intern(Node::SelfInstance);
    let ok = p.exprs.intern(Node::Unit(vec![Factor {
        instance: me,
        measure: 0,
        unit: 7,
        exponent: 1,
    }]));
    let missing = p.exprs.intern(Node::Unit(vec![Factor {
        instance: me,
        measure: 0,
        unit: 8,
        exponent: 1,
    }]));
    let zero = p.exprs.intern(Node::Unit(vec![Factor {
        instance: me,
        measure: 0,
        unit: 7,
        exponent: 0,
    }]));
    let nothing = p.exprs.intern(Node::Unit(vec![]));
    assert!(is(&at(&p, 1, vec![], ok), &Ty::Elem(money())));
    assert!(at(&p, 1, vec![], missing).is_none());
    assert!(at(&p, 1, vec![], zero).is_none());
    assert!(at(&p, 1, vec![], nothing).is_none());
    assert!(at(&p, 0, vec![], ok).is_none());
}

#[test]
fn tables_with_keys() {
    let mut p = two_definitions();
    p.definitions[1].key = vec![0];
    let xs = p.exprs.intern(Node::Name(3));
    let index = p.exprs.intern(Node::Index(xs));
    let one = number(&mut p, 1);
    let find = p.exprs.intern(Node::Lookup(index, vec![one]));
    let two_keys = p.exprs.intern(Node::Lookup(index, vec![one, one]));
    let unique = p.exprs.intern(Node::Unique(xs));
    let keyed = Ty::Keyed(vec![1], vec![KeyPart::Plain(Part::Number)]);
    assert!(is(&at(&p, 0, vec![], index), &keyed));
    assert!(is(&at(&p, 0, vec![], find), &Ty::Elem(Elem::Inst(vec![1]))));
    assert!(at(&p, 0, vec![], two_keys).is_none());
    assert!(is(&at(&p, 0, vec![], unique), &Ty::Elem(Elem::Boolean)));
    let rows = p.exprs.intern(Node::First(index));
    assert!(is(&at(&p, 0, vec![], rows), &Ty::Elem(Elem::Inst(vec![1]))));
    let scope = Scope {
        definition: 0,
        binders: vec![],
    };
    assert!(typed_as(&p, &scope, index, &Ty::List(Elem::Inst(vec![1]))));
    // no key: not indexable
    p.definitions[1].key = vec![];
    let mut q = two_definitions();
    let xq = q.exprs.intern(Node::Name(3));
    let iq = q.exprs.intern(Node::Index(xq));
    assert!(at(&q, 0, vec![], iq).is_none());
}

trait CloneForTest {
    fn clone_for_test(&self) -> Self;
}

impl CloneForTest for Ty {
    fn clone_for_test(&self) -> Ty {
        clone_ty(self)
    }
}

impl CloneForTest for Vec<Ty> {
    fn clone_for_test(&self) -> Vec<Ty> {
        let mut out = Vec::new();
        for t in self {
            out.push(clone_ty(t));
        }
        out
    }
}
