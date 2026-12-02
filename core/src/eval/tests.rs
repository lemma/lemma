//! Tests of `eval` on programs built by hand.

use crate::eval::cells::{path_push, value_bool};
use crate::eval::context::Ctx;
use crate::eval::heap::{Cell, Heap, Req, Seg};
use crate::eval::outcome::{Memo, Outcome};
use crate::eval::request::{ReqVal, Request};
use crate::eval::{eval, explain, intake, sweep};
use crate::ir::annotations::Annotations;
use crate::ir::program::{Argument, Branch, Definition, Exprs, Member, Node, Program};
use crate::ir::syntax::{Elem, Op, Ty};
use crate::math::orders::Order;
use crate::math::rationals::{self, Rational};

/// A program in the making: one table of expressions, definitions with members.
struct Builder {
    exprs: Exprs,
}

impl Builder {
    fn new() -> Builder {
        Builder {
            exprs: Exprs::new(),
        }
    }

    fn num(&mut self, n: i64) -> usize {
        self.exprs.intern(Node::Number(rationals::from_i64(n)))
    }

    fn name(&mut self, label: usize) -> usize {
        self.exprs.intern(Node::Name(label))
    }

    fn binder(&mut self, k: usize) -> usize {
        self.exprs.intern(Node::Binder(k))
    }

    fn prim(&mut self, op: Op, a: usize, b: usize) -> usize {
        self.exprs.intern(Node::Prim(op, vec![a, b]))
    }

    fn list(&mut self, items: &[i64]) -> usize {
        let mut es = Vec::new();
        let mut i = 0;
        while i < items.len() {
            es.push(self.num(items[i]));
            i += 1;
        }
        self.exprs.intern(Node::List(es, Elem::Number))
    }
}

fn number_member(label: usize, expr: usize) -> Member {
    Member {
        label,
        ty: Ty::Elem(Elem::Number),
        about: label,
        expr,
    }
}

fn definition(members: Vec<Member>) -> Definition {
    Definition {
        members,
        key: Vec::new(),
        tables: Vec::new(),
    }
}

fn empty_annotations() -> Annotations {
    Annotations {
        nodes: Vec::new(),
        members: Vec::new(),
        sizes: Vec::new(),
        unit_ranks: Vec::new(),
    }
}

fn program(b: Builder, definitions: Vec<Definition>) -> Program {
    Program {
        exprs: b.exprs,
        definitions,
        measures: Vec::new(),
        root: 0,
    }
}

/// The outcome of the member of the root definition with a label.
fn outcome_of<'a>(ctx: &Ctx, heap: &mut Heap, memo: &'a Memo, label: usize) -> &'a Outcome {
    let places = ctx.root_places(heap);
    let mut found = None;
    let mut i = 0;
    while i < places.len() {
        let m = &ctx.program.definitions[ctx.program.root].members[i];
        if m.label == label {
            found = Some(places[i]);
        }
        i += 1;
    }
    let place = found.expect("the member is of the root");
    let index = memo.index_of(place).expect("the place has an entry");
    &memo.entries[index].outcome
}

fn is_number(heap: &Heap, o: &Outcome, n: i64) -> bool {
    match o {
        Outcome::Val(v) => match &heap.cells[*v] {
            Cell::Num(q) => matches!(rationals::compare(q, &rationals::from_i64(n)), Order::Equal),
            _ => false,
        },
        Outcome::Violation(_) => false,
    }
}

fn requirement_of(heap: &Heap, o: &Outcome) -> Req {
    match o {
        Outcome::Violation(sources) => {
            assert_eq!(sources.len(), 1);
            match &heap.cells[sources[0]] {
                Cell::Source(_, Req::Present) => Req::Present,
                Cell::Source(_, Req::DivisorNotZero) => Req::DivisorNotZero,
                _ => panic!("a requirement that the tests do not name"),
            }
        }
        Outcome::Val(_) => panic!("a violation"),
    }
}

fn run(ctx: &Ctx) -> (Heap, Memo) {
    let mut heap = Heap::new();
    let memo = eval(ctx, &mut heap);
    (heap, memo)
}

#[test]
fn literals_and_prim() {
    let mut b = Builder::new();
    let two = b.num(2);
    let three = b.num(3);
    let a = b.name(0);
    let c = b.name(1);
    let sum = b.prim(Op::Add, a, c);
    let members = vec![
        number_member(0, two),
        number_member(1, three),
        number_member(2, sum),
    ];
    let ctx = Ctx::new(
        program(b, vec![definition(members)]),
        empty_annotations(),
        Request::new(),
    );
    let (mut heap, memo) = run(&ctx);
    let o = outcome_of(&ctx, &mut heap, &memo, 2);
    assert!(is_number(&heap, o, 5));
}

#[test]
fn choose_takes_the_last_true_branch() {
    let mut b = Builder::new();
    let default = b.num(1);
    let yes = b.exprs.intern(Node::Boolean(true));
    let two = b.num(2);
    let three = b.num(3);
    let branches = vec![
        Branch {
            condition: yes,
            value: two,
        },
        Branch {
            condition: yes,
            value: three,
        },
    ];
    let choose = b
        .exprs
        .intern(Node::Choose(default, branches, Ty::Elem(Elem::Number)));
    let members = vec![number_member(0, choose)];
    let ctx = Ctx::new(
        program(b, vec![definition(members)]),
        empty_annotations(),
        Request::new(),
    );
    let (heap, memo) = run(&ctx);
    assert!(is_number(
        &heap,
        &memo.entries[memo.entries.len() - 1].outcome,
        3
    ));
}

fn given_program(fallback: Option<i64>) -> Ctx {
    let mut b = Builder::new();
    let fb = fallback.map(|n| b.num(n));
    let given = b.exprs.intern(Node::Given(0, fb));
    let members = vec![number_member(0, given)];
    Ctx::new(
        program(b, vec![definition(members)]),
        empty_annotations(),
        Request::new(),
    )
}

#[test]
fn given_with_a_request_value() {
    let mut ctx = given_program(Some(9));
    let mut heap = Heap::new();
    let key = path_push(&mut heap, 0, Seg::Label(0));
    let value = ctx.request.add(ReqVal::Num(rationals::from_i64(7)));
    ctx.request.supply(key, value);
    assert!(intake(&ctx, &mut heap, 10));
    let memo = eval(&ctx, &mut heap);
    assert!(is_number(&heap, &memo.entries[0].outcome, 7));
}

#[test]
fn given_with_a_fallback() {
    let ctx = given_program(Some(9));
    let (heap, memo) = run(&ctx);
    assert!(is_number(
        &heap,
        &memo.entries[memo.entries.len() - 1].outcome,
        9
    ));
}

#[test]
fn given_present() {
    let ctx = given_program(None);
    let (heap, memo) = run(&ctx);
    let o = &memo.entries[0].outcome;
    assert!(matches!(requirement_of(&heap, o), Req::Present));
}

#[test]
fn a_list_with_filter_map_and_sum() {
    let mut b = Builder::new();
    let items = b.list(&[1, 2, 3, 4]);
    let all = b.name(0);
    let element = b.binder(0);
    let two = b.num(2);
    let ten = b.num(10);
    let big = b.prim(Op::Gt, element, two);
    let filtered = b.exprs.intern(Node::Filter(all, big));
    let kept = b.name(1);
    let scaled_body = b.prim(Op::Mul, element, ten);
    let mapped = b.exprs.intern(Node::Map(kept, scaled_body));
    let scaled = b.name(2);
    let total = b.exprs.intern(Node::Sum(scaled, element, Elem::Number));
    let list_ty = Ty::List(Elem::Number);
    let members = vec![
        Member {
            label: 0,
            ty: Ty::List(Elem::Number),
            about: 0,
            expr: items,
        },
        Member {
            label: 1,
            ty: Ty::List(Elem::Number),
            about: 1,
            expr: filtered,
        },
        Member {
            label: 2,
            ty: list_ty,
            about: 2,
            expr: mapped,
        },
        number_member(3, total),
    ];
    let ctx = Ctx::new(
        program(b, vec![definition(members)]),
        empty_annotations(),
        Request::new(),
    );
    let (mut heap, memo) = run(&ctx);
    let o = outcome_of(&ctx, &mut heap, &memo, 3);
    assert!(is_number(&heap, o, 70));
}

#[test]
fn a_projection_of_an_application() {
    let mut b = Builder::new();
    let four = b.num(4);
    let args = vec![Argument {
        label: 0,
        expr: four,
    }];
    let apply = b.exprs.intern(Node::Apply(1, 5, args));
    let child = b.name(0);
    let mut defs = Vec::new();
    let project = b
        .exprs
        .intern(Node::Project(child, 1, vec![1], Ty::Elem(Elem::Number)));
    let given = b.exprs.intern(Node::Given(0, None));
    let x = b.name(0);
    let two = b.num(2);
    let doubled = b.prim(Op::Mul, x, two);
    defs.push(definition(vec![
        Member {
            label: 0,
            ty: Ty::Elem(Elem::Inst(vec![1])),
            about: 0,
            expr: apply,
        },
        number_member(1, project),
    ]));
    defs.push(definition(vec![
        number_member(0, given),
        number_member(1, doubled),
    ]));
    let ctx = Ctx::new(program(b, defs), empty_annotations(), Request::new());
    let (mut heap, memo) = run(&ctx);
    let o = outcome_of(&ctx, &mut heap, &memo, 1);
    assert!(is_number(&heap, o, 8));
}

#[test]
fn a_violation_is_passed_on() {
    let mut b = Builder::new();
    let one = b.num(1);
    let zero = b.num(0);
    let quotient = b.prim(Op::Div, one, zero);
    let q = b.name(0);
    let plus = b.prim(Op::Add, q, one);
    let members = vec![number_member(0, quotient), number_member(1, plus)];
    let ctx = Ctx::new(
        program(b, vec![definition(members)]),
        empty_annotations(),
        Request::new(),
    );
    let (mut heap, memo) = run(&ctx);
    let first = outcome_of(&ctx, &mut heap, &memo, 0);
    assert!(matches!(requirement_of(&heap, first), Req::DivisorNotZero));
    let first_sources = match first {
        Outcome::Violation(s) => s.clone(),
        Outcome::Val(_) => panic!("a violation"),
    };
    match outcome_of(&ctx, &mut heap, &memo, 1) {
        Outcome::Violation(s) => assert_eq!(s, &first_sources),
        Outcome::Val(_) => panic!("a violation"),
    }
}

#[test]
fn a_present_source_does_not_hide_an_absorbing_value() {
    let mut b = Builder::new();
    let given = b.exprs.intern(Node::Given(0, None));
    let absent = b.name(0);
    let no = b.exprs.intern(Node::Boolean(false));
    let both = b.exprs.intern(Node::And(vec![absent, no]));
    let either = b.exprs.intern(Node::Or(vec![absent, no]));
    let members = vec![
        number_member(0, given),
        Member {
            label: 1,
            ty: Ty::Elem(Elem::Boolean),
            about: 1,
            expr: both,
        },
        Member {
            label: 2,
            ty: Ty::Elem(Elem::Boolean),
            about: 2,
            expr: either,
        },
    ];
    let ctx = Ctx::new(
        program(b, vec![definition(members)]),
        empty_annotations(),
        Request::new(),
    );
    let (mut heap, memo) = run(&ctx);
    let and_outcome = outcome_of(&ctx, &mut heap, &memo, 1);
    match and_outcome {
        Outcome::Val(v) => assert_eq!(*v, value_bool(&mut heap, false)),
        Outcome::Violation(_) => panic!("false absorbs"),
    }
    let or_outcome = outcome_of(&ctx, &mut heap, &memo, 2);
    assert!(matches!(requirement_of(&heap, or_outcome), Req::Present));
}

#[test]
fn sweep_and_explain_agree_with_eval() {
    let mut b = Builder::new();
    let items = b.list(&[1, 2]);
    let l = b.name(0);
    let element = b.binder(0);
    let total = b.exprs.intern(Node::Sum(l, element, Elem::Number));
    let unread = b.list(&[5, 6]);
    let members = vec![
        Member {
            label: 0,
            ty: Ty::List(Elem::Number),
            about: 0,
            expr: items,
        },
        number_member(1, total),
        Member {
            label: 2,
            ty: Ty::List(Elem::Number),
            about: 2,
            expr: unread,
        },
    ];
    let ctx = Ctx::new(
        program(b, vec![definition(members)]),
        empty_annotations(),
        Request::new(),
    );
    let mut heap = Heap::new();
    let by_eval = eval(&ctx, &mut heap);
    let by_sweep = sweep(&ctx, &mut heap);
    assert_eq!(by_sweep.entries.len(), by_eval.entries.len() + 2);
    let places = ctx.root_places(&mut heap);
    let by_explain = explain(&ctx, &mut heap, places[1]);
    let index = by_explain.index_of(places[1]).expect("an entry");
    assert!(is_number(&heap, &by_explain.entries[index].outcome, 3));
}

fn amount_of(heap: &Heap, o: &Outcome) -> (Rational, Vec<(usize, i64)>) {
    match o {
        Outcome::Val(v) => match &heap.cells[*v] {
            Cell::Amount(q, crate::ir::syntax::Meas::Dimension(d)) => (q.clone(), d.clone()),
            _ => panic!("an amount"),
        },
        Outcome::Violation(_) => panic!("a value"),
    }
}

/// A definition with a measure `0` of its own, whose unit `0` has the size 100.
fn unit_program(b: &mut Builder, members: Vec<Member>) -> Definition {
    let size = b.num(100);
    Definition {
        members,
        key: Vec::new(),
        tables: vec![crate::ir::program::Table {
            measure: 0,
            rows: vec![crate::ir::program::UnitRow { name: 0, size }],
        }],
    }
}

#[test]
fn a_unit_is_the_size_of_its_row() {
    let mut b = Builder::new();
    let me = b.exprs.intern(Node::SelfInstance);
    let unit = b.exprs.intern(Node::Unit(vec![crate::ir::program::Factor {
        instance: me,
        measure: 0,
        unit: 0,
        exponent: 1,
    }]));
    let dimension_ty = Ty::Elem(Elem::Measure(crate::ir::syntax::Meas::Dimension(vec![(
        0, 1,
    )])));
    let member = Member {
        label: 0,
        ty: dimension_ty,
        about: 0,
        expr: unit,
    };
    let def = unit_program(&mut b, vec![member]);
    let mut p = program(b, vec![def]);
    p.measures.push(crate::ir::program::MeasureDecl::Own);
    let ctx = Ctx::new(p, empty_annotations(), Request::new());
    let (mut heap, memo) = run(&ctx);
    let o = outcome_of(&ctx, &mut heap, &memo, 0);
    let (q, d) = amount_of(&heap, o);
    assert!(matches!(
        rationals::compare(&q, &rationals::from_i64(100)),
        Order::Equal
    ));
    assert_eq!(d, vec![(0, 1)]);
}

#[test]
fn a_supplied_amount_is_its_number_times_the_sizes() {
    let mut b = Builder::new();
    let given = b.exprs.intern(Node::Given(0, None));
    let dimension_ty = Ty::Elem(Elem::Measure(crate::ir::syntax::Meas::Dimension(vec![(
        0, 1,
    )])));
    let member = Member {
        label: 0,
        ty: dimension_ty,
        about: 0,
        expr: given,
    };
    let def = unit_program(&mut b, vec![member]);
    let mut p = program(b, vec![def]);
    p.measures.push(crate::ir::program::MeasureDecl::Own);
    let annotations = Annotations {
        nodes: vec![crate::ir::annotations::AnnNode {
            rank: 1,
            layer: 0,
            length: 1,
            total: 1,
            parts: Vec::new(),
        }],
        members: vec![crate::ir::annotations::MemberAnn {
            definition: 0,
            label: 0,
            root: 0,
        }],
        sizes: Vec::new(),
        unit_ranks: vec![crate::ir::annotations::UnitRank {
            definition: 0,
            measure: 0,
            unit: 0,
            rank: 0,
        }],
    };
    let mut ctx = Ctx::new(p, annotations, Request::new());
    let mut heap = Heap::new();
    let key = path_push(&mut heap, 0, Seg::Label(0));
    let factor = crate::eval::request::ReqFactor {
        path: 0,
        measure: 0,
        unit: 0,
        exponent: 1,
    };
    let value = ctx
        .request
        .add(ReqVal::Amount(rationals::from_i64(3), vec![factor]));
    ctx.request.supply(key, value);
    assert!(intake(&ctx, &mut heap, 10));
    let memo = eval(&ctx, &mut heap);
    let o = outcome_of(&ctx, &mut heap, &memo, 0);
    let (q, d) = amount_of(&heap, o);
    assert!(matches!(
        rationals::compare(&q, &rationals::from_i64(300)),
        Order::Equal
    ));
    assert_eq!(d, vec![(0, 1)]);
}

#[test]
fn a_request_for_no_member_is_not_accepted() {
    let ctx = given_program(None);
    let mut heap = Heap::new();
    let mut ctx = ctx;
    let key = path_push(&mut heap, 0, Seg::Label(5));
    let value = ctx.request.add(ReqVal::Num(rationals::from_i64(1)));
    ctx.request.supply(key, value);
    assert!(!intake(&ctx, &mut heap, 10));
}
