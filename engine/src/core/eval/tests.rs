//! Tests of `eval` on programs built by hand.

use crate::eval::cells::{path_push, value_bool};
use crate::eval::context::{Ctx, Prepared};
use crate::eval::heap::{number_draft, Cell, Draft, Heap, Measure, Req, Requirement, Seg};
use crate::eval::outcome::Place;
use crate::eval::outcome::{same_place, Memo, Outcome};
use crate::eval::request::{ReqVal, Request};
use crate::eval::stacks::IdStack;
use crate::eval::storage::Stop;
use crate::eval::{eval, explain, intake, sweep, total};
use crate::ir::annotations::{AnnNode, Annotations, MemberAnn};
use crate::ir::program::{Argument, Branch, Definition, Exprs, Member, Node, Program};
use crate::ir::syntax::{Elem, KeyPart, Op, Part, RangeOf, Ty};
use crate::math::orders::Order;
use crate::math::rationals::{self, Rational};
use crate::plan::plan;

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
        row_arguments: Vec::new(),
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

/// The searches of the program and the annotations that the tables of `Prepared` replace, as
/// they were: each the first match in order.
mod search {
    use super::IdStack;
    use crate::ir::annotations::Annotations;
    use crate::ir::program::{Node, Program};

    pub fn member_index(p: &Program, d: usize, label: usize) -> Option<usize> {
        if d >= p.definitions.len() {
            return None;
        }
        let mut found = None;
        let mut i = 0;
        while found.is_none() && i < p.definitions[d].members.len() {
            if p.definitions[d].members[i].label == label {
                found = Some(i);
            }
            i += 1;
        }
        found
    }

    pub fn size_row(p: &Program, d: usize, measure: usize, unit: usize) -> Option<usize> {
        if d >= p.definitions.len() {
            return None;
        }
        let definition = &p.definitions[d];
        let mut table = None;
        let mut t = 0;
        while table.is_none() && t < definition.tables.len() {
            if definition.tables[t].measure == measure {
                table = Some(&definition.tables[t]);
            }
            t += 1;
        }
        match table {
            None => None,
            Some(table) => {
                let mut found = None;
                let mut r = 0;
                while found.is_none() && r < table.rows.len() {
                    if table.rows[r].name == unit {
                        found = Some(table.rows[r].size);
                    }
                    r += 1;
                }
                found
            }
        }
    }

    pub fn size_of_expr(p: &Program, measure: usize, unit: usize) -> Option<usize> {
        p.exprs.find(&Node::SizeOf(measure, unit))
    }

    pub fn member_rank(a: &Annotations, d: usize, label: usize) -> usize {
        let mut found = false;
        let mut rank = 0;
        let mut i = 0;
        while !found && i < a.members.len() {
            let m = &a.members[i];
            if m.definition == d && m.label == label {
                found = true;
                rank = a.nodes[m.root].rank;
            }
            i += 1;
        }
        rank
    }

    pub fn unit_rank(a: &Annotations, d: usize, measure: usize, unit: usize) -> usize {
        let mut found = false;
        let mut rank = 0;
        let mut i = 0;
        while !found && i < a.unit_ranks.len() {
            let u = &a.unit_ranks[i];
            if u.definition == d && u.measure == measure && u.unit == unit {
                found = true;
                rank = u.rank;
            }
            i += 1;
        }
        rank
    }

    fn application_in(p: &Program, root: usize, name: usize) -> Option<usize> {
        let mut seen = vec![false; p.exprs.nodes.len()];
        let mut stack = IdStack::new();
        stack.push(root);
        let mut found = None;
        while found.is_none() && !stack.is_empty() {
            let id = stack.pop();
            if !seen[id] {
                seen[id] = true;
                let node = &p.exprs.nodes[id];
                if let Node::Apply(_, n, _) = node {
                    if *n == name {
                        found = Some(id);
                    }
                }
                let parts = crate::plan::occurrences::node_parts(node);
                let mut i = if crate::plan::occurrences::body_op(node).is_some() {
                    1
                } else {
                    parts.len()
                };
                while i > 0 {
                    i -= 1;
                    stack.push(parts[i]);
                }
            }
        }
        found
    }

    pub fn application(p: &Program, d: usize, name: usize) -> Option<(Option<usize>, usize)> {
        if d >= p.definitions.len() {
            return None;
        }
        let definition = &p.definitions[d];
        let mut found = None;
        let mut i = 0;
        while found.is_none() && i < definition.members.len() {
            if let Some(e) = application_in(p, definition.members[i].expr, name) {
                found = Some((Some(definition.members[i].label), e));
            }
            i += 1;
        }
        let mut t = 0;
        while found.is_none() && t < definition.tables.len() {
            let mut r = 0;
            while found.is_none() && r < definition.tables[t].rows.len() {
                if let Some(e) = application_in(p, definition.tables[t].rows[r].size, name) {
                    found = Some((None, e));
                }
                r += 1;
            }
            t += 1;
        }
        found
    }
}

/// Every lookup of the context agrees with the search it replaces, for every key whose parts are
/// below the numbers the program and the annotations use, plus one.
fn agrees_with_search(prepared: &Prepared) {
    let request = Request::new();
    let ctx = Ctx::new(prepared, &request);
    let p = &prepared.program;
    let a = &prepared.annotations;
    let mut most = p.definitions.len() + p.measures.len();
    let mut i = 0;
    while i < p.exprs.nodes.len() {
        match &p.exprs.nodes[i] {
            Node::Apply(f, n, _) => most = most.max(*f).max(*n),
            Node::SizeOf(m, u) => most = most.max(*m).max(*u),
            _ => {}
        }
        i += 1;
    }
    for definition in &p.definitions {
        for m in &definition.members {
            most = most.max(m.label);
        }
        for t in &definition.tables {
            most = most.max(t.measure);
            for r in &t.rows {
                most = most.max(r.name);
            }
        }
    }
    for m in &a.members {
        most = most.max(m.definition).max(m.label);
    }
    for u in &a.unit_ranks {
        most = most.max(u.definition).max(u.measure).max(u.unit);
    }
    let bound = most + 2;
    for x in 0..bound {
        for y in 0..bound {
            assert_eq!(ctx.member_index(x, y), search::member_index(p, x, y));
            assert_eq!(ctx.application(x, y), search::application(p, x, y));
            assert_eq!(ctx.member_rank(x, y), search::member_rank(a, x, y));
            let size_of = search::size_of_expr(p, x, y);
            assert_eq!(ctx.tables.size_of.get((x, y, 0)), size_of);
            if let Some(e) = size_of {
                assert_eq!(ctx.size_of_expr(x, y), e);
            }
            for z in 0..bound {
                assert_eq!(ctx.size_row(x, y, z), search::size_row(p, x, y, z));
                assert_eq!(ctx.unit_rank(x, y, z), search::unit_rank(a, x, y, z));
            }
        }
    }
}

/// What the contexts of a program share, whose lookups are checked against the searches they
/// replace.
fn prepare(p: Program, a: Annotations) -> Prepared {
    let prepared = Prepared::new(p, a).expect("BUG: the machine has room for the program");
    agrees_with_search(&prepared);
    prepared
}

/// The outcome of the member of the root definition with a label.
fn outcome_of<'a>(ctx: Ctx, heap: &mut Heap, memo: &'a Memo, label: usize) -> &'a Outcome {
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
            Cell::Num(x) => matches!(
                rationals::compare(&heap.rational(*x), &rationals::from_i64(n)),
                Order::Equal
            ),
            _ => false,
        },
        Outcome::Violation(_) => false,
    }
}

fn assert_shape_source(heap: &Heap, id: usize) {
    let [source] = heap.sources_of(id) else {
        panic!("expected exactly one shape requirement")
    };
    assert!(matches!(
        heap.cells[*source],
        Cell::Source(_, Req::Shape(_))
    ));
}

fn requirement_of(heap: &Heap, o: &Outcome) -> Requirement {
    match o {
        Outcome::Violation(v) => {
            let sources = heap.sources_of(*v);
            assert_eq!(sources.len(), 1);
            match &heap.cells[sources[0]] {
                Cell::Source(_, Req::Present) => Requirement::Present,
                Cell::Source(_, Req::DivisorNotZero) => Requirement::DivisorNotZero,
                Cell::Source(_, Req::WithinExactLimit(op)) => Requirement::WithinExactLimit(*op),
                Cell::Source(_, Req::InsideDomain(op, span)) => {
                    Requirement::InsideDomain(*op, heap.ids_of(*span).to_vec())
                }
                _ => panic!("a requirement that the tests do not name"),
            }
        }
        Outcome::Val(_) => panic!("a violation"),
    }
}

fn run(ctx: Ctx) -> (Heap, Memo) {
    let mut heap = Heap::new();
    let memo = eval(ctx, &mut heap).unwrap();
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
    let prepared = prepare(program(b, vec![definition(members)]), empty_annotations());
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let (mut heap, memo) = run(ctx);
    let o = outcome_of(ctx, &mut heap, &memo, 2);
    assert!(is_number(&heap, o, 5));
}

#[test]
fn reading_an_operand_preserves_the_prior_allocations_and_checks_its_dimension_last() {
    use crate::eval::cells::{try_operand_of, value_of_operand};
    use crate::eval::storage::Reservations;
    use crate::math::naturals;
    use crate::primitives::{Operand, Sc};

    let mut heap = Heap::new();
    let value = value_of_operand(
        &mut heap,
        Operand {
            sc: Sc::Num(rationals::whole(true, naturals::unit(4))),
            dimension: vec![(1, 1), (3, -1)],
        },
    );
    let text = heap.intern(Draft::Text(&[65, 66, 67]));
    let mut host = Reservations {
        sizes: vec![8],
        grants: usize::MAX,
    };
    let Some(Operand {
        sc: Sc::Num(q),
        dimension,
    }) = try_operand_of(&heap, value, &mut host).unwrap()
    else {
        panic!("expected a measured number")
    };
    assert!(rationals::same(
        &q,
        &rationals::whole(true, naturals::unit(4))
    ));
    assert_eq!(dimension, [(1, 1), (3, -1)]);
    assert_eq!(host.sizes, [8, 5, 1, 2]);
    for grants in 1..host.sizes.len() {
        let mut denied = Reservations {
            sizes: vec![8],
            grants,
        };
        assert!(matches!(
            try_operand_of(&heap, value, &mut denied),
            Err(Stop::Refused)
        ));
        assert_eq!(denied.sizes, host.sizes[..=grants]);
    }
    host.grants = host.sizes.len();
    assert!(matches!(
        try_operand_of(&heap, text, &mut host),
        Err(Stop::Refused)
    ));
    assert_eq!(host.sizes, [8, 5, 1, 2, 3]);
}

#[test]
fn arithmetic_retries_preserve_values_and_the_step_in_a_rounding_violation() {
    use crate::eval::machine::run_place;
    use crate::eval::outcome::Stepped;
    use crate::math::naturals;

    for op in [
        Op::Abs,
        Op::Add,
        Op::Div,
        Op::Round,
        Op::TextLength,
        Op::Sqrt,
        Op::Pow,
        Op::Log,
    ] {
        let mut b = Builder::new();
        let huge = b
            .exprs
            .intern(Node::Number(rationals::whole(true, naturals::unit(4))));
        let one = b.num(1);
        let zero = b.num(0);
        let text = b.exprs.intern(Node::Text(vec![0x1f384, 0x00e9, 0x6a]));
        let args = match op {
            Op::Abs => vec![huge],
            Op::Add => vec![huge, one],
            Op::Div => vec![one, zero],
            Op::Round => vec![one, huge],
            Op::TextLength => vec![text],
            Op::Sqrt => vec![b.num(16)],
            Op::Log => vec![huge],
            Op::Pow => {
                let third = b
                    .exprs
                    .intern(Node::Number(rationals::small_of(false, 1, 3)));
                vec![b.num(-8), third]
            }
            _ => unreachable!(),
        };
        let result = b.exprs.intern(Node::Prim(op, args.clone()));
        let prepared = prepare(
            program(b, vec![definition(vec![number_member(0, result)])]),
            empty_annotations(),
        );
        let request = Request::new();
        let ctx = Ctx::new(&prepared, &request);

        let setup = || {
            let mut heap = Heap::new();
            let root = ctx.root_places(&mut heap)[0];
            let mut memo = Memo::new();
            for &expr in &args {
                run_place(
                    ctx,
                    &mut heap,
                    &mut memo,
                    Place {
                        frame: root.frame,
                        expr,
                    },
                )
                .unwrap();
            }
            (heap, memo, root)
        };

        let (mut heap, memo, root) = setup();
        let result_capacity = heap.cells.len() + 1;
        let (done, sizes) = replay_step(ctx, &mut heap, &memo, root, usize::MAX);
        let Ok(Stepped::Done(reads, out)) = done else {
            panic!("expected an arithmetic result")
        };
        assert_eq!(reads.iter().map(|p| p.expr).collect::<Vec<_>>(), args);
        assert_eq!(sizes[0], args.len());
        match (op, out) {
            (Op::Abs | Op::Add, Outcome::Val(id)) => {
                let Cell::Num(n) = heap.cells[id] else {
                    panic!("expected a number")
                };
                let expected = match op {
                    Op::Abs => rationals::whole(false, naturals::unit(4)),
                    Op::Add => rationals::whole(
                        true,
                        naturals::Natural {
                            limbs: vec![u32::MAX; 4],
                        },
                    ),
                    _ => unreachable!(),
                };
                assert!(rationals::same(&heap.rational(n), &expected));
            }
            (Op::TextLength, _) => {
                assert!(is_number(&heap, &out, 3));
                // One read, one outcome, one operand ID and the new result cell.
                assert_eq!(sizes, [1, 1, 1, result_capacity]);
            }
            (Op::Sqrt, _) => {
                assert!(is_number(&heap, &out, 4));
                assert!(sizes.len() > 4);
            }
            (Op::Pow, _) => {
                assert!(is_number(&heap, &out, -2));
                assert!(sizes.len() > 4);
            }
            (Op::Log, _) => {
                let Requirement::InsideDomain(Op::Log, operands) = requirement_of(&heap, &out)
                else {
                    panic!("expected the logarithm domain violation")
                };
                let [operand] = operands.as_slice() else {
                    panic!("expected only the rejected operand")
                };
                let Cell::Num(value) = heap.cells[*operand] else {
                    panic!("expected the negative logarithm argument")
                };
                assert!(rationals::same(
                    &heap.rational(value),
                    &rationals::whole(true, naturals::unit(4))
                ));
            }
            (Op::Div, _) => assert_eq!(requirements_of(&heap, &out), ["divisorNotZero"]),
            (Op::Round, Outcome::Violation(id)) => {
                let [source] = heap.sources_of(id) else {
                    panic!("expected one failed requirement")
                };
                let Cell::Source(_, Req::StepPositive(step)) = heap.cells[*source] else {
                    panic!("expected the rejected step")
                };
                let Cell::Num(value) = heap.cells[step] else {
                    panic!("expected a numeric step")
                };
                assert!(rationals::same(
                    &heap.rational(value),
                    &rationals::whole(true, naturals::unit(4))
                ));
            }
            _ => panic!("unexpected arithmetic result"),
        }
        for grants in 0..sizes.len() {
            let (mut partial, memo, root) = setup();
            let (denied, calls) = replay_step(ctx, &mut partial, &memo, root, grants);
            assert!(matches!(denied, Err(Stop::Refused)));
            assert_eq!(calls, sizes[..=grants]);
            let (retry, _) = replay_step(ctx, &mut partial, &memo, root, usize::MAX);
            let Ok(Stepped::Done(_, value)) = retry else {
                panic!("expected a completed retry")
            };
            match (value, out) {
                (Outcome::Val(a), Outcome::Val(b))
                | (Outcome::Violation(a), Outcome::Violation(b)) => assert_eq!(a, b),
                _ => panic!("a retry changed the kind of outcome"),
            }
        }
    }
}

#[test]
fn binary_primitives_suspend_in_order_and_replay_both_reads() {
    use crate::eval::{eval_with_roots, machine::run_place, outcome::Stepped, steps::step};

    for rhs in [7, 11] {
        let mut b = Builder::new();
        let left = b.num(7);
        let right = b.num(rhs);
        let sum = b.prim(Op::Add, left, right);
        let members = vec![number_member(0, sum)];
        let prepared = prepare(program(b, vec![definition(members)]), empty_annotations());
        let request = Request::new();
        let ctx = Ctx::new(&prepared, &request);
        let mut heap = Heap::new();
        let root = ctx.root_places(&mut heap)[0];
        let mut memo = Memo::new();
        for expr in [left, right] {
            let input = Place {
                frame: root.frame,
                expr,
            };
            if memo.index_of(input).is_none() {
                assert!(matches!(step(ctx, &mut heap, &memo, root, 0),
                    Stepped::Need(p, 0) if same_place(p, input)));
                run_place(ctx, &mut heap, &mut memo, input).unwrap();
            }
        }
        let Stepped::Done(reads, outcome) = step(ctx, &mut heap, &memo, root, 0) else {
            panic!("BUG: both operands have outcomes");
        };
        assert_eq!(
            reads.iter().map(|p| p.expr).collect::<Vec<_>>(),
            [left, right]
        );
        assert!(is_number(&heap, &outcome, 7 + rhs));

        let mut fresh = Heap::new();
        let (answer, roots) = eval_with_roots(ctx, &mut fresh).unwrap();
        assert!(same_place(roots[0], root));
        let i = answer.index_of(roots[0]).expect("root outcome");
        assert!(is_number(&fresh, &answer.entries[i].outcome, 7 + rhs));
    }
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
    let prepared = prepare(program(b, vec![definition(members)]), empty_annotations());
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let (heap, memo) = run(ctx);
    assert!(is_number(
        &heap,
        &memo.entries[memo.entries.len() - 1].outcome,
        3
    ));
}

pub(super) fn given_program(fallback: Option<i64>) -> Prepared {
    let mut b = Builder::new();
    let fb = fallback.map(|n| b.num(n));
    let given = b.exprs.intern(Node::Given(0, fb));
    let members = vec![number_member(0, given)];
    prepare(program(b, vec![definition(members)]), empty_annotations())
}

#[test]
fn given_with_a_request_value() {
    let prepared = given_program(Some(9));
    let mut request = Request::new();
    let mut heap = Heap::new();
    let key = path_push(&mut heap, 0, Seg::Label(0));
    let value = request.add(ReqVal::Num(rationals::from_i64(7)));
    request.supply(key, value);
    let ctx = Ctx::new(&prepared, &request);
    assert!(intake(ctx, &heap));
    let memo = eval(ctx, &mut heap).unwrap();
    assert!(is_number(&heap, &memo.entries[0].outcome, 7));
}

#[test]
fn given_with_a_fallback() {
    let prepared = given_program(Some(9));
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let (heap, memo) = run(ctx);
    assert!(is_number(
        &heap,
        &memo.entries[memo.entries.len() - 1].outcome,
        9
    ));
}

#[test]
fn given_present() {
    let prepared = given_program(None);
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let (heap, memo) = run(ctx);
    let o = &memo.entries[0].outcome;
    assert!(matches!(requirement_of(&heap, o), Requirement::Present));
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
            row_arguments: Vec::new(),
            label: 0,
            ty: Ty::List(Elem::Number),
            about: 0,
            expr: items,
        },
        Member {
            row_arguments: Vec::new(),
            label: 1,
            ty: Ty::List(Elem::Number),
            about: 1,
            expr: filtered,
        },
        Member {
            row_arguments: Vec::new(),
            label: 2,
            ty: list_ty,
            about: 2,
            expr: mapped,
        },
        number_member(3, total),
    ];
    let prepared = prepare(program(b, vec![definition(members)]), empty_annotations());
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let (mut heap, memo) = run(ctx);
    let o = outcome_of(ctx, &mut heap, &memo, 3);
    assert!(is_number(&heap, o, 70));
}

/// A list of five numbers and, over it, `find`, `any` and two `all`, each with a condition that is
/// evaluated in the frame of every element it reads: the rule needs the condition of each element
/// in turn and resumes at it.
#[test]
fn find_any_and_all_resume_at_the_element_they_need() {
    let mut b = Builder::new();
    let items = b.list(&[1, 2, 3, 4, 5]);
    let all = b.name(0);
    let element = b.binder(0);
    let zero = b.num(0);
    let two = b.num(2);
    let four = b.num(4);
    let over_two = b.prim(Op::Gt, element, two);
    let over_four = b.prim(Op::Gt, element, four);
    let over_zero = b.prim(Op::Gt, element, zero);
    let found = b.exprs.intern(Node::Find(all, over_two));
    let any = b.exprs.intern(Node::Any(all, over_four));
    let all_positive = b.exprs.intern(Node::All(all, over_zero));
    let all_over_two = b.exprs.intern(Node::All(all, over_two));
    let boolean = |label, expr| Member {
        row_arguments: Vec::new(),
        label,
        ty: Ty::Elem(Elem::Boolean),
        about: label,
        expr,
    };
    let members = vec![
        Member {
            row_arguments: Vec::new(),
            label: 0,
            ty: Ty::List(Elem::Number),
            about: 0,
            expr: items,
        },
        number_member(1, found),
        boolean(2, any),
        boolean(3, all_positive),
        boolean(4, all_over_two),
    ];
    let prepared = prepare(program(b, vec![definition(members)]), empty_annotations());
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let (mut heap, memo) = run(ctx);
    let yes = value_bool(&mut heap, true);
    let no = value_bool(&mut heap, false);
    let o = outcome_of(ctx, &mut heap, &memo, 1);
    assert!(is_number(&heap, o, 3));
    let expected = [(2, yes), (3, yes), (4, no)];
    let mut i = 0;
    while i < expected.len() {
        match outcome_of(ctx, &mut heap, &memo, expected[i].0) {
            Outcome::Val(v) => assert_eq!(*v, expected[i].1),
            Outcome::Violation(_) => panic!("a boolean"),
        }
        i += 1;
    }
}

#[test]
fn projection_checks_the_frame_before_suspending_and_records_both_reads_in_order() {
    use crate::eval::cells::{make_frame, make_instance, value_inst};
    use crate::eval::outcome::{Entry, Stepped};
    use crate::eval::steps::try_step_project;
    use crate::eval::storage::Reservations;

    let mut b = Builder::new();
    let expr = b.num(29);
    let members = vec![number_member(1, expr)];
    let prepared = prepare(program(b, vec![definition(members)]), empty_annotations());
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let mut heap = Heap::new();
    let instance = make_instance(&mut heap, 0, 0, Vec::new());
    let frame = make_frame(&mut heap, instance, None);
    let operand = Place { frame, expr };
    let value = value_inst(&mut heap, instance);
    heap.cells.shrink_to_fit();
    let cells = heap.cells.len();
    let mut memo = Memo::new();
    let mut host = Reservations {
        sizes: Vec::new(),
        grants: 0,
    };
    assert!(matches!(
        try_step_project(ctx, &mut heap, &memo, operand, 1, &mut host),
        Ok(Stepped::Need(p, 0)) if same_place(p, operand)
    ));
    assert!(host.sizes.is_empty());
    memo.push(Entry {
        place: operand,
        outcome: Outcome::Val(value),
    });
    assert!(matches!(
        try_step_project(ctx, &mut heap, &memo, operand, 1, &mut host),
        Err(Stop::Refused)
    ));
    assert_eq!(host.sizes, [cells + 1]);
    assert_eq!(heap.cells.len(), cells);
    host.sizes.clear();
    host.grants = 1;
    let Ok(Stepped::Need(member, 0)) =
        try_step_project(ctx, &mut heap, &memo, operand, 1, &mut host)
    else {
        panic!("BUG: a fresh frame has no memo entry");
    };
    assert_eq!(member.expr, expr);
    assert_eq!(member.frame, cells);
    assert_eq!(host.sizes, [cells + 1]);
    let amount = crate::eval::cells::value_num(&mut heap, rationals::from_i64(29));
    memo.push(Entry {
        place: member,
        outcome: Outcome::Val(amount),
    });
    let count = heap.cells.len();
    for grants in 0..=2 {
        host.grants = grants;
        host.sizes.clear();
        let result = try_step_project(ctx, &mut heap, &memo, operand, 1, &mut host);
        assert_eq!(host.sizes, [1, 2][..(grants + 1).min(2)]);
        assert_eq!(heap.cells.len(), count);
        if grants < 2 {
            assert!(matches!(result, Err(Stop::Refused)));
        } else {
            assert!(matches!(result, Ok(Stepped::Done(reads, Outcome::Val(id)))
                if id == amount && reads.len() == 2 && same_place(reads[0],operand)
                    && same_place(reads[1],member)));
        }
    }
}

#[test]
fn lazy_list_checks_every_growth_and_retry_keeps_prior_thunk_ids() {
    use crate::eval::cells::{make_frame, make_instance, thunk_pending};
    use crate::eval::outcome::Stepped;
    use crate::eval::steps::try_step_list;
    use crate::eval::storage::Reservations;

    let items = [1, 2, 1, 3, 4, 5, 6, 7, 8, 9];
    let create = || {
        let mut heap = Heap::new();
        let instance = make_instance(&mut heap, 0, 0, Vec::new());
        let frame = make_frame(&mut heap, instance, Some(0));
        heap.cells.shrink_to_fit();
        (heap, Place { frame, expr: 10 })
    };
    let (mut original, place) = create();
    let mut host = Reservations {
        sizes: Vec::new(),
        grants: usize::MAX,
    };
    let Ok(Stepped::Done(reads, Outcome::Val(value))) =
        try_step_list(&mut original, place, &items, &mut host)
    else {
        panic!("BUG: a list needs no element evaluation");
    };
    assert!(reads.is_empty());
    let Cell::List(span) = original.cells[value] else {
        panic!("BUG: expected a list");
    };
    let expected = original.ids_of(span);
    assert_eq!(expected[0], expected[2]);
    assert_eq!(expected.len(), items.len());
    assert_eq!(host.sizes[0], items.len());
    let requests = host.sizes;
    for denied in 0..requests.len() {
        let (mut heap, root) = create();
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: denied,
        };
        assert!(matches!(
            try_step_list(&mut heap, root, &items, &mut host),
            Err(Stop::Refused)
        ));
        assert_eq!(host.sizes, requests[..=denied]);
        assert!(heap.ids.is_empty());
        let prefix = heap.cells.len();
        for (&expr, &id) in items.iter().zip(expected) {
            if id < prefix {
                assert_eq!(thunk_pending(&mut heap, expr, root.frame), id);
                assert_eq!(heap.cells.len(), prefix);
            }
        }
        host.grants = usize::MAX;
        assert!(matches!(
            try_step_list(&mut heap, root, &items, &mut host),
            Ok(Stepped::Done(r,Outcome::Val(v))) if r.is_empty() && v == value
        ));
        assert_eq!(heap.ids_of(span), expected);
        host.grants = 1;
        host.sizes.clear();
        assert!(matches!(
            try_step_list(&mut heap, root, &items, &mut host),
            Ok(Stepped::Done(r,Outcome::Val(v))) if v == value && r.is_empty()
        ));
        assert_eq!(host.sizes, [items.len()]);
    }
}

fn replay_step(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    grants: usize,
) -> (Result<crate::eval::outcome::Stepped, Stop>, Vec<usize>) {
    replay_at(ctx, heap, memo, place, 0, grants)
}

fn replay_at(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    cursor: usize,
    grants: usize,
) -> (Result<crate::eval::outcome::Stepped, Stop>, Vec<usize>) {
    use crate::eval::paths::NamedPaths;
    use crate::eval::stacks::{CheckedStack, Pending, PlaceStack, WorkStack};
    use crate::eval::storage::Reservations;

    let mut stack = CheckedStack {
        stack: PlaceStack::new(),
        host: Reservations {
            grants,
            sizes: Vec::new(),
        },
    };
    let result = stack.step(
        ctx,
        heap,
        memo,
        &mut NamedPaths::new(0),
        Pending { place, cursor },
        true,
    );
    (result, stack.host.sizes)
}

#[test]
fn the_supplied_tree_reuses_popped_slots_and_checks_each_growth_before_reporting_shape() {
    use crate::eval::outcome::Stepped;
    use crate::eval::storage::Reservations;

    let prepared = given_program(None);
    let mut request = Request::new();
    let mut heap = Heap::new();
    let key = path_push(&mut heap, 0, Seg::Label(0));
    let low = request.add(ReqVal::Num(rationals::from_i64(3)));
    let high = request.add(ReqVal::Num(rationals::from_i64(7)));
    let band = request.add(ReqVal::Range(low, high));
    let bands = request.add(ReqVal::List(vec![band; 12]));
    request.supply(key, bands);
    let ctx = Ctx::new(&prepared, &request);
    assert!(intake(ctx, &heap));
    let place = ctx.root_places(&mut heap)[0];
    let memo = Memo::new();
    let mut host = Reservations {
        sizes: Vec::new(),
        grants: usize::MAX,
    };
    assert!(request.try_tree_room(low, &mut host).is_ok());
    assert!(host.sizes.is_empty());
    assert!(request.try_tree_room(bands, &mut host).is_ok());
    assert_eq!(host.sizes, (1..=13).collect::<Vec<_>>());

    let mark = heap.cells.len();
    for grants in 0..host.sizes.len() {
        let (decision, calls) = replay_step(ctx, &mut heap, &memo, place, grants);
        assert!(matches!(decision, Err(Stop::Refused)));
        assert_eq!(calls, host.sizes[..=grants]);
        assert_eq!(heap.cells.len(), mark);
    }
    let (result, calls) = replay_step(ctx, &mut heap, &memo, place, usize::MAX);
    assert_eq!(&calls[..host.sizes.len()], host.sizes);
    let Ok(Stepped::Done(reads, Outcome::Violation(id))) = result else {
        panic!("a list of ranges cannot supply a number")
    };
    assert!(reads.is_empty());
    assert_shape_source(&heap, id);
}

#[test]
fn supplied_amount_ids_are_collected_once_in_item_and_endpoint_order() {
    use crate::eval::outcome::Stepped;
    use crate::eval::storage::Reservations;

    let prepared = given_program(None);
    let mut request = Request::new();
    let mut heap = Heap::new();
    let key = path_push(&mut heap, 0, Seg::Label(0));
    let low = request.add(ReqVal::Amount(rationals::from_i64(3), Vec::new()));
    let high = request.add(ReqVal::Amount(rationals::from_i64(7), Vec::new()));
    let count = request.add(ReqVal::Num(rationals::from_i64(9)));
    let band = request.add(ReqVal::Range(low, high));
    let partial = request.add(ReqVal::Range(count, high));
    let supplied = request.add(ReqVal::List(vec![band, count, partial, low, band]));
    request.supply(key, supplied);
    let ctx = Ctx::new(&prepared, &request);
    assert!(intake(ctx, &heap));
    let place = ctx.root_places(&mut heap)[0];
    let memo = Memo::new();
    let mut host = Reservations {
        sizes: Vec::new(),
        grants: usize::MAX,
    };
    assert!(request.try_tree_room(supplied, &mut host).is_ok());
    let prefix = host.sizes.len();
    let Ok(ids) = request.try_amounts(supplied, &mut host) else {
        panic!("the supplied ranges fit")
    };
    assert_eq!(ids, [low, high, high, low, low, high]);
    assert_eq!(ids, request.amounts(supplied));
    assert_eq!(&host.sizes[prefix..], &[1, 2, 3, 4, 5, 6]);
    let mark = heap.cells.len();
    for grants in prefix..host.sizes.len() {
        let (decision, calls) = replay_step(ctx, &mut heap, &memo, place, grants);
        assert!(matches!(decision, Err(Stop::Refused)));
        assert_eq!(calls, host.sizes[..=grants]);
        assert_eq!(heap.cells.len(), mark);
    }
    let (result, calls) = replay_step(ctx, &mut heap, &memo, place, usize::MAX);
    host.sizes
        .extend([1, mark + 1, 1, mark + 2, 1, 1, mark + 3]);
    assert_eq!(calls, host.sizes);
    let Ok(Stepped::Done(reads, Outcome::Violation(id))) = result else {
        panic!("a list cannot be supplied to a number")
    };
    assert!(reads.is_empty());
    assert_shape_source(&heap, id);
}

#[test]
fn supplied_unit_paths_share_ancestors_and_stop_before_each_denied_write() {
    use crate::eval::outcome::Stepped;
    use crate::eval::request::ReqFactor;

    let prepared = given_program(None);
    let mut request = Request::new();
    let mut heap = Heap::new();
    let key = path_push(&mut heap, 0, Seg::Label(0));
    let mut factors = Vec::new();
    for position in 1..=9 {
        let path = path_push(&mut heap, key, Seg::Position(position));
        for unit in 0..2 {
            factors.push(ReqFactor {
                path,
                measure: 0,
                unit,
                exponent: 1,
            });
        }
    }
    let supplied = request.add(ReqVal::Amount(rationals::from_i64(3), factors));
    request.supply(key, supplied);
    let ctx = Ctx::new(&prepared, &request);
    assert!(intake(ctx, &heap));
    let place = ctx.root_places(&mut heap)[0];
    let memo = Memo::new();
    let mark = heap.cells.len();
    let mut expected = vec![1, 16, 1, 1, 16, 1, 1, 2, 2, 2, 3, 3, 1];
    for position in 2..=9 {
        expected.push(position);
        if position == 9 {
            expected.push(32);
        }
        expected.extend([1, position + 2, position + 2]);
        if position == 7 {
            expected.push(32);
        }
        expected.push(position);
    }
    for grants in 0..expected.len() {
        let (decision, calls) = replay_step(ctx, &mut heap, &memo, place, grants);
        assert!(matches!(decision, Err(Stop::Refused)));
        assert_eq!(calls, expected[..=grants]);
        assert_eq!(heap.cells.len(), mark);
    }
    let (result, calls) = replay_step(ctx, &mut heap, &memo, place, usize::MAX);
    assert_eq!(&calls[..expected.len()], expected);
    let Ok(Stepped::Done(reads, Outcome::Violation(id))) = result else {
        panic!("a price with units cannot supply a unitless number")
    };
    assert!(reads.is_empty());
    assert_shape_source(&heap, id);
}

#[test]
fn missing_input_retries_preserve_the_key_and_the_single_presence_cause() {
    use crate::eval::outcome::Stepped;

    let prepared = given_program(None);
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let create = || {
        let mut heap = Heap::new();
        let p = ctx.root_places(&mut heap)[0];
        heap.cells.shrink_to_fit();
        (heap, p)
    };
    let memo = Memo::new();
    let (mut original, p) = create();
    let (result, sizes) = replay_step(ctx, &mut original, &memo, p, usize::MAX);
    let Ok(Stepped::Done(reads, Outcome::Violation(id))) = result else {
        panic!("missing input must require presence")
    };
    assert!(reads.is_empty());
    assert!(matches!(
        requirement_of(&original, &Outcome::Violation(id)),
        Requirement::Present
    ));
    assert!(sizes.len() >= 4);
    for grants in 0..sizes.len() {
        let (mut heap, root) = create();
        let mark = heap.cells.len();
        let (denied, calls) = replay_step(ctx, &mut heap, &memo, root, grants);
        assert!(matches!(denied, Err(Stop::Refused)));
        assert_eq!(calls, sizes[..=grants]);
        if grants == 0 {
            assert_eq!(heap.cells.len(), mark);
        }
        let (resumed, _) = replay_step(ctx, &mut heap, &memo, root, usize::MAX);
        let Ok(Stepped::Done(reads, Outcome::Violation(actual))) = resumed else {
            panic!("resuming must finish the same presence requirement")
        };
        assert_eq!(actual, id);
        assert!(reads.is_empty());
        assert_eq!(heap.cells.len(), original.cells.len());
        assert!(matches!(
            requirement_of(&heap, &Outcome::Violation(actual)),
            Requirement::Present
        ));
        let (cached, calls) = replay_step(ctx, &mut heap, &memo, root, 0);
        assert!(calls.is_empty());
        assert!(
            matches!(cached, Ok(Stepped::Done(r, Outcome::Violation(v))) if r.is_empty() && v == id)
        );
    }
}

#[test]
fn given_fallback_and_bound_argument_reserve_only_the_read_they_forward() {
    use crate::eval::cells::{make_frame, make_instance, thunk_pending, thunk_ready, value_num};
    use crate::eval::heap::Arg;
    use crate::eval::outcome::{Entry, Stepped};

    let prepared = given_program(Some(9));
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let mut heap = Heap::new();
    let root = ctx.root_places(&mut heap)[0];
    let mut memo = Memo::new();
    let (first, _) = replay_step(ctx, &mut heap, &memo, root, usize::MAX);
    let Ok(Stepped::Need(fallback, 0)) = first else {
        panic!("the fallback needs its declared expression")
    };
    let nine = value_num(&mut heap, rationals::from_i64(9));
    memo.push(Entry {
        place: fallback,
        outcome: Outcome::Val(nine),
    });
    let parent = path_push(&mut heap, 0, Seg::Application(1));
    let bound = thunk_pending(&mut heap, fallback.expr, fallback.frame);
    let instance = make_instance(
        &mut heap,
        0,
        parent,
        vec![Arg {
            label: 0,
            thunk: bound,
        }],
    );
    let deferred = Place {
        frame: make_frame(&mut heap, instance, Some(0)),
        ..root
    };
    let mark = heap.cells.len();
    let (needed, calls) = replay_step(ctx, &mut heap, &Memo::new(), deferred, 0);
    assert!(matches!(needed, Ok(Stepped::Need(p, 0)) if same_place(p, fallback)));
    assert!(calls.is_empty());
    for place in [root, deferred] {
        let (denied, calls) = replay_step(ctx, &mut heap, &memo, place, 0);
        assert!(matches!(denied, Err(Stop::Refused)));
        assert_eq!(calls, [1]);
        let (resumed, calls) = replay_step(ctx, &mut heap, &memo, place, 1);
        assert_eq!(calls, [1]);
        assert!(matches!(resumed, Ok(Stepped::Done(r, Outcome::Val(v)))
            if v == nine && r.len() == 1 && same_place(r[0], fallback)));
    }
    assert_eq!(heap.cells.len(), mark);
    let seven = value_num(&mut heap, rationals::from_i64(7));
    let ready = thunk_ready(&mut heap, seven);
    let instance = make_instance(
        &mut heap,
        0,
        parent,
        vec![Arg {
            label: 0,
            thunk: ready,
        }],
    );
    let place = Place {
        frame: make_frame(&mut heap, instance, Some(0)),
        ..root
    };
    let (result, calls) = replay_step(ctx, &mut heap, &memo, place, 0);
    assert!(calls.is_empty());
    assert!(matches!(result, Ok(Stepped::Done(r, Outcome::Val(v))) if r.is_empty() && v == seven));
}

#[test]
fn find_retries_the_visited_prefix_and_only_forces_a_match() {
    use crate::eval::outcome::{Entry, Stepped};
    use crate::eval::outcomes::raise;
    use crate::eval::steps::step;

    for (items, hit, failed) in [
        (&[][..], false, false),
        (&[-7, -3, -1], false, false),
        (&[-7, 3, 5], true, false),
        (&[-7, 3, 5], false, true),
    ] {
        let mut b = Builder::new();
        let list = b.list(items);
        let row = b.binder(0);
        let zero = b.num(0);
        let condition = b.prim(Op::Gt, row, zero);
        let find = b.exprs.intern(Node::Find(list, condition));
        let prepared = prepare(
            program(b, vec![definition(vec![number_member(0, find)])]),
            empty_annotations(),
        );
        let data = Request::new();
        let ctx = Ctx::new(&prepared, &data);
        let setup = || {
            let mut heap = Heap::new();
            let root = ctx.root_places(&mut heap)[0];
            let input = Place { expr: list, ..root };
            let mut memo = Memo::new();
            let Stepped::Done(_, outcome) = step(ctx, &mut heap, &memo, input, 0) else {
                panic!("a list literal returns its pending elements")
            };
            memo.push(Entry {
                place: input,
                outcome,
            });
            let mut expected = vec![input];
            let mut cursor = 0;
            let mut cause = None;
            let count = if hit || failed { 2 } else { items.len() };
            for i in 0..count {
                heap.cells.shrink_to_fit();
                let (denied, _) = replay_at(ctx, &mut heap, &memo, root, cursor, 0);
                assert!(matches!(denied, Err(Stop::Refused)));
                let (resumed, _) = replay_at(ctx, &mut heap, &memo, root, cursor, usize::MAX);
                let Ok(Stepped::Need(p, k)) = resumed else {
                    panic!("expected the next predicate")
                };
                assert_eq!((p.expr, k), (condition, i));
                cursor = k;
                expected.push(p);
                let answer = if failed && i == 1 {
                    let o = raise(ctx, &mut heap, p.frame, Requirement::DivisorNotZero);
                    cause = Some(o);
                    o
                } else {
                    Outcome::Val(value_bool(&mut heap, hit && i == 1))
                };
                memo.push(Entry {
                    place: p,
                    outcome: answer,
                });
            }
            if hit {
                let (waiting, requests) = replay_at(ctx, &mut heap, &memo, root, cursor, 0);
                let Ok(Stepped::Need(p, 1)) = waiting else {
                    panic!("only the first match is forced")
                };
                assert!(requests.is_empty());
                let Stepped::Done(_, outcome) = step(ctx, &mut heap, &memo, p, 0) else {
                    panic!("the selected number must be ready")
                };
                expected.push(p);
                memo.push(Entry { place: p, outcome });
            }
            heap.cells.shrink_to_fit();
            (heap, memo, root, cursor, expected, cause)
        };
        let (mut reference, memo, root, _, _, cause) = setup();
        let Stepped::Done(_, answer) = step(ctx, &mut reference, &memo, root, 0) else {
            panic!("the consulted prefix is complete")
        };
        let (mut heap, memo, root, cursor, expected, _) = setup();
        let (done, requests) = replay_at(ctx, &mut heap, &memo, root, cursor, usize::MAX);
        assert_eq!(requests[0], expected.len());
        let check = |h: &Heap, outcome| {
            let Ok(Stepped::Done(reads, out)) = outcome else {
                panic!("expected a completed find")
            };
            assert_eq!(reads.len(), expected.len());
            assert!(reads.iter().zip(&expected).all(|(a, b)| same_place(*a, *b)));
            match (answer, out, cause) {
                (Outcome::Val(id), Outcome::Val(found), None) if hit => {
                    assert_eq!(id, found);
                    let Cell::Num(number) = h.cells[found] else { panic!("expected a number") };
                    assert!(matches!(rationals::compare(&h.rational(number), &rationals::from_i64(3)), Order::Equal));
                }
                (Outcome::Violation(id), Outcome::Violation(actual), Some(Outcome::Violation(v))) if failed => {
                    assert_eq!((id,actual), (v,v));
                }
                (Outcome::Violation(id), Outcome::Violation(actual), None) if !hit && !failed => {
                    assert_eq!(id,actual);
                    let causes = h.sources_of(id);
                    assert_eq!(causes.len(),1);
                    let Cell::Source(_,Req::Match(keys)) = h.cells[causes[0]] else { panic!("expected a match requirement") };
                    assert!(h.ids_of(keys).is_empty());
                }
                _ => panic!("a find returns the selected element, the predicate failure or a match requirement"),
            }
        };
        check(&heap, done);
        for grants in 0..requests.len() {
            let (mut h, memo, root, cursor, _, _) = setup();
            let (stop, asks) = replay_at(ctx, &mut h, &memo, root, cursor, grants);
            assert!(matches!(stop, Err(Stop::Refused)));
            assert_eq!(asks, requests[..=grants]);
            let (retry, _) = replay_at(ctx, &mut h, &memo, root, cursor, usize::MAX);
            check(&h, retry);
        }
    }
}

#[test]
fn folds_retry_every_request_through_the_first_failed_product() {
    use crate::eval::cells::value_num;
    use crate::eval::outcome::{Entry, Stepped};
    use crate::eval::steps::step;
    use crate::math::naturals;

    for (product, rows, limbs) in [
        (false, 0, 0),
        (true, 0, 0),
        (false, 3, 4),
        (true, 3, 4),
        (true, 4, 375),
    ] {
        let mut b = Builder::new();
        let term = b
            .exprs
            .intern(Node::Number(rationals::whole(false, naturals::unit(limbs))));
        let source = b.exprs.intern(Node::List(vec![term; rows], Elem::Number));
        let body = b.binder(0);
        let expr = b.exprs.intern(if product {
            Node::Product(source, body)
        } else {
            Node::Sum(source, body, Elem::Number)
        });
        let prepared = prepare(
            program(b, vec![definition(vec![number_member(0, expr)])]),
            empty_annotations(),
        );
        let data = Request::new();
        let ctx = Ctx::new(&prepared, &data);
        let setup = || {
            let mut heap = Heap::new();
            let root = ctx.root_places(&mut heap)[0];
            let input = Place {
                expr: source,
                ..root
            };
            let mut memo = Memo::new();
            let Stepped::Done(_, outcome) = step(ctx, &mut heap, &memo, input, 0) else {
                panic!("expected numeric rows")
            };
            memo.push(Entry {
                place: input,
                outcome,
            });
            let mut places = vec![input];
            for index in 0..rows {
                let (found, _) = replay_at(ctx, &mut heap, &memo, root, index, usize::MAX);
                let Ok(Stepped::Need(place, at)) = found else {
                    panic!("expected an unresolved row")
                };
                assert_eq!((place.expr, at), (body, index));
                places.push(place);
                let id = value_num(&mut heap, rationals::whole(false, naturals::unit(limbs)));
                memo.push(Entry {
                    place,
                    outcome: Outcome::Val(id),
                });
            }
            (heap, memo, root, places)
        };
        let (mut heap, memo, root, expected) = setup();
        let (done, sizes) = replay_step(ctx, &mut heap, &memo, root, usize::MAX);
        let Ok(Stepped::Done(reads, out)) = done else {
            panic!("expected a completed fold")
        };
        assert_eq!(reads.len(), expected.len());
        assert!(reads.iter().zip(&expected).all(|(a, b)| same_place(*a, *b)));
        match (product, rows, out) {
            (false, 0, _) => assert!(is_number(&heap, &out, 0)),
            (true, 0, Outcome::Violation(id)) => {
                let [source] = heap.sources_of(id) else {
                    panic!("expected one empty product cause")
                };
                assert!(matches!(
                    heap.cells[*source],
                    Cell::Source(_, Req::ListNotEmpty)
                ));
            }
            (true, 4, _) => assert!(matches!(
                requirement_of(&heap, &out),
                Requirement::WithinExactLimit(Op::Mul)
            )),
            (_, 3, Outcome::Val(id)) => {
                let Cell::Num(n) = heap.cells[id] else {
                    panic!("expected a number")
                };
                let expected = if product {
                    naturals::unit(12)
                } else {
                    naturals::Natural {
                        limbs: vec![0, 0, 0, 0, 3],
                    }
                };
                assert!(rationals::same(
                    &heap.rational(n),
                    &rationals::whole(false, expected)
                ));
            }
            _ => panic!("unexpected fold result"),
        }
        assert!(!sizes.is_empty());
        for grants in 0..sizes.len() {
            let (mut partial, memo, root, _) = setup();
            let (denied, calls) = replay_step(ctx, &mut partial, &memo, root, grants);
            assert!(matches!(denied, Err(Stop::Refused)));
            assert_eq!(calls, sizes[..=grants]);
            let (retry, _) = replay_step(ctx, &mut partial, &memo, root, usize::MAX);
            let Ok(Stepped::Done(reads, value)) = retry else {
                panic!("expected a completed retry")
            };
            assert_eq!(reads.len(), expected.len());
            assert!(reads.iter().zip(&expected).all(|(a, b)| same_place(*a, *b)));
            match (value, out) {
                (Outcome::Val(a), Outcome::Val(b))
                | (Outcome::Violation(a), Outcome::Violation(b)) => assert_eq!(a, b),
                _ => panic!("retry changed the fold outcome"),
            }
        }
    }
}

#[test]
fn sort_retries_each_position_and_comparison_allocation_and_preserves_ties() {
    use crate::eval::cells::value_num;
    use crate::eval::outcome::{Entry, Stepped};
    use crate::eval::steps::step;
    use crate::ir::syntax::Direction;
    use crate::math::naturals::Natural;

    for (direction, positions) in [
        (Direction::Asc, [1, 3, 0, 2]),
        (Direction::Desc, [0, 2, 1, 3]),
    ] {
        let mut b = Builder::new();
        let terms = [false, true].map(|sign| {
            b.exprs.intern(Node::Number(rationals::whole(
                sign,
                Natural {
                    limbs: vec![0, 0, 1],
                },
            )))
        });
        let two = b.num(2);
        let neg = b.num(-2);
        let source = b
            .exprs
            .intern(Node::List(vec![terms[0], two, terms[1], neg], Elem::Number));
        let row = b.binder(0);
        let body = b.prim(Op::Mul, row, row);
        let expr = b.exprs.intern(Node::Sort(source, body, direction));
        let member = Member {
            row_arguments: Vec::new(),
            label: 0,
            ty: Ty::List(Elem::Number),
            about: 0,
            expr,
        };
        let prepared = prepare(
            program(b, vec![definition(vec![member])]),
            empty_annotations(),
        );
        let data = Request::new();
        let ctx = Ctx::new(&prepared, &data);
        let setup = || {
            let mut heap = Heap::new();
            let place = ctx.root_places(&mut heap)[0];
            let input = Place {
                expr: source,
                ..place
            };
            let mut memo = Memo::new();
            let Stepped::Done(_, Outcome::Val(id)) = step(ctx, &mut heap, &memo, input, 0) else {
                panic!("expected numeric rows")
            };
            let Cell::List(range) = heap.cells[id] else {
                panic!("expected a list")
            };
            let ordered = positions.map(|i| heap.ids_of(range)[i]);
            memo.push(Entry {
                place: input,
                outcome: Outcome::Val(id),
            });
            let large = value_num(
                &mut heap,
                rationals::whole(
                    false,
                    Natural {
                        limbs: vec![0, 0, 0, 0, 1],
                    },
                ),
            );
            let small = value_num(&mut heap, rationals::from_i64(4));
            let mut expected = vec![input];
            for (i, key) in [large, small, large, small].into_iter().enumerate() {
                let (resumed, _) = replay_at(
                    ctx,
                    &mut heap,
                    &memo,
                    place,
                    i.saturating_sub(1),
                    usize::MAX,
                );
                let Ok(Stepped::Need(p, k)) = resumed else {
                    panic!("expected the next sort key")
                };
                assert_eq!((p.expr, k), (body, i));
                expected.push(p);
                memo.push(Entry {
                    place: p,
                    outcome: Outcome::Val(key),
                });
            }
            heap.cells.shrink_to_fit();
            (heap, memo, place, expected, ordered)
        };
        let (mut reference, memo, place, _, _) = setup();
        let Stepped::Done(_, Outcome::Val(id)) = step(ctx, &mut reference, &memo, place, 0) else {
            panic!("all keys are available")
        };
        let (mut heap, memo, place, _, _) = setup();
        let (done, requests) = replay_at(ctx, &mut heap, &memo, place, 3, usize::MAX);
        assert!(matches!(done,Ok(Stepped::Done(_,Outcome::Val(result))) if result == id));
        assert!(requests.len() > 8);
        for grants in 0..requests.len() {
            let (mut heap, memo, place, expected, ordered) = setup();
            let (stopped, asks) = replay_at(ctx, &mut heap, &memo, place, 3, grants);
            assert!(matches!(stopped, Err(Stop::Refused)));
            assert_eq!(asks, requests[..=grants]);
            let (retry, _) = replay_at(ctx, &mut heap, &memo, place, 3, usize::MAX);
            let Ok(Stepped::Done(reads, Outcome::Val(result))) = retry else {
                panic!("retry must preserve the stable order")
            };
            assert_eq!(result, id);
            assert_eq!(reads.len(), expected.len());
            assert!(reads.iter().zip(&expected).all(|(a, b)| same_place(*a, *b)));
            let Cell::List(range) = heap.cells[id] else {
                panic!("expected a sorted list")
            };
            assert_eq!(heap.ids_of(range), ordered);
        }
    }
}

#[test]
fn filter_resumes_at_the_missing_condition_and_keeps_each_selected_thunk() {
    use crate::eval::outcome::{Entry, Stepped};
    use crate::eval::steps::step;

    let mut b = Builder::new();
    let source = b.list(&[11, -3, 11, 5]);
    let row = b.binder(0);
    let zero = b.num(0);
    let body = b.prim(Op::Gt, row, zero);
    let expr = b.exprs.intern(Node::Filter(source, body));
    let member = Member {
        row_arguments: Vec::new(),
        label: 0,
        ty: Ty::List(Elem::Number),
        about: 0,
        expr,
    };
    let prepared = prepare(
        program(b, vec![definition(vec![member])]),
        empty_annotations(),
    );
    let data = Request::new();
    let ctx = Ctx::new(&prepared, &data);
    let setup = || {
        let mut heap = Heap::new();
        let place = ctx.root_places(&mut heap)[0];
        let input = Place {
            expr: source,
            ..place
        };
        let mut memo = Memo::new();
        let (miss, requests) = replay_step(ctx, &mut heap, &memo, place, 0);
        assert!(matches!(miss, Ok(Stepped::Need(p, 0)) if same_place(p,input)));
        assert!(requests.is_empty());
        let Stepped::Done(_, Outcome::Val(id)) = step(ctx, &mut heap, &memo, input, 0) else {
            panic!("a literal produces a list")
        };
        let Cell::List(range) = heap.cells[id] else {
            panic!("expected numeric rows")
        };
        let ids = heap.ids_of(range);
        let selected = [ids[0], ids[2], ids[3]];
        memo.push(Entry {
            place: input,
            outcome: Outcome::Val(id),
        });
        let mut expected = vec![input];
        for i in 0usize..4 {
            heap.cells.shrink_to_fit();
            let cursor = i.saturating_sub(1);
            let (denied, _) = replay_at(ctx, &mut heap, &memo, place, cursor, 0);
            assert!(matches!(denied, Err(Stop::Refused)));
            let (resumed, _) = replay_at(ctx, &mut heap, &memo, place, cursor, usize::MAX);
            let Ok(Stepped::Need(p, k)) = resumed else {
                panic!("each row needs its own predicate")
            };
            assert_eq!((p.expr, k), (body, i));
            expected.push(p);
            memo.push(Entry {
                place: p,
                outcome: Outcome::Val(value_bool(&mut heap, i != 1)),
            });
        }
        heap.cells.shrink_to_fit();
        (heap, memo, place, expected, selected)
    };
    let (mut reference, memo, place, _, _) = setup();
    let Stepped::Done(_, Outcome::Val(id)) = step(ctx, &mut reference, &memo, place, 0) else {
        panic!("every predicate was answered")
    };
    let (mut heap, memo, place, _, _) = setup();
    let (done, requests) = replay_at(ctx, &mut heap, &memo, place, 3, usize::MAX);
    assert!(matches!(done,Ok(Stepped::Done(_,Outcome::Val(result))) if result == id));
    assert_eq!(requests[..5], [5, 4, 4, 4, 4]);
    for grants in 0..requests.len() {
        let (mut heap, memo, place, expected, selected) = setup();
        let (stopped, asks) = replay_at(ctx, &mut heap, &memo, place, 3, grants);
        assert!(matches!(stopped, Err(Stop::Refused)));
        assert_eq!(asks, requests[..=grants]);
        let (retry, _) = replay_at(ctx, &mut heap, &memo, place, 3, usize::MAX);
        let Ok(Stepped::Done(reads, Outcome::Val(result))) = retry else {
            panic!("retry must preserve the filter result")
        };
        assert_eq!(result, id);
        assert_eq!(reads.len(), expected.len());
        assert!(reads.iter().zip(&expected).all(|(a, b)| same_place(*a, *b)));
        let Cell::List(range) = heap.cells[id] else {
            panic!("expected a filtered list")
        };
        assert_eq!(heap.ids_of(range), selected);
    }
}

#[test]
fn quantifiers_resume_at_the_miss_and_reserve_only_the_deciding_prefix() {
    use crate::eval::outcome::{Entry, Stepped};
    use crate::eval::steps::step;

    for absorbing in [true, false] {
        let mut b = Builder::new();
        let source = b.list(if absorbing {
            &[-1, -1, 1, 1]
        } else {
            &[1, 1, -1, -1]
        });
        let element = b.binder(0);
        let zero = b.num(0);
        let body = b.prim(Op::Gt, element, zero);
        let expr = b.exprs.intern(if absorbing {
            Node::Any(source, body)
        } else {
            Node::All(source, body)
        });
        let member = Member {
            row_arguments: Vec::new(),
            label: 0,
            ty: Ty::Elem(Elem::Boolean),
            about: 0,
            expr,
        };
        let prepared = prepare(
            program(b, vec![definition(vec![member])]),
            empty_annotations(),
        );
        let data = Request::new();
        let ctx = Ctx::new(&prepared, &data);
        let mut heap = Heap::new();
        let place = ctx.root_places(&mut heap)[0];
        let input = Place {
            expr: source,
            ..place
        };
        let mut memo = Memo::new();
        let Stepped::Done(_, outcome) = step(ctx, &mut heap, &memo, input, 0) else {
            panic!("list literals have no dependencies")
        };
        memo.push(Entry {
            place: input,
            outcome,
        });
        let mut expected = vec![input];
        for i in 0usize..3 {
            heap.cells.shrink_to_fit();
            let (denied, ask) = replay_at(ctx, &mut heap, &memo, place, i.saturating_sub(1), 0);
            assert!(matches!(denied, Err(Stop::Refused)));
            assert_eq!(ask.len(), 1);
            let (resume, _) = replay_at(
                ctx,
                &mut heap,
                &memo,
                place,
                i.saturating_sub(1),
                usize::MAX,
            );
            let Ok(Stepped::Need(q, k)) = resume else {
                panic!("each unvisited row has its own condition")
            };
            assert_eq!(k, i);
            assert_eq!(q.expr, body);
            expected.push(q);
            let answer = if k == 2 { absorbing } else { !absorbing };
            memo.push(Entry {
                place: q,
                outcome: Outcome::Val(value_bool(&mut heap, answer)),
            });
        }
        let count = heap.cells.len();
        for cursor in [0, 2] {
            for grants in 0..=2 {
                let (result, requests) = replay_at(ctx, &mut heap, &memo, place, cursor, grants);
                assert_eq!(requests, [4, 3][..(grants + 1).min(2)]);
                if grants < 2 {
                    assert!(matches!(result, Err(Stop::Refused)));
                } else {
                    let Ok(Stepped::Done(reads, Outcome::Val(id))) = result else {
                        panic!("the third row decides")
                    };
                    assert_eq!(reads.len(), expected.len());
                    assert!(reads.iter().zip(&expected).all(|(a, b)| same_place(*a, *b)));
                    assert_eq!(id, value_bool(&mut heap, absorbing));
                }
                assert_eq!(heap.cells.len(), count);
            }
        }
    }
}

#[test]
fn size_checks_keep_the_original_measure_and_exact_nonpositive_scale() {
    use crate::eval::cells::{frame_instance, make_frame};
    use crate::eval::outcome::{Entry, Stepped};
    use crate::eval::steps::step;
    use crate::ir::program::{MeasureDecl, Table, UnitRow};
    use crate::math::naturals::Natural;

    let wide = |negative| {
        rationals::whole(
            negative,
            Natural {
                limbs: vec![0, 0, 0, 0, 1],
            },
        )
    };
    for (q, positive) in [
        (rationals::from_i64(0), false),
        (rationals::from_i64(-1), false),
        (rationals::from_i64(1), true),
        (wide(false), true),
        (wide(true), false),
    ] {
        let mut b = Builder::new();
        let size = b.exprs.intern(Node::Number(q.clone()));
        let index = b.exprs.intern(Node::SizeOf(0, 3));
        let mut units = definition(vec![number_member(0, size)]);
        units.tables.push(Table {
            measure: 0,
            rows: vec![UnitRow { name: 3, size }],
        });
        let mut program = program(b, vec![units]);
        program.measures.push(MeasureDecl::Own);
        let prepared = prepare(program, empty_annotations());
        let data = Request::new();
        let ctx = Ctx::new(&prepared, &data);
        let setup = || {
            let mut heap = Heap::new();
            let root = ctx.root_places(&mut heap)[0];
            let instance = frame_instance(&heap, root.frame);
            let frame = make_frame(&mut heap, instance, None);
            let place = Place { frame, expr: index };
            let operand = Place { frame, expr: size };
            let mut memo = Memo::new();
            let (suspend, requests) = replay_step(ctx, &mut heap, &memo, place, 0);
            assert!(requests.is_empty());
            assert!(matches!(suspend, Ok(Stepped::Need(p, 0)) if same_place(p, operand)));
            let Stepped::Done(_, outcome) = step(ctx, &mut heap, &memo, operand, 0) else {
                panic!("a literal scale is immediately available")
            };
            memo.push(Entry {
                place: operand,
                outcome,
            });
            heap.cells.shrink_to_fit();
            for chunk in &mut heap.words {
                chunk.shrink_to_fit();
            }
            (heap, memo, place, operand)
        };
        let (mut reference, memo, place, operand) = setup();
        let Stepped::Done(_, expected) = step(ctx, &mut reference, &memo, place, 0) else {
            panic!("a scale with a finished row must finish")
        };
        let check = |h: &Heap, result| {
            let Ok(Stepped::Done(reads, got)) = result else {
                panic!("the scale must finish on a grant")
            };
            assert_eq!(reads.len(), 1);
            assert!(same_place(reads[0], operand));
            match (expected, got) {
                (Outcome::Val(id), Outcome::Val(actual)) if positive => {
                    assert_eq!(id, actual);
                    assert!(matches!(memo.entries[0].outcome, Outcome::Val(v) if v == actual));
                }
                (Outcome::Violation(id), Outcome::Violation(actual)) if !positive => {
                    assert_eq!(id, actual);
                    let [source] = h.sources_of(actual) else {
                        panic!("an invalid scale gives one cause")
                    };
                    let Cell::Source(_, Req::ScalePositive(0, 3, value)) = h.cells[*source] else {
                        panic!("the scale cause must retain its measure and unit")
                    };
                    assert!(matches!(
                        rationals::compare(&h.rational(value), &q),
                        Order::Equal
                    ));
                }
                _ => panic!("a size must agree with the direct result"),
            }
        };
        let (mut heap, memo, place, _) = setup();
        let (done, requests) = replay_step(ctx, &mut heap, &memo, place, usize::MAX);
        check(&heap, done);
        for grants in 0..requests.len() {
            let (mut heap, memo, place, _) = setup();
            let (stop, asked) = replay_step(ctx, &mut heap, &memo, place, grants);
            assert!(matches!(stop, Err(Stop::Refused)));
            assert_eq!(asked, requests[..=grants]);
            let (retry, _) = replay_step(ctx, &mut heap, &memo, place, usize::MAX);
            check(&heap, retry);
        }
    }
}

#[test]
fn top_reserves_only_the_requested_prefix_and_preserves_a_bad_count() {
    use crate::eval::outcome::{Entry, Stepped};
    use crate::eval::steps::step;
    use crate::math::naturals::Natural;

    let huge = rationals::whole(
        false,
        Natural {
            limbs: vec![0, 0, 0, 0, 1],
        },
    );
    for (count, length) in [
        (rationals::from_i64(-1), None),
        (rationals::from_i64(0), Some(0)),
        (rationals::from_i64(3), Some(3)),
        (rationals::from_i64(17), Some(17)),
        (rationals::from_i64(26), Some(17)),
        (huge, Some(17)),
    ] {
        let mut b = Builder::new();
        let list = b.list(&[11; 17]);
        let number = b.exprs.intern(Node::Number(count));
        let output = b.exprs.intern(Node::Top(list, number));
        let member = Member {
            row_arguments: Vec::new(),
            label: 0,
            ty: Ty::List(Elem::Number),
            about: 0,
            expr: output,
        };
        let prepared = prepare(
            program(b, vec![definition(vec![member])]),
            empty_annotations(),
        );
        let data = Request::new();
        let ctx = Ctx::new(&prepared, &data);
        let setup = || {
            let mut heap = Heap::new();
            let root = ctx.root_places(&mut heap)[0];
            let mut memo = Memo::new();
            for expr in [list, number] {
                let input = Place { expr, ..root };
                let Stepped::Done(_, outcome) = step(ctx, &mut heap, &memo, input, 0) else {
                    panic!("list and count literals are ready")
                };
                memo.push(Entry {
                    place: input,
                    outcome,
                });
            }
            heap.cells.shrink_to_fit();
            (heap, memo, root)
        };
        let (mut reference, memo, root) = setup();
        let Stepped::Done(_, expected) = step(ctx, &mut reference, &memo, root, 0) else {
            panic!("a ready list and count must finish")
        };
        let check = |h: &Heap, result| {
            let Ok(Stepped::Done(reads, got)) = result else {
                panic!("a prefix must finish on a grant")
            };
            assert_eq!(
                reads.iter().map(|p| p.expr).collect::<Vec<_>>(),
                [list, number]
            );
            match (expected, got) {
                (Outcome::Val(id), Outcome::Val(actual)) => {
                    assert_eq!(id, actual);
                    let Cell::List(range) = h.cells[id] else {
                        panic!("top must return a list")
                    };
                    assert_eq!(Some(range.len), length);
                }
                (Outcome::Violation(id), Outcome::Violation(actual)) => {
                    assert_eq!(length, None);
                    assert_eq!(id, actual);
                    let [source] = h.sources_of(actual) else {
                        panic!("a negative count gives exactly one cause")
                    };
                    let Cell::Source(_, Req::CountWhole(arg)) = h.cells[*source] else {
                        panic!("the count must be a whole number")
                    };
                    assert!(matches!(memo.entries[1].outcome,Outcome::Val(v) if v == arg));
                }
                _ => panic!("prefix and cause must agree with the direct result"),
            }
        };
        let (mut heap, memo, root) = setup();
        let (done, requests) = replay_step(ctx, &mut heap, &memo, root, usize::MAX);
        check(&heap, done);
        if length == Some(3) {
            assert_eq!(requests[..5], [2, 1, 2, 2, 3]);
        }
        for grants in 0..requests.len() {
            let (mut heap, memo, root) = setup();
            let (stop, asked) = replay_step(ctx, &mut heap, &memo, root, grants);
            assert!(matches!(stop, Err(Stop::Refused)));
            assert_eq!(asked, requests[..=grants]);
            let (retry, _) = replay_step(ctx, &mut heap, &memo, root, usize::MAX);
            check(&heap, retry);
        }
    }
}

#[test]
fn first_and_last_charge_only_the_selected_end_and_keep_the_empty_cause() {
    use crate::eval::outcome::{Entry, Stepped};
    use crate::eval::steps::step;

    for first in [true, false] {
        for empty in [true, false] {
            let mut b = Builder::new();
            let list = b.list(if empty { &[] } else { &[17, 29, 43] });
            let expected = b.num(if first { 17 } else { 43 });
            let end = b.exprs.intern(if first {
                Node::First(list)
            } else {
                Node::Last(list)
            });
            let prepared = prepare(
                program(b, vec![definition(vec![number_member(0, end)])]),
                empty_annotations(),
            );
            let data = Request::new();
            let ctx = Ctx::new(&prepared, &data);
            let setup = || {
                let mut heap = Heap::new();
                let root = ctx.root_places(&mut heap)[0];
                let input = Place { expr: list, ..root };
                let mut memo = Memo::new();
                let Stepped::Done(_, outcome) = step(ctx, &mut heap, &memo, input, 0) else {
                    panic!("a list literal returns its pending elements")
                };
                memo.push(Entry {
                    place: input,
                    outcome,
                });
                if !empty {
                    let (miss, requests) = replay_step(ctx, &mut heap, &memo, root, 0);
                    let Ok(Stepped::Need(chosen, 0)) = miss else {
                        panic!("only the selected element may be requested")
                    };
                    assert_eq!((chosen.frame, chosen.expr), (root.frame, expected));
                    assert!(requests.is_empty());
                    let Stepped::Done(_, outcome) = step(ctx, &mut heap, &memo, chosen, 0) else {
                        panic!("the selected number must be ready")
                    };
                    memo.push(Entry {
                        place: chosen,
                        outcome,
                    });
                }
                heap.cells.shrink_to_fit();
                (heap, memo, root)
            };
            let (mut reference, memo, root) = setup();
            let Stepped::Done(places, answer) = step(ctx, &mut reference, &memo, root, 0) else {
                panic!("both list endpoints are resolved")
            };
            let check = |h: &Heap, result| {
                let Ok(Stepped::Done(reads, got)) = result else {
                    panic!("the selected end must finish")
                };
                assert_eq!(reads.len(), if empty { 1 } else { 2 });
                assert_eq!(reads[0].expr, list);
                assert_eq!(reads.len(), places.len());
                for (p, q) in reads.iter().zip(&places) {
                    assert!(same_place(*p, *q));
                }
                match (empty, answer, got) {
                    (true, Outcome::Violation(id), Outcome::Violation(actual)) => {
                        assert_eq!(id, actual);
                        let sources = h.sources_of(actual);
                        assert_eq!(sources.len(), 1);
                        assert!(matches!(
                            h.cells[sources[0]],
                            Cell::Source(_, Req::ListNotEmpty)
                        ));
                    }
                    (false, Outcome::Val(id), Outcome::Val(actual)) => {
                        assert_eq!(id, actual);
                        assert_eq!(reads[1].expr, expected);
                    }
                    _ => panic!("a nonempty selection returns the chosen number"),
                }
            };
            let (mut heap, memo, root) = setup();
            let (done, requests) = replay_step(ctx, &mut heap, &memo, root, usize::MAX);
            check(&heap, done);
            if empty {
                assert!(requests.len() >= 4);
            } else {
                assert_eq!(requests, [2]);
            }
            for grants in 0..requests.len() {
                let (mut heap, memo, root) = setup();
                let (stop, asked) = replay_step(ctx, &mut heap, &memo, root, grants);
                assert!(matches!(stop, Err(Stop::Refused)));
                assert_eq!(asked, requests[..=grants]);
                let (retry, _) = replay_step(ctx, &mut heap, &memo, root, usize::MAX);
                check(&heap, retry);
            }
        }
    }
}

#[test]
fn map_retries_keep_equal_elements_in_distinct_lazy_frames() {
    use crate::eval::outcome::{Entry, Stepped};
    use crate::eval::steps::step;

    let mut b = Builder::new();
    let source = b.list(&[11; 17]);
    let body = b.binder(0);
    let output = b.exprs.intern(Node::Map(source, body));
    let member = Member {
        row_arguments: Vec::new(),
        label: 0,
        ty: Ty::List(Elem::Number),
        about: 0,
        expr: output,
    };
    let prepared = prepare(
        program(b, vec![definition(vec![member])]),
        empty_annotations(),
    );
    let data = Request::new();
    let ctx = Ctx::new(&prepared, &data);
    let setup = || {
        let mut heap = Heap::new();
        let place = ctx.root_places(&mut heap)[0];
        let input = Place {
            expr: source,
            ..place
        };
        let mut memo = Memo::new();
        let (miss, requests) = replay_step(ctx, &mut heap, &memo, place, 0);
        assert!(
            matches!(miss, Ok(Stepped::Need(p, 0)) if p.frame == input.frame && p.expr == source)
        );
        assert!(requests.is_empty());
        let Stepped::Done(reads, outcome) = step(ctx, &mut heap, &memo, input, 0) else {
            panic!("a list literal returns its pending elements")
        };
        assert!(reads.is_empty());
        memo.push(Entry {
            place: input,
            outcome,
        });
        heap.cells.shrink_to_fit();
        (heap, memo, place)
    };
    let (mut reference, memo, place) = setup();
    let Stepped::Done(reads, Outcome::Val(expected)) = step(ctx, &mut reference, &memo, place, 0)
    else {
        panic!("map must return without forcing a body")
    };
    assert_eq!(reads.len(), 1);
    assert_eq!(reads[0].expr, source);
    let (mut heap, memo, place) = setup();
    let (complete, requests) = replay_step(ctx, &mut heap, &memo, place, usize::MAX);
    assert!(matches!(complete, Ok(Stepped::Done(_, Outcome::Val(id))) if id == expected));
    assert_eq!(requests[..2], [1, 17]);
    assert!(requests.len() > 2);
    for grants in 0..requests.len() {
        let (mut heap, memo, place) = setup();
        let (stop, asked) = replay_step(ctx, &mut heap, &memo, place, grants);
        assert!(matches!(stop, Err(Stop::Refused)));
        assert_eq!(asked, requests[..=grants]);
        let (retry, _) = replay_step(ctx, &mut heap, &memo, place, usize::MAX);
        let Ok(Stepped::Done(got, Outcome::Val(list))) = retry else {
            panic!("retry must return every delayed body")
        };
        assert_eq!(list, expected);
        assert_eq!(got.len(), 1);
        assert_eq!((got[0].frame, got[0].expr), (place.frame, source));
        let Cell::List(span) = heap.cells[list] else {
            panic!("map returns a list")
        };
        assert_eq!(span.len, 17);
        for (index, id) in heap.ids_of(span).iter().enumerate() {
            let Cell::Pending(expr, frame) = heap.cells[*id] else {
                panic!("a mapped body must be pending")
            };
            let Cell::Frame(_, owner, bind, parent) = heap.cells[frame] else {
                panic!("a mapped body has its own frame")
            };
            assert_eq!((parent, owner, expr), (place.frame, Some(0), body));
            assert_eq!((bind.position, bind.operator), (index + 1, output));
        }
    }
}

#[test]
fn interval_comparisons_check_every_magnitude_before_using_the_result() {
    use crate::eval::outcome::Stepped;
    use crate::math::naturals::Natural;

    let mut b = Builder::new();
    let mut large = |low| {
        b.exprs.intern(Node::Number(rationals::whole(
            false,
            Natural {
                limbs: vec![low, 0, 0, 0, 1],
            },
        )))
    };
    let low = large(0);
    let high = large(1);
    let small = b.num(1);
    let range = b.exprs.intern(Node::Range(high, low));
    let lower = b.exprs.intern(Node::Lower(range));
    let upper = b.exprs.intern(Node::Upper(range));
    let mut members = vec![number_member(0, lower), number_member(1, upper)];
    for (label, value) in [(2, low), (3, high), (4, small)] {
        let expr = b.exprs.intern(Node::Member(value, range));
        members.push(Member {
            row_arguments: Vec::new(),
            label,
            ty: Ty::Elem(Elem::Boolean),
            about: label,
            expr,
        });
    }
    let prepared = prepare(program(b, vec![definition(members)]), empty_annotations());
    let data = Request::new();
    let ctx = Ctx::new(&prepared, &data);
    let (mut heap, memo) = run(ctx);
    let roots = ctx.root_places(&mut heap);
    let id = |place: Place| match entry_outcome(&memo, place.frame, place.expr) {
        Some(Outcome::Val(id)) => *id,
        _ => panic!("a comparable operand must have a value"),
    };
    assert_eq!(
        id(roots[0]),
        id(Place {
            expr: low,
            ..roots[0]
        })
    );
    assert_eq!(
        id(roots[1]),
        id(Place {
            expr: high,
            ..roots[1]
        })
    );
    for (place, expected) in roots[2..].iter().zip([true, false, false]) {
        assert!(matches!(heap.cells[id(*place)],Cell::Bool(actual) if expected == actual));
    }
    let base = Place {
        expr: range,
        ..roots[0]
    };
    for (index, place) in std::iter::once(base).chain(roots).enumerate() {
        let (result, sizes) = replay_step(ctx, &mut heap, &memo, place, usize::MAX);
        let Ok(Stepped::Done(reads, Outcome::Val(value))) = result else {
            panic!("a cached interval step must return its value")
        };
        assert_eq!(value, id(place));
        let operands: &[usize] = match index {
            0 => &[high, low],
            1 | 2 => &[range],
            3 => &[low, range],
            4 => &[high, range],
            5 => &[small, range],
            _ => unreachable!(),
        };
        assert_eq!(reads.iter().map(|p| p.expr).collect::<Vec<_>>(), operands);
        assert!(reads.iter().all(|p| p.frame == place.frame));
        if index == 0 || index >= 3 {
            assert!(sizes.len() > 3);
        }
        for denied in 0..sizes.len() {
            let (attempt, prefix) = replay_step(ctx, &mut heap, &memo, place, denied);
            assert!(matches!(attempt, Err(Stop::Refused)));
            assert_eq!(prefix, sizes[..=denied]);
        }
    }
}

#[test]
fn comparisons_share_exact_ordering_and_retain_strict_causes() {
    use crate::eval::outcome::Stepped;
    use crate::eval::steps::{try_step_pair, PairKind};
    use crate::eval::storage::Reservations;
    use crate::math::naturals::Natural;

    let mut b = Builder::new();
    let given = b.exprs.intern(Node::Given(0, None));
    let missing = b.name(0);
    let zero = b.num(0);
    let one = b.num(1);
    let small = b.num(2);
    let huge = b.exprs.intern(Node::Number(rationals::whole(
        false,
        Natural {
            limbs: vec![1, 0, 0, 0, 1],
        },
    )));
    let red = b.exprs.intern(Node::Text(vec![114, 101, 100]));
    let reed = b.exprs.intern(Node::Text(vec![114, 101, 101, 100]));
    let yes = b.exprs.intern(Node::Boolean(true));
    let no = b.exprs.intern(Node::Boolean(false));
    let fault = b.prim(Op::Div, one, zero);
    let cases = [
        (Op::Lt, small, huge, Some(true)),
        (Op::Le, huge, small, Some(false)),
        (Op::Gt, huge, huge, Some(false)),
        (Op::Ge, huge, huge, Some(true)),
        (Op::Is, huge, huge, Some(true)),
        (Op::Is, red, reed, Some(false)),
        (Op::Is, yes, no, Some(false)),
        (Op::Le, fault, missing, None),
    ];
    let mut members = vec![number_member(0, given)];
    for (i, (op, a, b_id, _)) in cases.iter().copied().enumerate() {
        members.push(Member {
            row_arguments: Vec::new(),
            label: i + 1,
            ty: Ty::Elem(Elem::Boolean),
            about: i + 1,
            expr: b.prim(op, a, b_id),
        });
    }
    let prepared = prepare(program(b, vec![definition(members)]), empty_annotations());
    let data = Request::new();
    let ctx = Ctx::new(&prepared, &data);
    let (mut heap, memo) = run(ctx);
    let roots = ctx.root_places(&mut heap);
    assert_eq!(roots.len(), cases.len() + 1);
    for (place, (op, a, b, expected)) in roots.into_iter().skip(1).zip(cases) {
        let baseline = entry_outcome(&memo, place.frame, place.expr).unwrap();
        for keep in [false, true] {
            let mut host = Reservations {
                grants: usize::MAX,
                sizes: Vec::new(),
            };
            let Ok(Stepped::Done(reads, out)) = try_step_pair(
                &mut heap,
                &memo,
                place,
                PairKind::Compare(op),
                &[a, b],
                keep,
                &mut host,
            ) else {
                panic!("each operand was evaluated in this frame")
            };
            if keep {
                assert_eq!(reads.iter().map(|p| p.expr).collect::<Vec<_>>(), [a, b]);
                assert!(reads.iter().all(|p| p.frame == place.frame));
            } else {
                assert!(reads.is_empty());
            }
            match (baseline, out, expected) {
                (Outcome::Val(original), Outcome::Val(id), Some(want)) => {
                    assert_eq!(*original, id);
                    assert!(matches!(heap.cells[id],Cell::Bool(actual) if actual==want));
                    if a == red || a == yes {
                        assert_eq!(host.sizes.len(), usize::from(keep));
                    } else {
                        assert!(host.sizes.len() >= 4);
                    }
                }
                (Outcome::Violation(original), Outcome::Violation(id), None) => {
                    assert_eq!(*original, id);
                    assert_eq!(requirements_of(&heap, &out), ["divisorNotZero", "present"]);
                }
                _ => panic!("a checked comparison must agree with the recorded result"),
            }
            for denied in 0..host.sizes.len() {
                let mut stopped = Reservations {
                    grants: denied,
                    sizes: Vec::new(),
                };
                assert!(matches!(
                    try_step_pair(
                        &mut heap,
                        &memo,
                        place,
                        PairKind::Compare(op),
                        &[a, b],
                        keep,
                        &mut stopped
                    ),
                    Err(Stop::Refused)
                ));
                assert_eq!(stopped.sizes, host.sizes[..=denied]);
            }
        }
    }
}

#[test]
fn negating_a_veto_probe_keeps_the_mixed_causes_in_order_on_retry() {
    use crate::eval::outcome::Stepped;
    let mut b = Builder::new();
    let given = b.exprs.intern(Node::Given(0, None));
    let one = b.num(1);
    let zero = b.num(0);
    let quotient = b.prim(Op::Div, one, zero);
    let q = b.name(1);
    let missing = b.name(0);
    let product = b.prim(Op::Mul, q, missing);
    let mut members = vec![number_member(0, given), number_member(1, quotient)];
    for (label, expr) in [(2, one), (3, q), (4, product)] {
        let probe = b.exprs.intern(Node::IsVeto(expr));
        members.push(Member {
            row_arguments: Vec::new(),
            label,
            ty: Ty::Elem(Elem::Boolean),
            about: label,
            expr: b.exprs.intern(Node::Prim(Op::Not, vec![probe])),
        });
    }
    let prepared = prepare(program(b, vec![definition(members)]), empty_annotations());
    let data = Request::new();
    let ctx = Ctx::new(&prepared, &data);
    let (mut heap, memo) = run(ctx);
    for place in ctx.root_places(&mut heap).into_iter().skip(2) {
        let Node::Prim(Op::Not, es) = &ctx.program.exprs.nodes[place.expr] else {
            panic!("BUG: expected negation")
        };
        let operand = Place {
            expr: es[0],
            ..place
        };
        let (first, partial) = replay_step(ctx, &mut heap, &Memo::new(), place, usize::MAX);
        assert!(matches!(first,Ok(Stepped::Need(p,0)) if same_place(p,operand)));
        let (result, requests) = replay_step(ctx, &mut heap, &memo, place, usize::MAX);
        assert!(!partial.is_empty());
        assert_eq!(partial, requests[..partial.len()]);
        let Ok(Stepped::Done(reads, answer)) = result else {
            panic!("BUG: the inspection is memoised")
        };
        assert_eq!(reads.len(), 1);
        assert!(same_place(reads[0], operand));
        let inspected =
            entry_outcome(&memo, operand.frame, operand.expr).expect("the negated probe");
        match (inspected, answer) {
            (Outcome::Val(a), Outcome::Val(b)) => assert!(
                matches!((&heap.cells[*a],&heap.cells[b]),(Cell::Bool(x),Cell::Bool(y)) if x!=y)
            ),
            (Outcome::Violation(v), Outcome::Violation(id)) => {
                assert_eq!(*v, id);
                assert_eq!(
                    requirements_of(&heap, &answer),
                    ["divisorNotZero", "present"]
                );
            }
            _ => panic!("BUG: negation only changes Boolean values"),
        }
        for denied in 0..requests.len() {
            let (attempt, sizes) = replay_step(ctx, &mut heap, &memo, place, denied);
            assert!(matches!(attempt, Err(Stop::Refused)));
            assert_eq!(sizes, requests[..=denied]);
        }
    }
}

#[test]
fn a_stated_veto_retains_rows_and_arguments_through_every_refused_write() {
    use crate::eval::cells::{frame_extend, thunk_pending};
    use crate::eval::outcome::{Entry, Stepped};
    use crate::eval::paths::NamedPaths;
    use crate::eval::stacks::{CheckedStack, Pending, PlaceStack, WorkStack};
    use crate::eval::storage::Reservations;

    let mut b = Builder::new();
    let a = b.num(7);
    let z = b.num(11);
    let args = [a, z, a];
    let reject = b
        .exprs
        .intern(Node::Violate(12, args.to_vec(), Ty::Elem(Elem::Number)));
    let prepared = prepare(
        program(b, vec![definition(vec![number_member(2, reject)])]),
        empty_annotations(),
    );
    let data = Request::new();
    let ctx = Ctx::new(&prepared, &data);
    let create = || {
        let mut heap = Heap::new();
        let base = ctx.root_places(&mut heap)[0];
        let worker = thunk_pending(&mut heap, a, base.frame);
        let workers = frame_extend(&mut heap, base.frame, 4, worker, 7);
        let payment = thunk_pending(&mut heap, z, workers);
        let frame = frame_extend(&mut heap, workers, 8, payment, 3);
        let mut memo = Memo::new();
        let mut values = Vec::new();
        for (expr, n) in [(a, 7), (z, 11)] {
            let id = heap.intern(Draft::Num(number_draft(&rationals::from_i64(n))));
            values.push(id);
            memo.push(Entry {
                place: Place { frame, expr },
                outcome: Outcome::Val(id),
            });
        }
        heap.cells.shrink_to_fit();
        (
            heap,
            memo,
            Place {
                frame,
                expr: reject,
            },
            values,
        )
    };
    let stack = |grants| CheckedStack {
        stack: PlaceStack::new(),
        host: Reservations {
            grants,
            sizes: Vec::new(),
        },
    };
    let run = |heap: &mut Heap, memo: &Memo, place, stack: &mut CheckedStack<Reservations>| {
        stack.step(
            ctx,
            heap,
            memo,
            &mut NamedPaths::new(0),
            Pending { place, cursor: 0 },
            true,
        )
    };
    let (mut original, memo, root, values) = create();
    let mut allowed = stack(usize::MAX);
    let Ok(Stepped::Done(reads, Outcome::Violation(v))) =
        run(&mut original, &memo, root, &mut allowed)
    else {
        panic!("BUG: a stated veto produces a violation");
    };
    assert_eq!(reads.iter().map(|p| p.expr).collect::<Vec<_>>(), args);
    assert!(reads.iter().all(|p| p.frame == root.frame));
    let [source] = original.sources_of(v) else {
        panic!("BUG: one stated cause")
    };
    let Cell::Source(owner, Req::Stated(12, ids)) = original.cells[*source] else {
        panic!("BUG: stated cause with its arguments")
    };
    assert_eq!(original.ids_of(ids), [values[0], values[1], values[0]]);
    let Cell::Subject(0, Some(2), rows) = original.cells[owner] else {
        panic!("BUG: veto belongs to the rule")
    };
    assert_eq!(
        original
            .enclosings_of(rows)
            .iter()
            .map(|row| (row.operator, row.position))
            .collect::<Vec<_>>(),
        [(8, 3), (4, 7)]
    );
    let requests = allowed.host.sizes;
    assert!(!requests.is_empty());
    for denied in 0..requests.len() {
        let (mut heap, memo, place, _) = create();
        let mut check = stack(denied);
        assert!(matches!(
            run(&mut heap, &memo, place, &mut check),
            Err(Stop::Refused)
        ));
        assert_eq!(check.host.sizes, requests[..=denied]);
        check.host.grants = usize::MAX;
        assert!(
            matches!(run(&mut heap,&memo,place,&mut check),Ok(Stepped::Done(r,Outcome::Violation(id))) if id==v && r.len()==args.len())
        );
        assert_eq!(heap.sources_of(v), original.sources_of(v));
        assert_eq!(heap.ids_of(ids), original.ids_of(ids));
    }
}

#[test]
fn application_retries_keep_row_paths_and_lazy_argument_owners() {
    use crate::eval::cells::{frame_extend, make_frame, make_instance, thunk_pending};
    use crate::eval::outcome::Stepped;
    use crate::eval::steps::try_step_apply;
    use crate::eval::storage::Reservations;

    let args = [
        Argument { label: 1, expr: 17 },
        Argument { label: 4, expr: 21 },
        Argument { label: 7, expr: 17 },
    ];
    let create = || {
        let mut heap = Heap::new();
        let base = make_instance(&mut heap, 0, 0, Vec::new());
        let root = make_frame(&mut heap, base, Some(0));
        let employee = thunk_pending(&mut heap, 2, root);
        let employees = frame_extend(&mut heap, root, 6, employee, 8);
        let payment = thunk_pending(&mut heap, 3, employees);
        let frame = frame_extend(&mut heap, employees, 5, payment, 2);
        heap.cells.shrink_to_fit();
        (heap, Place { frame, expr: 22 })
    };
    let run = |heap: &mut Heap, place: Place, host: &mut Reservations| {
        try_step_apply(heap, place, 3, 12, &args, host)
    };
    let (mut original, place) = create();
    let mut host = Reservations {
        sizes: Vec::new(),
        grants: usize::MAX,
    };
    let Ok(Stepped::Done(reads, Outcome::Val(value))) = run(&mut original, place, &mut host) else {
        panic!("BUG: an application constructs its value without forcing arguments");
    };
    assert!(reads.is_empty());
    let Cell::Inst(instance) = original.cells[value] else {
        panic!("BUG: expected instance value")
    };
    let Cell::Instance(3, path, span) = original.cells[instance] else {
        panic!("BUG: expected applied instance")
    };
    let Cell::PathPush(inner, Seg::Position(8)) = original.cells[path] else {
        panic!("BUG: expected employee position")
    };
    let Cell::PathPush(start, Seg::Position(2)) = original.cells[inner] else {
        panic!("BUG: expected payment position")
    };
    assert!(matches!(
        original.cells[start],
        Cell::PathPush(0, Seg::Application(12))
    ));
    let stored = original.args_of(span);
    assert_eq!(stored.len(), args.len());
    assert_eq!(stored[0].thunk, stored[2].thunk);
    for (argument, expected) in stored.iter().zip(&args) {
        assert_eq!(argument.label, expected.label);
        assert!(matches!(original.cells[argument.thunk], Cell::Pending(e, f)
            if e == expected.expr && f == place.frame));
    }
    let requests = host.sizes;
    assert!(!requests.is_empty());
    for denied in 0..requests.len() {
        let (mut heap, root) = create();
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: denied,
        };
        assert!(matches!(
            run(&mut heap, root, &mut host),
            Err(Stop::Refused)
        ));
        assert_eq!(host.sizes, requests[..=denied]);
        let prefix = heap.cells.len();
        if path < prefix {
            assert_eq!(path_push(&mut heap, inner, Seg::Position(8)), path);
            assert_eq!(heap.cells.len(), prefix);
        }
        host.grants = usize::MAX;
        assert!(
            matches!(run(&mut heap, root, &mut host),Ok(Stepped::Done(r,Outcome::Val(v))) if r.is_empty() && v == value)
        );
        host.sizes.clear();
        host.grants = 1;
        assert!(
            matches!(run(&mut heap, root, &mut host),Ok(Stepped::Done(r,Outcome::Val(v))) if r.is_empty() && v == value)
        );
        assert_eq!(host.sizes, [args.len()]);
    }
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
            row_arguments: Vec::new(),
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
    let prepared = prepare(program(b, defs), empty_annotations());
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let (mut heap, memo) = run(ctx);
    let o = outcome_of(ctx, &mut heap, &memo, 1);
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
    let prepared = prepare(program(b, vec![definition(members)]), empty_annotations());
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let (mut heap, memo) = run(ctx);
    let first = outcome_of(ctx, &mut heap, &memo, 0);
    assert!(matches!(
        requirement_of(&heap, first),
        Requirement::DivisorNotZero
    ));
    let first_sources = match first {
        Outcome::Violation(s) => *s,
        Outcome::Val(_) => panic!("a violation"),
    };
    match outcome_of(ctx, &mut heap, &memo, 1) {
        Outcome::Violation(s) => assert_eq!(s, &first_sources),
        Outcome::Val(_) => panic!("a violation"),
    }
}

#[test]
fn junction_retries_skip_only_the_completed_prefix_and_replay_all_reads() {
    use crate::eval::{machine::run_place, outcome::Stepped, steps::step};
    for absorbing in [false, true] {
        let mut b = Builder::new();
        let zero = b.num(0);
        let mut operands = Vec::new();
        for n in 1..=64 {
            let number = b.num(n);
            operands.push(b.prim(if absorbing { Op::Lt } else { Op::Gt }, number, zero));
        }
        let stop = b.exprs.intern(Node::Boolean(absorbing));
        let skipped = b.exprs.intern(Node::Boolean(!absorbing));
        operands.extend([stop, skipped]);
        let expr = b.exprs.intern(if absorbing {
            Node::Or(operands.clone())
        } else {
            Node::And(operands.clone())
        });
        let member = Member {
            row_arguments: Vec::new(),
            label: 0,
            ty: Ty::Elem(Elem::Boolean),
            about: 0,
            expr,
        };
        let prepared = prepare(
            program(b, vec![definition(vec![member])]),
            empty_annotations(),
        );
        let request = Request::new();
        let ctx = Ctx::new(&prepared, &request);
        let mut heap = Heap::new();
        let root = ctx.root_places(&mut heap)[0];
        let mut memo = Memo::new();
        let mut cursor = 0;
        for (i, &expr) in operands[..65].iter().enumerate() {
            let Stepped::Need(p, next) = step(ctx, &mut heap, &memo, root, cursor) else {
                panic!("BUG: a junction operand is still missing");
            };
            assert_eq!((p.frame, p.expr, next), (root.frame, expr, i));
            run_place(ctx, &mut heap, &mut memo, p).unwrap();
            cursor = next;
        }
        for start in [cursor, 0] {
            let Stepped::Done(reads, Outcome::Val(id)) = step(ctx, &mut heap, &memo, root, start)
            else {
                panic!("BUG: the absorbing operand decides the junction");
            };
            assert_eq!(id, value_bool(&mut heap, absorbing));
            assert_eq!(
                reads.iter().map(|p| p.expr).collect::<Vec<_>>(),
                operands[..65]
            );
        }
        assert!(memo
            .index_of(Place {
                frame: root.frame,
                expr: skipped
            })
            .is_none());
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
            row_arguments: Vec::new(),
            label: 1,
            ty: Ty::Elem(Elem::Boolean),
            about: 1,
            expr: both,
        },
        Member {
            row_arguments: Vec::new(),
            label: 2,
            ty: Ty::Elem(Elem::Boolean),
            about: 2,
            expr: either,
        },
    ];
    let prepared = prepare(program(b, vec![definition(members)]), empty_annotations());
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let (mut heap, memo) = run(ctx);
    let and_outcome = outcome_of(ctx, &mut heap, &memo, 1);
    match and_outcome {
        Outcome::Val(v) => assert_eq!(*v, value_bool(&mut heap, false)),
        Outcome::Violation(_) => panic!("false absorbs"),
    }
    let or_outcome = outcome_of(ctx, &mut heap, &memo, 2);
    assert!(matches!(
        requirement_of(&heap, or_outcome),
        Requirement::Present
    ));
}

/// The requirements of the sources of a violation, in order.
fn requirements_of(heap: &Heap, o: &Outcome) -> Vec<&'static str> {
    match o {
        Outcome::Violation(v) => heap
            .sources_of(*v)
            .iter()
            .map(|s| match &heap.cells[*s] {
                Cell::Source(_, Req::Present) => "present",
                Cell::Source(_, Req::DivisorNotZero) => "divisorNotZero",
                _ => panic!("a requirement that the tests do not name"),
            })
            .collect(),
        Outcome::Val(_) => panic!("a violation"),
    }
}

#[test]
fn a_violation_holds_every_source_it_read() {
    let mut b = Builder::new();
    let given = b.exprs.intern(Node::Given(0, None));
    let one = b.num(1);
    let zero = b.num(0);
    let quotient = b.prim(Op::Div, one, zero);
    let q = b.name(1);
    let absent = b.name(0);
    let product = b.prim(Op::Mul, q, absent);
    let below = b.prim(Op::Lt, q, one);
    let absent_below = b.prim(Op::Lt, absent, one);
    let fails = b.name(3);
    let both = b.exprs.intern(Node::And(vec![fails, absent_below]));
    let boolean = |label: usize, expr: usize| Member {
        row_arguments: Vec::new(),
        label,
        ty: Ty::Elem(Elem::Boolean),
        about: label,
        expr,
    };
    let members = vec![
        number_member(0, given),
        number_member(1, quotient),
        number_member(2, product),
        boolean(3, below),
        boolean(4, both),
    ];
    let prepared = prepare(program(b, vec![definition(members)]), empty_annotations());
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let (mut heap, memo) = run(ctx);
    let strict_outcome = outcome_of(ctx, &mut heap, &memo, 2);
    assert_eq!(
        requirements_of(&heap, strict_outcome),
        vec!["divisorNotZero", "present"]
    );
    let junction_outcome = outcome_of(ctx, &mut heap, &memo, 4);
    assert_eq!(
        requirements_of(&heap, junction_outcome),
        vec!["divisorNotZero", "present"]
    );
}

#[test]
fn growing_violations_share_source_ids_and_keep_every_prefix() {
    const COUNT: usize = 256;
    let mut b = Builder::new();
    let one = b.num(1);
    let zero = b.num(0);
    let quotient = b.prim(Op::Div, one, zero);
    let mut members = vec![number_member(0, b.exprs.intern(Node::Given(0, None)))];
    let mut total = b.name(0);
    for label in 1..COUNT {
        let term = if label % 2 == 0 {
            b.exprs.intern(Node::Given(label, None))
        } else {
            quotient
        };
        members.push(number_member(label, term));
        let next = b.name(label);
        let sum = b.prim(Op::Add, total, next);
        members.push(number_member(COUNT + label, sum));
        total = b.name(COUNT + label);
    }
    let first = b.name(0);
    let repeated = b.prim(Op::Add, total, first);
    members.push(number_member(2 * COUNT, repeated));
    let prepared = Prepared::new(program(b, vec![definition(members)]), empty_annotations())
        .expect("room for all terms");
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let (mut heap, memo) = run(ctx);
    let roots = ctx.root_places(&mut heap);
    let mut sources = Vec::new();
    for label in 0..COUNT {
        let input = roots[(2 * label).saturating_sub(1)];
        let Outcome::Violation(id) = memo.entries[memo.index_of(input).unwrap()].outcome else {
            panic!("expected an input or division violation");
        };
        let [source] = heap.sources_of(id) else {
            panic!("each operand contributes one cause");
        };
        sources.push(*source);
        let sum = roots[2 * label];
        let Outcome::Violation(v) = memo.entries[memo.index_of(sum).unwrap()].outcome else {
            panic!("expected an accumulated violation");
        };
        assert_eq!(heap.sources_of(v), sources);
    }
    assert_eq!(heap.ids.iter().map(Vec::len).sum::<usize>(), COUNT);
    let root = *roots.last().unwrap();
    let explanation = explain(ctx, &mut heap, &memo, root).unwrap();
    let result = explanation.last().unwrap();
    assert!(same_place(result.place, root));
    let Outcome::Violation(id) = result.outcome else {
        panic!("expected a violation after reading the first input again");
    };
    assert_eq!(heap.sources_of(id), sources);
    let expected: Vec<_> = (0..COUNT)
        .map(|i| {
            if i % 2 == 0 {
                "present"
            } else {
                "divisorNotZero"
            }
        })
        .collect();
    assert_eq!(requirements_of(&heap, &result.outcome), expected);
    assert_eq!(heap.ids.iter().map(Vec::len).sum::<usize>(), COUNT);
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
            row_arguments: Vec::new(),
            label: 0,
            ty: Ty::List(Elem::Number),
            about: 0,
            expr: items,
        },
        number_member(1, total),
        Member {
            row_arguments: Vec::new(),
            label: 2,
            ty: Ty::List(Elem::Number),
            about: 2,
            expr: unread,
        },
    ];
    let prepared = prepare(program(b, vec![definition(members)]), empty_annotations());
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let mut heap = Heap::new();
    let by_eval = eval(ctx, &mut heap).unwrap();
    let by_sweep = sweep(ctx, &mut heap).unwrap();
    assert_eq!(by_sweep.entries.len(), by_eval.entries.len() + 2);
    let places = ctx.root_places(&mut heap);
    let by_explain = explain(ctx, &mut heap, &by_sweep, places[1]).unwrap();
    let last = by_explain.last().expect("an entry");
    assert!(same_place(last.place, places[1]));
    assert!(is_number(&heap, &last.outcome, 3));
    // the sum, the name of the list and the list, and for each element its body and its item
    assert_eq!(by_explain.len(), 7);
    let mut i = 0;
    while i < by_explain.len() {
        let mut k = 0;
        while k < by_explain[i].reads.len() {
            let r = by_explain[i].reads[k];
            let mut earlier = false;
            let mut j = 0;
            while j < i {
                earlier = earlier || same_place(by_explain[j].place, r);
                j += 1;
            }
            assert!(earlier, "every place read has an earlier entry");
            k += 1;
        }
        i += 1;
    }
}

fn amount_of(heap: &Heap, o: &Outcome) -> (Rational, Vec<(usize, i64)>) {
    match o {
        Outcome::Val(v) => match &heap.cells[*v] {
            Cell::Amount(x, Measure::Dimension(d)) => {
                (heap.rational(*x), heap.dims_of(*d).to_vec())
            }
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

pub(super) fn family_with_units() -> Prepared {
    let mut b = Builder::new();
    let members = (0..35)
        .map(|label| number_member(label, b.num(label as i64)))
        .collect();
    let mut family = unit_program(&mut b, members);
    for name in 1..18 {
        let size = b.num(name as i64);
        family.tables[0]
            .rows
            .push(crate::ir::program::UnitRow { name, size });
    }
    let mut program = program(b, vec![family]);
    program.measures.push(crate::ir::program::MeasureDecl::Own);
    prepare(program, empty_annotations())
}

#[test]
fn measured_conversion_carries_the_host_from_operand_reads_to_the_last_write() {
    use crate::eval::cells::value_num;
    use crate::eval::storage::Reservations;
    use crate::eval::units::{try_convert, Conversion};
    use crate::math::naturals::power_of_two;

    let mut b = Builder::new();
    let n = b.num(3);
    let definition = unit_program(&mut b, vec![number_member(0, n)]);
    let mut program = program(b, vec![definition]);
    program.measures.push(crate::ir::program::MeasureDecl::Own);
    let prepared = prepare(program, empty_annotations());
    let data = Request::new();
    let ctx = Ctx::new(&prepared, &data);
    let three = rationals::from_i64(3);
    let scale = rationals::whole(false, power_of_two(130));
    for (supplied, exponent) in [(None, 1), (Some(&three), 1), (Some(&three), 256)] {
        let run = |grants| {
            let mut heap = Heap::new();
            let frame = ctx.root_places(&mut heap)[0].frame;
            let source = value_num(&mut heap, scale.clone());
            let mut host = Reservations {
                sizes: vec![11],
                grants,
            };
            let conversion = Conversion {
                supplied,
                exponents: &[exponent],
                dimension: &[(0, exponent)],
            };
            let result = try_convert(ctx, &mut heap, frame, conversion, &[source], &mut host);
            (result, heap, host.sizes)
        };
        let (result, heap, requests) = run(usize::MAX);
        let outcome = result.unwrap().unwrap();
        if exponent == 256 {
            assert!(matches!(
                requirement_of(&heap, &outcome),
                Requirement::WithinExactLimit(Op::Pow)
            ));
        } else {
            let (value, dimensions) = amount_of(&heap, &outcome);
            let expected = if supplied.is_some() {
                rationals::whole(
                    false,
                    crate::math::naturals::Natural {
                        limbs: vec![0, 0, 0, 0, 12],
                    },
                )
            } else {
                scale.clone()
            };
            assert!(rationals::same(&value, &expected));
            assert_eq!(dimensions, [(0, 1)]);
        }
        assert_eq!(requests[0..2], [11, 1]);
        for grants in 1..requests.len() {
            let (denied, _, prefix) = run(grants);
            assert!(matches!(denied, Err(Stop::Refused)));
            assert_eq!(prefix, requests[..=grants]);
        }
    }
}

#[test]
fn repeated_unit_instances_keep_both_size_reads_but_share_the_frame() {
    use crate::eval::cells::{frame_instance, frame_owner, value_inst, value_num};
    use crate::eval::storage::Reservations;
    use crate::eval::units::try_size_places;

    let mut b = Builder::new();
    let n = b.num(3);
    let definition = unit_program(&mut b, vec![number_member(0, n)]);
    let mut program = program(b, vec![definition]);
    program.measures.push(crate::ir::program::MeasureDecl::Own);
    let prepared = prepare(program, empty_annotations());
    let data = Request::new();
    let ctx = Ctx::new(&prepared, &data);
    let run = |grants| {
        let mut heap = Heap::new();
        let root = ctx.root_places(&mut heap)[0];
        let instance = frame_instance(&heap, root.frame);
        let id = value_inst(&mut heap, instance);
        let n = value_num(&mut heap, rationals::one());
        let values = [Outcome::Val(id), Outcome::Val(n), Outcome::Val(id)];
        heap.cells.shrink_to_fit();
        let before = heap.cells.len();
        let mut host = Reservations {
            sizes: vec![5],
            grants,
        };
        let result = try_size_places(ctx, &mut heap, &[(0, 0); 3], &values, &mut host);
        (result, heap, host.sizes, before, instance)
    };
    let (result, heap, requests, before, instance) = run(usize::MAX);
    let pair = result.unwrap();
    assert_eq!(pair.len(), 2);
    assert!(same_place(pair[0], pair[1]));
    assert_eq!(pair[0].expr, ctx.size_of_expr(0, 0));
    assert_eq!(frame_instance(&heap, pair[0].frame), instance);
    assert_eq!(frame_owner(&heap, pair[0].frame), None);
    assert_eq!(heap.cells.len(), before + 1);
    assert_eq!(&requests[..3], &[5, 3, before + 1]);
    for grants in 1..requests.len() {
        let (denied, partial, prefix, _, _) = run(grants);
        assert!(matches!(denied, Err(Stop::Refused)));
        assert_eq!(partial.cells.len(), before);
        assert_eq!(prefix, requests[..=grants]);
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
        row_arguments: Vec::new(),
        label: 0,
        ty: dimension_ty,
        about: 0,
        expr: unit,
    };
    let def = unit_program(&mut b, vec![member]);
    let mut p = program(b, vec![def]);
    p.measures.push(crate::ir::program::MeasureDecl::Own);
    let prepared = prepare(p, empty_annotations());
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let (mut heap, memo) = run(ctx);
    let o = outcome_of(ctx, &mut heap, &memo, 0);
    let (q, d) = amount_of(&heap, o);
    assert!(matches!(
        rationals::compare(&q, &rationals::from_i64(100)),
        Order::Equal
    ));
    assert_eq!(d, vec![(0, 1)]);
}

#[test]
fn repeated_factors_suspend_on_the_first_absent_size_and_keep_each_read() {
    use crate::eval::outcome::Stepped;
    use crate::ir::program::Factor;

    let mut b = Builder::new();
    let me = b.exprs.intern(Node::SelfInstance);
    let factor = || Factor {
        instance: me,
        measure: 0,
        unit: 0,
        exponent: 1,
    };
    let unit = b.exprs.intern(Node::Unit(vec![factor(), factor()]));
    let member = Member {
        row_arguments: Vec::new(),
        label: 0,
        ty: Ty::Elem(Elem::Measure(crate::ir::syntax::Meas::Dimension(vec![(
            0, 2,
        )]))),
        about: 0,
        expr: unit,
    };
    let definition = unit_program(&mut b, vec![member]);
    let mut p = program(b, vec![definition]);
    p.measures.push(crate::ir::program::MeasureDecl::Own);
    let prepared = prepare(p, empty_annotations());
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let (mut heap, memo) = run(ctx);
    let root = ctx.root_places(&mut heap)[0];
    let instance = Place {
        frame: root.frame,
        expr: me,
    };
    let size = ctx.size_of_expr(0, 0);
    let (full, writes) = replay_step(ctx, &mut heap, &memo, root, usize::MAX);
    let Stepped::Done(reads, outcome) = full.unwrap() else {
        panic!("both factors are in the memo");
    };
    let (n, dim) = amount_of(&heap, &outcome);
    assert!(rationals::same(&n, &rationals::from_i64(10000)));
    assert_eq!(dim, [(0, 2)]);
    assert_eq!(reads.len(), 4);
    assert!(same_place(reads[0], instance));
    assert!(same_place(reads[1], instance));
    assert_eq!(reads[2].expr, size);
    assert!(same_place(reads[2], reads[3]));
    let empty = Memo::new();
    let mut partial = Memo::new();
    partial.push(memo.entries[memo.index_of(instance).unwrap()]);
    let (first, initial) = replay_step(ctx, &mut heap, &empty, root, usize::MAX);
    let (second, after) = replay_step(ctx, &mut heap, &partial, root, usize::MAX);
    assert!(matches!(first, Ok(Stepped::Need(p, 0)) if same_place(p, instance)));
    assert!(matches!(second, Ok(Stepped::Need(p, 0)) if same_place(p, reads[2])));
    assert_eq!(initial, [2; 5]);
    assert!(initial.len() < after.len() && after.len() < writes.len());
    for (saved, history) in [(&empty, initial), (&partial, after), (&memo, writes)] {
        for grants in 0..history.len() {
            let (denied, prefix) = replay_step(ctx, &mut heap, saved, root, grants);
            assert!(matches!(denied, Err(Stop::Refused)));
            assert_eq!(prefix, history[..=grants]);
        }
    }
}

#[test]
fn dimension_storage_preserves_cancellation_and_stops_at_the_first_refusal() {
    use crate::eval::storage::Reservations;
    use crate::ir::program::MeasureDecl;

    let mut p = program(Builder::new(), vec![definition(Vec::new())]);
    p.measures = vec![
        MeasureDecl::Own,
        MeasureDecl::Own,
        MeasureDecl::Derived(vec![(0, 1), (1, -1)]),
    ];
    let prepared = prepare(p, empty_annotations());
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    for (factors, expected) in [
        (vec![], vec![]),
        (vec![(2, 1), (1, 1)], vec![(0, 1)]),
        (vec![(2, 1), (2, -1)], vec![]),
        (vec![(0, -1), (2, 2)], vec![(0, 1), (1, -2)]),
    ] {
        let mut host = Reservations {
            grants: usize::MAX,
            sizes: Vec::new(),
        };
        assert_eq!(ctx.factors_dimension_narrow(&factors), expected);
        let result = ctx.try_factors_dimension_narrow(&factors, &mut host);
        assert!(matches!(result, Ok(actual) if actual == expected));
        assert_eq!(host.sizes.is_empty(), factors.is_empty());
        for grants in 0..host.sizes.len() {
            let mut denied = Reservations {
                grants,
                sizes: Vec::new(),
            };
            let result = ctx.try_factors_dimension_narrow(&factors, &mut denied);
            assert!(matches!(result, Err(Stop::Refused)));
            assert_eq!(denied.sizes, host.sizes[..=grants]);
        }
    }
}

fn measured_member(dimension_ty: Ty) -> Prepared {
    let mut b = Builder::new();
    let given = b.exprs.intern(Node::Given(0, None));
    let member = Member {
        row_arguments: Vec::new(),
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
    prepare(p, annotations)
}

#[test]
fn a_wrong_shape_retains_one_copy_of_the_declared_dimension() {
    use crate::eval::outcome::Stepped;
    use crate::ir::syntax::Meas;

    let prepared = measured_member(Ty::List(Elem::Range(RangeOf::Measure(Meas::Dimension(
        vec![(0, 1)],
    )))));
    let memo = Memo::new();
    for grants in 0..=8 {
        let mut request = Request::new();
        let mut heap = Heap::new();
        let key = path_push(&mut heap, 0, Seg::Label(0));
        let flag = request.add(ReqVal::Bool(true));
        request.supply(key, flag);
        let ctx = Ctx::new(&prepared, &request);
        assert!(intake(ctx, &heap));
        let place = ctx.root_places(&mut heap)[0];
        heap.cells.shrink_to_fit();
        let cells = heap.cells.len();
        let expected = [1, cells + 1, 1, 1, cells + 2, 1, 1, cells + 3];
        let (response, sizes) = replay_step(ctx, &mut heap, &memo, place, grants);
        assert_eq!(sizes, expected[..(grants + 1).min(expected.len())]);
        if grants < expected.len() {
            assert!(matches!(response, Err(Stop::Refused)));
            let published = usize::from(grants >= 5);
            assert_eq!(heap.types.len(), published);
            assert_eq!(
                heap.cells.len(),
                cells + usize::from(grants >= 2) + published
            );
            continue;
        }
        let Ok(Stepped::Done(reads, Outcome::Violation(id))) = response else {
            panic!("a Boolean cannot supply a list of measured ranges")
        };
        assert!(reads.is_empty());
        assert_shape_source(&heap, id);
        let [Ty::List(Elem::Range(RangeOf::Measure(Meas::Dimension(dim))))] = heap.types.as_slice()
        else {
            panic!("expected the declared dimension")
        };
        assert_eq!(dim, &[(0, 1)]);
        let (second, repeated) = replay_step(ctx, &mut heap, &memo, place, 0);
        assert!(repeated.is_empty());
        assert!(matches!(second,
            Ok(Stepped::Done(reads, Outcome::Violation(again))) if reads.is_empty() && again == id));
        assert_eq!(heap.types.len(), 1);
    }
}

#[test]
fn supplied_scalars_publish_only_after_their_words_and_cell_are_granted() {
    use crate::eval::outcome::Stepped;
    use crate::math::naturals::Natural;

    let amount = rationals::whole(
        false,
        Natural {
            limbs: vec![5, 0, 0, 0, 1],
        },
    );
    let text = vec![0x41, 0x20ac, 0x1f6b2];
    for (ty, value, payload) in [
        (Elem::Boolean, ReqVal::Bool(true), vec![]),
        (Elem::Number, ReqVal::Num(rationals::from_i64(73)), vec![]),
        (Elem::Number, ReqVal::Num(amount), vec![1, 6]),
        (Elem::Text, ReqVal::Text(text), vec![1, 3]),
    ] {
        let prepared = measured_member(Ty::Elem(ty));
        let mut request = Request::new();
        let mut heap = Heap::new();
        let key = path_push(&mut heap, 0, Seg::Label(0));
        let index = request.add(value);
        request.supply(key, index);
        let ctx = Ctx::new(&prepared, &request);
        assert!(intake(ctx, &heap));
        let place = ctx.root_places(&mut heap)[0];
        let memo = Memo::new();
        heap.cells.shrink_to_fit();
        let cells = heap.cells.len();
        let mut expected = payload;
        expected.push(cells + 1);
        for grants in 0..expected.len() {
            heap.words.shrink_to_fit();
            let (response, sizes) = replay_step(ctx, &mut heap, &memo, place, grants);
            assert!(matches!(response, Err(Stop::Refused)));
            assert_eq!(sizes, expected[..=grants]);
            assert_eq!(heap.cells.len(), cells);
            assert!(heap.words.is_empty());
        }
        heap.words.shrink_to_fit();
        let (response, sizes) = replay_step(ctx, &mut heap, &memo, place, expected.len());
        assert_eq!(sizes, expected);
        let Ok(Stepped::Done(reads, Outcome::Val(id))) = response else {
            panic!("a scalar has no dependencies")
        };
        assert_eq!(id, cells);
        assert!(reads.is_empty());
        let draft = match &ctx.request.values[index] {
            ReqVal::Bool(b) => Draft::Bool(*b),
            ReqVal::Num(n) => Draft::Num(number_draft(n)),
            ReqVal::Text(s) => Draft::Text(s),
            _ => panic!("a scalar was supplied"),
        };
        assert_eq!(heap.intern(draft), id);
        let (hit, sizes) = replay_step(ctx, &mut heap, &memo, place, 0);
        assert!(sizes.is_empty());
        assert!(
            matches!(hit, Ok(Stepped::Done(places, Outcome::Val(v))) if places.is_empty() && v == id)
        );
    }
}

#[test]
fn descending_supplied_numbers_preserve_both_endpoints_across_refusals() {
    use crate::eval::outcome::Stepped;
    use crate::math::naturals::Natural;

    let prepared = measured_member(Ty::Elem(Elem::Range(RangeOf::Number)));
    let large = |low| {
        rationals::whole(
            false,
            Natural {
                limbs: vec![low, 0, 0, 0, 1],
            },
        )
    };
    let memo = Memo::new();
    let mut trace = Vec::new();
    let mut grants = usize::MAX;
    loop {
        let mut heap = Heap::new();
        let mut request = Request::new();
        let key = path_push(&mut heap, 0, Seg::Label(0));
        let high = request.add(ReqVal::Num(large(5)));
        let low = request.add(ReqVal::Num(large(3)));
        let range = request.add(ReqVal::Range(high, low));
        request.supply(key, range);
        let ctx = Ctx::new(&prepared, &request);
        assert!(intake(ctx, &heap));
        let place = ctx.root_places(&mut heap)[0];
        heap.cells.shrink_to_fit();
        heap.words.shrink_to_fit();
        let first = heap.cells.len();
        let (attempt, requests) = replay_step(ctx, &mut heap, &memo, place, grants);
        let completed = if grants == usize::MAX {
            assert!(requests.len() > 6);
            trace = requests;
            attempt
        } else {
            assert!(matches!(attempt, Err(Stop::Refused)));
            assert_eq!(requests, trace[..=grants]);
            assert!(heap.cells.len() <= first + 2);
            replay_step(ctx, &mut heap, &memo, place, usize::MAX).0
        };
        let Ok(Stepped::Done(reads, Outcome::Val(id))) = completed else {
            panic!("expected a range of numbers")
        };
        assert!(reads.is_empty());
        assert_eq!(id, first + 2);
        assert!(matches!(heap.cells[id], Cell::Range(a,b) if a == first + 1 && b == first));
        assert_eq!(heap.intern(Draft::Num(number_draft(&large(5)))), first);
        assert_eq!(heap.intern(Draft::Num(number_draft(&large(3)))), first + 1);
        assert_eq!(heap.cells.len(), first + 3);
        grants = if grants == usize::MAX { 0 } else { grants + 1 };
        if grants == trace.len() {
            break;
        }
    }
}

#[test]
fn supplied_lists_reuse_ready_thunks_across_denials_and_preserve_item_order() {
    use crate::eval::outcome::Stepped;

    let memo = Memo::new();
    let prepared = measured_member(Ty::List(Elem::Range(RangeOf::Number)));
    for cursor in [0, 1, 3] {
        let mut trace = Vec::new();
        let mut grants = usize::MAX;
        loop {
            let mut heap = Heap::new();
            let mut request = Request::new();
            let key = path_push(&mut heap, 0, Seg::Label(0));
            let low = request.add(ReqVal::Num(rationals::from_i64(3)));
            let high = request.add(ReqVal::Num(rationals::from_i64(7)));
            let a = request.add(ReqVal::Range(high, low));
            let b = request.add(ReqVal::Range(low, low));
            let c = request.add(ReqVal::Range(low, high));
            let items = request.add(ReqVal::List(vec![a, b, c]));
            request.supply(key, items);
            let ctx = Ctx::new(&prepared, &request);
            assert!(intake(ctx, &heap));
            let place = ctx.root_places(&mut heap)[0];
            heap.cells.shrink_to_fit();
            heap.words.shrink_to_fit();
            let first = heap.cells.len();
            let (attempt, requests) = replay_at(ctx, &mut heap, &memo, place, cursor, grants);
            let completed = if grants == usize::MAX {
                assert!(requests.len() >= 7);
                trace = requests;
                attempt
            } else {
                assert!(matches!(attempt, Err(Stop::Refused)));
                assert_eq!(requests, trace[..=grants]);
                assert!(heap.cells.len() <= first + 6);
                replay_at(ctx, &mut heap, &memo, place, cursor, usize::MAX).0
            };
            let Ok(Stepped::Done(reads, Outcome::Val(id))) = completed else {
                panic!("expected a list of intervals")
            };
            assert!(reads.is_empty());
            assert_eq!(id, first + 6);
            let Cell::List(span) = heap.cells[id] else {
                panic!("expected the list cell")
            };
            assert_eq!(heap.ids_of(span), &[first + 4, first + 5, first + 4]);
            let (lo, hi, wide, narrow) = if cursor == 1 {
                (first, first + 2, first + 3, first + 1)
            } else {
                (first + 1, first, first + 2, first + 3)
            };
            assert!(matches!(heap.cells[wide], Cell::Range(x,y) if (x,y) == (lo,hi)));
            assert!(matches!(heap.cells[narrow], Cell::Range(x,y) if (x,y) == (lo,lo)));
            assert!(matches!(heap.cells[first + 4], Cell::Ready(v) if v == wide));
            assert!(matches!(heap.cells[first + 5], Cell::Ready(v) if v == narrow));
            assert_eq!(heap.cells.len(), first + 7);
            grants = if grants == usize::MAX { 0 } else { grants + 1 };
            if grants == trace.len() {
                break;
            }
        }
    }
}

#[test]
fn supplied_ratios_store_only_the_converted_amount_or_exact_limit_violation() {
    use crate::eval::outcome::Stepped;
    use crate::eval::request::RatioUnit;
    use crate::ir::syntax::Meas;
    use crate::math::naturals::{from_u64, one, power_of_two};

    let prepared = measured_member(Ty::Elem(Elem::Measure(Meas::Ratio)));
    let memo = Memo::new();
    for (unit, input, expected) in [
        (
            RatioUnit::Percent,
            rationals::from_i64(-25),
            Some(rationals::ratio(true, one(), from_u64(4))),
        ),
        (
            RatioUnit::Permille,
            rationals::whole(false, power_of_two(160)),
            Some(rationals::ratio(false, power_of_two(157), from_u64(125))),
        ),
        (
            RatioUnit::Percent,
            rationals::ratio(false, one(), power_of_two(32767)),
            None,
        ),
    ] {
        let mut request = Request::new();
        let value = request.add(ReqVal::Ratio(input, unit));
        let mut initial = Heap::new();
        let path = path_push(&mut initial, 0, Seg::Label(0));
        request.supply(path, value);
        let ctx = Ctx::new(&prepared, &request);
        assert!(intake(ctx, &initial));
        let mut trace = Vec::new();
        let mut grants = usize::MAX;
        loop {
            let mut heap = Heap::new();
            assert_eq!(path_push(&mut heap, 0, Seg::Label(0)), path);
            let place = ctx.root_places(&mut heap)[0];
            heap.cells.shrink_to_fit();
            let first = heap.cells.len();
            let (attempt, requests) = replay_step(ctx, &mut heap, &memo, place, grants);
            let completed = if grants == usize::MAX {
                assert!(!requests.is_empty());
                trace = requests;
                attempt
            } else {
                assert!(matches!(attempt, Err(Stop::Refused)));
                assert_eq!(requests, trace[..=grants]);
                assert!(heap.cells.len() <= first + 2 * usize::from(expected.is_none()));
                replay_step(ctx, &mut heap, &memo, place, usize::MAX).0
            };
            let Ok(Stepped::Done(reads, outcome)) = completed else {
                panic!("expected a converted amount or a final cause")
            };
            assert!(reads.is_empty());
            match (&expected, outcome) {
                (Some(amount), Outcome::Val(id)) => {
                    assert_eq!(id, first);
                    let Cell::Amount(n, Measure::Ratio) = heap.cells[id] else {
                        panic!("expected a ratio")
                    };
                    assert!(matches!(
                        rationals::compare(&heap.rational(n), amount),
                        Order::Equal
                    ));
                }
                (None, Outcome::Violation(id)) => {
                    assert_eq!(id, first + 2);
                    assert_eq!(heap.sources_of(id), &[first + 1]);
                    assert!(matches!(heap.cells[first], Cell::Subject(0, Some(0), _)));
                    assert!(matches!(
                        heap.cells[first+1],
                        Cell::Source(owner, Req::WithinExactLimit(Op::Mul)) if owner == first
                    ));
                }
                _ => panic!("expected the specified conversion outcome"),
            }
            let size = first + 1 + 2 * usize::from(expected.is_none());
            assert_eq!(heap.cells.len(), size);
            let (hit, _) = replay_step(ctx, &mut heap, &memo, place, usize::MAX);
            assert!(
                matches!(hit, Ok(Stepped::Done(_, Outcome::Val(i) | Outcome::Violation(i))) if i + 1 == size)
            );
            assert_eq!(heap.cells.len(), size);
            grants = if grants == usize::MAX { 0 } else { grants + 1 };
            if grants == trace.len() {
                break;
            }
        }
    }
}

#[test]
fn supplied_ratio_ranges_check_each_endpoint_before_ordering_or_reporting() {
    use crate::eval::outcome::Stepped;
    use crate::eval::request::RatioUnit;
    use crate::ir::syntax::Meas;
    use crate::math::naturals::{from_u64, one, power_of_two};

    let prepared = measured_member(Ty::Elem(Elem::Range(RangeOf::Measure(Meas::Ratio))));
    let memo = Memo::new();
    for (left_fails, right_fails) in [(false, false), (true, false), (false, true), (true, true)] {
        let endpoint = |fails, input| {
            if fails {
                rationals::ratio(false, one(), power_of_two(32767))
            } else {
                rationals::from_i64(input)
            }
        };
        let mut request = Request::new();
        let a = request.add(ReqVal::Ratio(endpoint(left_fails, 75), RatioUnit::Percent));
        let b = request.add(ReqVal::Ratio(
            endpoint(right_fails, 250),
            RatioUnit::Permille,
        ));
        let range = request.add(ReqVal::Range(a, b));
        let mut initial = Heap::new();
        let path = path_push(&mut initial, 0, Seg::Label(0));
        request.supply(path, range);
        let ctx = Ctx::new(&prepared, &request);
        assert!(intake(ctx, &initial));
        let mut trace = Vec::new();
        let mut grants = usize::MAX;
        loop {
            let mut heap = Heap::new();
            assert_eq!(path_push(&mut heap, 0, Seg::Label(0)), path);
            let place = ctx.root_places(&mut heap)[0];
            heap.cells.shrink_to_fit();
            let first = heap.cells.len();
            let (attempt, requests) = replay_step(ctx, &mut heap, &memo, place, grants);
            let completed = if grants == usize::MAX {
                assert!(!requests.is_empty());
                trace = requests;
                attempt
            } else {
                assert!(matches!(attempt, Err(Stop::Refused)));
                assert_eq!(requests, trace[..=grants]);
                replay_step(ctx, &mut heap, &memo, place, usize::MAX).0
            };
            let Ok(Stepped::Done(reads, outcome)) = completed else {
                panic!("expected a range or a final cause")
            };
            assert!(reads.is_empty());
            let check = |i: usize, n| {
                let Cell::Amount(number, Measure::Ratio) = heap.cells[i] else {
                    panic!("expected the ratio endpoint")
                };
                assert!(matches!(
                    rationals::compare(
                        &heap.rational(number),
                        &rationals::ratio(false, from_u64(n), from_u64(4))
                    ),
                    Order::Equal
                ));
            };
            if !left_fails {
                check(first, 3);
            }
            if !right_fails {
                check(first + if left_fails { 3 } else { 1 }, 1);
            }
            if left_fails || right_fails {
                let Outcome::Violation(id) = outcome else {
                    panic!("expected a final violation")
                };
                let owner = first + usize::from(!left_fails);
                assert_eq!(id, owner + 2);
                assert_eq!(heap.sources_of(id), &[owner + 1]);
                assert!(
                    matches!(heap.cells[owner+1], Cell::Source(s,Req::WithinExactLimit(Op::Mul)) if s == owner)
                );
                assert_eq!(
                    heap.cells.len(),
                    first + 3 + usize::from(left_fails != right_fails)
                );
            } else {
                let Outcome::Val(id) = outcome else {
                    panic!("expected the ordered ratio endpoints")
                };
                assert!(
                    matches!(heap.cells[id],Cell::Range(lo,hi) if lo == first + 1 && hi == first)
                );
                assert_eq!(heap.cells.len(), first + 3);
            }
            grants = if grants == usize::MAX { 0 } else { grants + 1 };
            if grants == trace.len() {
                break;
            }
        }
    }
}

#[test]
fn supplied_ratio_lists_collect_every_outcome_before_building_ready_items() {
    use crate::eval::outcome::Stepped;
    use crate::eval::request::RatioUnit;
    use crate::ir::syntax::Meas;
    use crate::math::naturals::{from_u64, one, power_of_two};

    let memo = Memo::new();
    for ranges in [false, true] {
        let item = if ranges {
            Elem::Range(RangeOf::Measure(Meas::Ratio))
        } else {
            Elem::Measure(Meas::Ratio)
        };
        let prepared = measured_member(Ty::List(item));
        for (cursor, fails) in [(0, false), (1, false), (0, true), (1, true)] {
            let mut request = Request::new();
            let x = if fails {
                rationals::ratio(false, one(), power_of_two(32767))
            } else {
                rationals::from_i64(75)
            };
            let a = request.add(ReqVal::Ratio(x, RatioUnit::Percent));
            let b = request.add(ReqVal::Ratio(rationals::from_i64(250), RatioUnit::Permille));
            let (left, right) = if ranges {
                (
                    request.add(ReqVal::Range(a, b)),
                    request.add(ReqVal::Range(b, b)),
                )
            } else {
                (a, b)
            };
            let list = request.add(ReqVal::List(vec![left, right, left]));
            let mut initial = Heap::new();
            let key = path_push(&mut initial, 0, Seg::Label(0));
            request.supply(key, list);
            let ctx = Ctx::new(&prepared, &request);
            assert!(intake(ctx, &initial));
            let mut trace = Vec::new();
            let mut grants = usize::MAX;
            loop {
                let mut heap = Heap::new();
                assert_eq!(path_push(&mut heap, 0, Seg::Label(0)), key);
                let place = ctx.root_places(&mut heap)[0];
                heap.cells.shrink_to_fit();
                let first = heap.cells.len();
                let (attempt, requests) = replay_at(ctx, &mut heap, &memo, place, cursor, grants);
                let completed = if grants == usize::MAX {
                    assert!(!requests.is_empty());
                    trace = requests;
                    attempt
                } else {
                    assert!(matches!(attempt, Err(Stop::Refused)));
                    assert_eq!(requests, trace[..=grants]);
                    replay_at(ctx, &mut heap, &memo, place, cursor, usize::MAX).0
                };
                let Ok(Stepped::Done(reads, out)) = completed else {
                    panic!("expected a list or its final violation")
                };
                assert!(reads.is_empty());
                let quarter = first
                    + if cursor == 1 {
                        0
                    } else if fails {
                        3
                    } else {
                        1
                    };
                let Cell::Amount(n, Measure::Ratio) = heap.cells[quarter] else {
                    panic!("the valid item must be read even after a failure")
                };
                assert!(matches!(
                    rationals::compare(
                        &heap.rational(n),
                        &rationals::ratio(false, one(), from_u64(4))
                    ),
                    Order::Equal
                ));
                if fails {
                    let Outcome::Violation(id) = out else {
                        panic!("expected both failures to share a single source")
                    };
                    assert_eq!(heap.sources_of(id), &[id - 1]);
                    assert!(
                        matches!(heap.cells[id-1],Cell::Source(owner,Req::WithinExactLimit(Op::Mul)) if owner == id-2)
                    );
                    assert_eq!(heap.cells.len(), first + 4 + usize::from(ranges));
                } else {
                    let Outcome::Val(id) = out else {
                        panic!("expected a list")
                    };
                    let Cell::List(span) = heap.cells[id] else {
                        panic!("expected the list cell")
                    };
                    assert_eq!(heap.ids_of(span), &[id - 2, id - 1, id - 2]);
                    let Cell::Ready(second) = heap.cells[id - 1] else {
                        panic!("expected a ready item")
                    };
                    if ranges {
                        assert!(
                            matches!(heap.cells[second],Cell::Range(lo,hi) if lo == quarter && hi == quarter)
                        );
                    } else {
                        assert_eq!(second, quarter);
                    }
                    assert_eq!(heap.cells.len(), first + if ranges { 7 } else { 5 });
                }
                grants = if grants == usize::MAX { 0 } else { grants + 1 };
                if grants == trace.len() {
                    break;
                }
            }
        }
    }
}

#[test]
fn supplied_rows_keep_their_ids_across_refusals_and_list_retries() {
    use crate::eval::outcome::Stepped;

    let memo = Memo::new();
    for (ty, definition_id) in [(Elem::Inst(vec![1]), 1), (Elem::Row(0), 0)] {
        let mut b = Builder::new();
        let rows = b.exprs.intern(Node::Given(0, None));
        let root = definition(vec![Member {
            row_arguments: Vec::new(),
            label: 0,
            ty: Ty::List(ty),
            about: 0,
            expr: rows,
        }]);
        let prepared = prepare(
            program(b, vec![root, definition(Vec::new())]),
            empty_annotations(),
        );
        let requests = [
            3, 5, 6, 7, 8, 9, 32, 10, 11, 12, 13, 14, 15, 16, 1, 3, 17, 64,
        ];
        for denied in 0..=requests.len() {
            let mut heap = Heap::new();
            let mut request = Request::new();
            let key = path_push(&mut heap, 0, Seg::Label(0));
            let count = request.add(ReqVal::Rows(3));
            request.supply(key, count);
            let ctx = Ctx::new(&prepared, &request);
            assert!(intake(ctx, &heap));
            let place = ctx.root_places(&mut heap)[0];
            heap.cells.shrink_to_fit();
            let (response, sizes) = replay_step(ctx, &mut heap, &memo, place, denied);
            assert_eq!(sizes, requests[..(denied + 1).min(requests.len())]);
            let resolved = if denied == requests.len() {
                response
            } else {
                assert!(matches!(response, Err(Stop::Refused)));
                assert!(heap.ids.is_empty());
                assert!(heap.cells.len() <= 16);
                replay_step(ctx, &mut heap, &memo, place, usize::MAX).0
            };
            let Ok(Stepped::Done(reads, Outcome::Val(16))) = resolved else {
                panic!("expected the list after three rows")
            };
            assert!(reads.is_empty());
            let Cell::List(span) = heap.cells[16] else {
                panic!("expected the list of supplied rows")
            };
            assert_eq!(heap.ids_of(span), &[7, 11, 15]);
            for i in 0..3 {
                let row = 4 + 4 * i;
                assert!(
                    matches!(heap.cells[row], Cell::PathPush(k, Seg::Position(j)) if k == key && j == i + 1)
                );
                assert!(
                    matches!(heap.cells[row + 1], Cell::Instance(d, k, _) if d == definition_id && k == row)
                );
                assert!(matches!(heap.cells[row + 2], Cell::Inst(r) if r == row + 1));
                assert!(matches!(heap.cells[row + 3], Cell::Ready(v) if v == row + 2));
            }
            let (hit, sizes) = replay_step(ctx, &mut heap, &memo, place, 1);
            assert_eq!(sizes, [3]);
            assert!(matches!(hit, Ok(Stepped::Done(reads, Outcome::Val(16))) if reads.is_empty()));
            assert_eq!(heap.cells.len(), 17);
        }
    }
}

#[test]
fn row_path_waits_for_the_frame_then_reads_the_list_and_its_pending_element() {
    use crate::eval::cells::{make_instance, thunk_pending, thunk_ready, value_inst, value_list};
    use crate::eval::given::row_of;
    use crate::eval::outcome::Entry;
    use crate::eval::paths::SegmentReads;
    use crate::eval::storage::Reservations;

    let mut b = Builder::new();
    let rows = b.exprs.intern(Node::Given(0, None));
    let root = definition(vec![Member {
        row_arguments: Vec::new(),
        label: 0,
        ty: Ty::List(Elem::Row(1)),
        about: 0,
        expr: rows,
    }]);
    let prepared = prepare(
        program(b, vec![root, definition(Vec::new())]),
        empty_annotations(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let mut heap = Heap::new();
    let parent = make_instance(&mut heap, 0, 0, Vec::new());
    let mut memo = Memo::new();
    let mut host = Reservations {
        sizes: Vec::new(),
        grants: 0,
    };
    heap.cells.shrink_to_fit();
    let size = heap.cells.len();
    assert!(matches!(
        row_of(ctx, &mut heap, &memo, parent, 0, 1, &mut host),
        Err(Stop::Refused)
    ));
    assert_eq!(host.sizes, [size + 1]);
    assert_eq!(heap.cells.len(), size);
    host.sizes.clear();
    host.grants = 1;
    let Ok(Err(list)) = row_of(ctx, &mut heap, &memo, parent, 0, 1, &mut host) else {
        panic!("the list member has no result yet");
    };
    assert_eq!(list.expr, rows);
    assert_eq!(host.sizes, [size + 1]);
    host.sizes.clear();
    let key = path_push(&mut heap, 0, Seg::Label(0));
    let first = path_push(&mut heap, key, Seg::Position(1));
    let second = path_push(&mut heap, key, Seg::Position(2));
    let a = make_instance(&mut heap, 1, first, Vec::new());
    let b = make_instance(&mut heap, 1, second, Vec::new());
    let value = value_inst(&mut heap, a);
    let ready = thunk_ready(&mut heap, value);
    let frame = crate::eval::cells::make_frame(&mut heap, parent, None);
    let pending = thunk_pending(&mut heap, rows, frame);
    let items = value_list(&mut heap, vec![ready, pending]);
    memo.push(Entry {
        place: list,
        outcome: Outcome::Val(items),
    });
    assert!(matches!(
        row_of(ctx, &mut heap, &memo, parent, 0, 1, &mut host),
        Ok(Ok((id, SegmentReads::One(place)))) if id == a && same_place(place, list)
    ));
    let Ok(Err(missing)) = row_of(ctx, &mut heap, &memo, parent, 0, 2, &mut host) else {
        panic!("the second row must be forced");
    };
    memo.push(Entry {
        place: missing,
        outcome: Outcome::Val(value_inst(&mut heap, b)),
    });
    assert!(matches!(
        row_of(ctx, &mut heap, &memo, parent, 0, 2, &mut host),
        Ok(Ok((id, SegmentReads::Two(p, q)))) if id == b && same_place(p, list) && same_place(q, missing)
    ));
    assert!(host.sizes.is_empty());
}

#[test]
fn supplied_range_dimensions_check_each_buffer_before_requesting_a_unit_size() {
    use crate::eval::cells::frame_instance;
    use crate::eval::outcome::Stepped;
    use crate::eval::request::ReqFactor;
    use crate::ir::syntax::Meas;

    let prepared = measured_member(Ty::List(Elem::Range(RangeOf::Measure(Meas::Dimension(
        vec![(0, 1)],
    )))));
    let mut request = Request::new();
    let mut heap = Heap::new();
    let key = path_push(&mut heap, 0, Seg::Label(0));
    let mut items = Vec::new();
    for lo in [1, 3] {
        let factor = || ReqFactor {
            path: 0,
            measure: 0,
            unit: 0,
            exponent: 1,
        };
        let lower = request.add(ReqVal::Amount(rationals::from_i64(lo), vec![factor()]));
        let upper = request.add(ReqVal::Amount(rationals::from_i64(lo + 1), vec![factor()]));
        items.push(request.add(ReqVal::Range(lower, upper)));
    }
    let supplied = request.add(ReqVal::List(items));
    request.supply(key, supplied);
    let ctx = Ctx::new(&prepared, &request);
    assert!(intake(ctx, &heap));
    let place = ctx.root_places(&mut heap)[0];
    let memo = Memo::new();
    let mark = heap.cells.len();
    let mut granted = Heap::new();
    assert_eq!(path_push(&mut granted, 0, Seg::Label(0)), key);
    let first = ctx.root_places(&mut granted)[0];
    let (result, sizes) = replay_step(ctx, &mut granted, &memo, first, usize::MAX);
    let Ok(Stepped::Need(size, 0)) = result else {
        panic!("the first endpoint must ask for its size");
    };
    let mut expected = vec![1, 2, 3, 1, 2, 3, 4, 16, 1, 1];
    // Each endpoint collects one factor, derives its measure and merges the coefficient.
    for _ in 0..4 {
        expected.extend([1, 2, 1, 1, 1, 1, 1]);
    }
    // All four endpoints share one root index and one resolved instance.
    expected.extend([16, 1, 1]);
    // One outcome and the instance, three columns, the size places and the member frame.
    expected.extend([1, mark + 1]);
    let stored = expected.len();
    expected.extend([1, 1, 1, 1, mark + 2]);
    assert_eq!(sizes, expected);
    for grants in 0..sizes.len() {
        let mut partial = Heap::new();
        assert_eq!(path_push(&mut partial, 0, Seg::Label(0)), key);
        let root = ctx.root_places(&mut partial)[0];
        let (decision, observed) = replay_step(ctx, &mut partial, &memo, root, grants);
        assert!(matches!(decision, Err(Stop::Refused)));
        assert_eq!(observed, sizes[..=grants]);
        if grants < stored {
            assert_eq!(partial.cells.len(), mark);
        } else {
            assert_eq!(partial.cells.len(), mark + 1);
            assert!(
                matches!(partial.cells[mark], Cell::Inst(i) if i == frame_instance(&partial, root.frame))
            );
        }
    }
    let complete = eval(ctx, &mut heap).unwrap();
    let Some(Outcome::Val(list)) = entry_outcome(&complete, place.frame, place.expr) else {
        panic!("the four amounts determine the list");
    };
    let end = heap.cells.len();
    for cursor in 0..=2 {
        let (answer, requests) = replay_at(ctx, &mut heap, &complete, place, cursor, usize::MAX);
        let Ok(Stepped::Done(reads, Outcome::Val(id))) = answer else {
            panic!("a resumed list must return its value");
        };
        assert_eq!(id, *list);
        assert_eq!(reads.len(), 4);
        assert!(reads.into_iter().all(|p| same_place(p, size)));
        for grants in 0..requests.len() {
            let (denied, prefix) = replay_at(ctx, &mut heap, &complete, place, cursor, grants);
            assert!(matches!(denied, Err(Stop::Refused)));
            assert_eq!(prefix, requests[..=grants]);
            assert_eq!(heap.cells.len(), end);
        }
    }
}

#[test]
fn a_supplied_amount_is_its_number_times_the_sizes() {
    let prepared = measured_member(Ty::Elem(Elem::Measure(crate::ir::syntax::Meas::Dimension(
        vec![(0, 1)],
    ))));
    let mut request = Request::new();
    let mut heap = Heap::new();
    let key = path_push(&mut heap, 0, Seg::Label(0));
    let factor = crate::eval::request::ReqFactor {
        path: 0,
        measure: 0,
        unit: 0,
        exponent: 1,
    };
    let value = request.add(ReqVal::Amount(rationals::from_i64(3), vec![factor]));
    request.supply(key, value);
    let ctx = Ctx::new(&prepared, &request);
    assert!(intake(ctx, &heap));
    let memo = eval(ctx, &mut heap).unwrap();
    let o = outcome_of(ctx, &mut heap, &memo, 0);
    let (q, d) = amount_of(&heap, o);
    assert!(matches!(
        rationals::compare(&q, &rationals::from_i64(300)),
        Order::Equal
    ));
    assert_eq!(d, vec![(0, 1)]);
}

#[test]
fn a_request_for_no_member_is_not_accepted() {
    let prepared = given_program(None);
    let mut heap = Heap::new();
    let mut request = Request::new();
    let key = path_push(&mut heap, 0, Seg::Label(5));
    let value = request.add(ReqVal::Num(rationals::from_i64(1)));
    request.supply(key, value);
    let ctx = Ctx::new(&prepared, &request);
    assert!(!intake(ctx, &heap));
}

/// Two definitions whose lookups have repeated keys: a label twice, two applications of one name
/// (one in a member, one in the size of a unit, one in the body of a list operator), a node that
/// both definitions reach, two tables of one measure, a unit twice in a table, and annotations of
/// one spot twice. Every lookup is the first match of the search it replaces.
#[test]
fn the_tables_give_the_first_match_of_each_search() {
    let mut b = Builder::new();
    let one = b.num(1);
    let two = b.num(2);
    let arg = |expr| Argument { label: 0, expr };
    let first = b.exprs.intern(Node::Apply(1, 7, vec![arg(one)]));
    let second = b.exprs.intern(Node::Apply(1, 7, vec![arg(two)]));
    let shared = b.exprs.intern(Node::Apply(1, 8, vec![arg(one)]));
    let both = b.prim(Op::Add, shared, second);
    let in_body = b.exprs.intern(Node::Apply(1, 9, vec![arg(two)]));
    let items = b.list(&[1, 2]);
    let mapped = b.exprs.intern(Node::Map(items, in_body));
    let in_size = b.exprs.intern(Node::Apply(1, 9, vec![arg(one)]));
    let hundred = b.num(100);
    let three = b.num(3);
    let four = b.num(4);
    let six = b.num(6);
    let five = b.num(5);
    let given = b.exprs.intern(Node::Given(0, None));
    let row = |name, size| crate::ir::program::UnitRow { name, size };
    let def0 = Definition {
        members: vec![
            number_member(0, first),
            number_member(1, both),
            number_member(0, five),
            Member {
                row_arguments: Vec::new(),
                label: 2,
                ty: Ty::List(Elem::Number),
                about: 2,
                expr: mapped,
            },
        ],
        key: Vec::new(),
        tables: vec![
            crate::ir::program::Table {
                measure: 0,
                rows: vec![row(0, hundred), row(1, in_size), row(0, three)],
            },
            crate::ir::program::Table {
                measure: 0,
                rows: vec![row(2, four)],
            },
            crate::ir::program::Table {
                measure: 1,
                rows: vec![row(0, six)],
            },
        ],
    };
    let def1 = definition(vec![
        number_member(0, given),
        number_member(1, both),
        number_member(2, both),
    ]);
    let mut p = program(b, vec![def0, def1]);
    p.measures.push(crate::ir::program::MeasureDecl::Own);
    p.measures.push(crate::ir::program::MeasureDecl::Own);
    let node = |rank| crate::ir::annotations::AnnNode {
        rank,
        layer: 0,
        parts: Vec::new(),
    };
    let member_ann = |definition, label, root| crate::ir::annotations::MemberAnn {
        definition,
        label,
        root,
    };
    let unit_rank = |definition, measure, unit, rank| crate::ir::annotations::UnitRank {
        definition,
        measure,
        unit,
        rank,
    };
    let annotations = Annotations {
        nodes: vec![node(3), node(4)],
        members: vec![
            member_ann(0, 0, 0),
            member_ann(0, 0, 1),
            member_ann(1, 1, 1),
        ],
        sizes: Vec::new(),
        unit_ranks: vec![
            unit_rank(0, 0, 0, 2),
            unit_rank(0, 0, 0, 5),
            unit_rank(0, 1, 0, 1),
        ],
    };
    let prepared = prepare(p, annotations);
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    assert_eq!(ctx.member_index(0, 0), Some(0));
    assert_eq!(ctx.application(0, 7), Some((Some(0), first)));
    assert_eq!(ctx.application(0, 8), Some((Some(1), shared)));
    assert_eq!(ctx.application(0, 9), Some((None, in_size)));
    assert_eq!(ctx.application(1, 8), Some((Some(1), shared)));
    assert_eq!(ctx.application(1, 7), Some((Some(1), second)));
    assert_eq!(ctx.application(1, 9), None);
    assert_eq!(ctx.size_row(0, 0, 0), Some(hundred));
    assert_eq!(ctx.size_row(0, 0, 2), None);
    assert_eq!(ctx.size_row(0, 1, 0), Some(six));
    assert_eq!(ctx.member_rank(0, 0), 3);
    assert_eq!(ctx.unit_rank(0, 0, 0), 2);
}

/// The value of a key is that of its first entry, as a search of the entries in order finds it,
/// and intake reads every key once.
#[test]
fn the_first_entry_of_a_key_is_its_value() {
    let mut request = Request::new();
    let keys = [5, 3, 5, 0, 3, 9, 0];
    let mut i = 0;
    while i < keys.len() {
        let v = request.add(ReqVal::Num(rationals::from_i64(i as i64)));
        request.supply(keys[i], v);
        i += 1;
    }
    let mut key = 0;
    while key < 12 {
        let mut found = None;
        let mut j = 0;
        while found.is_none() && j < request.entries.len() {
            if request.entries[j].0 == key {
                found = Some(j);
            }
            j += 1;
        }
        assert_eq!(request.first_entry(key), found);
        assert_eq!(request.lookup(key), found.map(|j| request.entries[j].1));
        key += 1;
    }
}

/// A key given twice is accepted once: the second entry is not read, though its value is not one
/// the member takes.
#[test]
fn a_key_given_twice_has_its_first_value() {
    let prepared = given_program(None);
    let mut heap = Heap::new();
    let mut request = Request::new();
    let key = path_push(&mut heap, 0, Seg::Label(0));
    let value = request.add(ReqVal::Num(rationals::from_i64(1)));
    let rows = request.add(ReqVal::Rows(1000));
    request.supply(key, value);
    request.supply(key, rows);
    let ctx = Ctx::new(&prepared, &request);
    assert!(intake(ctx, &heap));
    let memo = eval(ctx, &mut heap).unwrap();
    assert!(is_number(&heap, &memo.entries[0].outcome, 1));
}

/// A request for more rows than a step can index stops the run at the step that reads them
/// (`Request::tree_room`): the heap has the root instance and its frame, and no cell of the rows.
#[test]
fn more_rows_than_a_step_can_index_stop_the_run() {
    let mut b = Builder::new();
    let rows = b.exprs.intern(Node::Given(0, None));
    let root = definition(vec![Member {
        row_arguments: Vec::new(),
        label: 0,
        ty: Ty::List(Elem::Row(1)),
        about: 0,
        expr: rows,
    }]);
    let prepared = prepare(
        program(b, vec![root, definition(Vec::new())]),
        empty_annotations(),
    );
    let mut heap = Heap::new();
    let mut request = Request::new();
    let key = path_push(&mut heap, 0, Seg::Label(0));
    let value = request.add(ReqVal::Rows(usize::MAX / 64 + 1));
    request.supply(key, value);
    let ctx = Ctx::new(&prepared, &request);
    assert!(matches!(eval(ctx, &mut heap), Err(Stop::Index)));
    assert!(matches!(sweep(ctx, &mut heap), Err(Stop::Index)));
    assert!(matches!(total(ctx, &mut heap), Err(Stop::Index)));
    assert_eq!(heap.cells.len(), 4);
    assert!(matches!(heap.cells[2], Cell::Instance(..)));
    assert!(matches!(heap.cells[3], Cell::FrameRoot(..)));
}

/// The entry of a place in a memo, with the place of the expression in the frame given.
fn entry_outcome(memo: &Memo, frame: usize, expr: usize) -> Option<&Outcome> {
    memo.index_of(Place { frame, expr })
        .map(|i| &memo.entries[i].outcome)
}

#[test]
fn total_gives_the_branches_and_elements_that_evaluation_does_not_read() {
    let mut b = Builder::new();
    let default = b.num(1);
    let no = b.exprs.intern(Node::Boolean(false));
    let seven = b.num(7);
    let eight = b.num(8);
    let quotient = b.prim(Op::Add, seven, eight);
    let branches = vec![Branch {
        condition: no,
        value: quotient,
    }];
    let choose = b
        .exprs
        .intern(Node::Choose(default, branches, Ty::Elem(Elem::Number)));
    let items = b.list(&[3, 4, 5]);
    let l = b.name(1);
    let element = b.binder(0);
    let three = b.num(3);
    let is_three = b.prim(Op::Is, element, three);
    let find = b.exprs.intern(Node::Find(l, is_three));
    let members = vec![
        number_member(0, choose),
        Member {
            row_arguments: Vec::new(),
            label: 1,
            ty: Ty::List(Elem::Number),
            about: 1,
            expr: items,
        },
        number_member(2, find),
    ];
    let prepared = prepare(program(b, vec![definition(members)]), empty_annotations());
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let mut heap = Heap::new();
    let by_sweep = sweep(ctx, &mut heap).unwrap();
    let by_total = total(ctx, &mut heap).unwrap();
    let checked = crate::eval::storage::Reservations::check_prefixes(|host| {
        let mut replay = Heap::new();
        sweep(ctx, &mut replay)?;
        crate::eval::try_total(ctx, &mut replay, host)
    });
    assert_eq!(checked.entries.len(), by_total.entries.len());
    for (actual, expected) in checked.entries.iter().zip(&by_total.entries) {
        assert!(same_place(actual.place, expected.place));
        match (actual.outcome, expected.outcome) {
            (Outcome::Val(a), Outcome::Val(b)) | (Outcome::Violation(a), Outcome::Violation(b)) => {
                assert_eq!(a, b)
            }
            _ => panic!("a checked total visit changed the outcome kind"),
        }
    }
    let places = ctx.root_places(&mut heap);
    let frame = places[0].frame;
    // the branch that `choose` does not take: no entry in the sweep, its value in the total
    assert!(entry_outcome(&by_sweep, frame, quotient).is_none());
    let o = entry_outcome(&by_total, frame, quotient).expect("an entry in the total");
    assert!(is_number(&heap, o, 15));
    // the condition of the third element, which `find` does not read
    let mut found_conditions = 0;
    let mut i = 0;
    while i < by_total.entries.len() {
        if by_total.entries[i].place.expr == is_three {
            found_conditions += 1;
        }
        i += 1;
    }
    assert_eq!(found_conditions, 3);
    let mut swept_conditions = 0;
    let mut i = 0;
    while i < by_sweep.entries.len() {
        if by_sweep.entries[i].place.expr == is_three {
            swept_conditions += 1;
        }
        i += 1;
    }
    assert_eq!(swept_conditions, 1);
    // explain answers for the branch that evaluation does not take
    let branch = Place {
        frame,
        expr: quotient,
    };
    let by_explain = explain(ctx, &mut heap, &by_total, branch).unwrap();
    let mut explained = false;
    let mut i = 0;
    while i < by_explain.len() {
        explained = explained || same_place(by_explain[i].place, branch);
        i += 1;
    }
    assert!(explained);
    assert!(by_total.entries.len() > by_sweep.entries.len());
}

/// A table: the root member 0 is a list of instances of the definition 1 whose key is its member 0,
/// of the type `key_ty`, one for each expression of `keys` given as the argument (the application
/// of the row `i` has the name `i`); the root member 1 indexes it.
fn indexed(b: Builder, keys: &[usize], key_ty: Ty, key_part: KeyPart) -> Program {
    let mut b = b;
    let mut applies = Vec::new();
    let mut i = 0;
    while i < keys.len() {
        let args = vec![Argument {
            label: 0,
            expr: keys[i],
        }];
        applies.push(b.exprs.intern(Node::Apply(1, i, args)));
        i += 1;
    }
    let rows = b.exprs.intern(Node::List(applies, Elem::Inst(vec![1])));
    let name = b.name(0);
    let index = b.exprs.intern(Node::Index(name));
    let given = b.exprs.intern(Node::Given(0, None));
    let root = definition(vec![
        Member {
            row_arguments: Vec::new(),
            label: 0,
            ty: Ty::List(Elem::Inst(vec![1])),
            about: 0,
            expr: rows,
        },
        Member {
            row_arguments: Vec::new(),
            label: 1,
            ty: Ty::Keyed(vec![1], vec![key_part]),
            about: 1,
            expr: index,
        },
    ]);
    let row = Definition {
        members: vec![Member {
            row_arguments: Vec::new(),
            label: 0,
            ty: key_ty,
            about: 0,
            expr: given,
        }],
        key: vec![0],
        tables: Vec::new(),
    };
    program(b, vec![root, row])
}

#[test]
fn keyed_steps_replay_reads_and_stop_at_each_refused_allocation() {
    use crate::eval::outcome::Stepped;
    use crate::eval::steps::step;

    for keys in [[1, 2, 3, 4], [1, 2, 1, 2]] {
        let mut b = Builder::new();
        let list = b.name(0);
        let unique = b.exprs.intern(Node::Unique(list));
        let operands = keys.map(|n| b.num(n));
        let mut program = indexed(
            b,
            &operands,
            Ty::Elem(Elem::Number),
            KeyPart::Plain(Part::Number),
        );
        program.definitions[0].members.push(Member {
            row_arguments: Vec::new(),
            label: 2,
            ty: Ty::Elem(Elem::Boolean),
            about: 2,
            expr: unique,
        });
        let prepared = prepare(program, empty_annotations());
        let request = Request::new();
        let ctx = Ctx::new(&prepared, &request);
        let (mut heap, memo) = run(ctx);
        let roots = ctx.root_places(&mut heap);
        for root in [roots[1], roots[2]] {
            let Stepped::Done(expected, answer) = step(ctx, &mut heap, &memo, root, 0) else {
                panic!("BUG: the memo has every row and key")
            };
            let (done, requests) = replay_step(ctx, &mut heap, &memo, root, usize::MAX);
            let Ok(Stepped::Done(reads, outcome)) = done else {
                panic!("BUG: a granted keyed step must complete")
            };
            assert_eq!(reads.len(), expected.len());
            assert!(reads.iter().zip(expected).all(|(p, q)| same_place(*p, q)));
            match (answer, outcome) {
                (Outcome::Val(a), Outcome::Val(b))
                | (Outcome::Violation(a), Outcome::Violation(b)) => assert_eq!(a, b),
                _ => panic!("BUG: keyed evaluation changed the outcome"),
            }
            assert!(!requests.is_empty());
            for grants in 0..requests.len() {
                let (denied, prefix) = replay_step(ctx, &mut heap, &memo, root, grants);
                assert!(matches!(denied, Err(Stop::Refused)));
                assert_eq!(prefix, requests[..=grants]);
            }
        }
    }
}

#[test]
fn lookup_retries_keep_range_boundaries_and_the_original_missed_key() {
    use crate::eval::outcome::Stepped;
    use crate::math::naturals::Natural;

    let mut b = Builder::new();
    let zero = b.num(0);
    let [border, end] = [1, 2].map(|hi| {
        b.exprs.intern(Node::Number(rationals::whole(
            false,
            Natural {
                limbs: vec![0, 0, 0, 0, hi],
            },
        )))
    });
    let ranges = [
        b.exprs.intern(Node::Range(zero, border)),
        b.exprs.intern(Node::Range(border, end)),
    ];
    let table = b.name(1);
    let mut program = indexed(
        b,
        &ranges,
        Ty::Elem(Elem::Range(RangeOf::Number)),
        KeyPart::Range(Part::Number),
    );
    for (label, key) in [(2, border), (3, end)] {
        let expr = program.exprs.intern(Node::Lookup(table, vec![key]));
        program.definitions[0].members.push(Member {
            row_arguments: Vec::new(),
            label,
            ty: Ty::Elem(Elem::Inst(vec![1])),
            about: label,
            expr,
        });
    }
    let prepared = prepare(program, empty_annotations());
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let (mut heap, memo) = run(ctx);
    let roots = ctx.root_places(&mut heap);
    let Outcome::Val(index) = *outcome_of(ctx, &mut heap, &memo, 1) else {
        panic!("BUG: adjacent bands must produce an index");
    };
    let Cell::Keyed(rows, _) = heap.cells[index] else {
        panic!("BUG: expected a keyed table");
    };
    let selected = heap.rows_of(rows)[1].instance;
    for (root, key) in [(roots[2], border), (roots[3], end)] {
        let (done, requests) = replay_step(ctx, &mut heap, &memo, root, usize::MAX);
        let Ok(Stepped::Done(reads, outcome)) = done else {
            panic!("BUG: both lookup arguments are available");
        };
        assert_eq!(
            reads.iter().map(|p| p.expr).collect::<Vec<_>>(),
            [table, key]
        );
        assert!(reads.iter().all(|p| p.frame == root.frame));
        match outcome {
            Outcome::Val(v) => {
                assert_eq!(key, border);
                assert!(matches!(heap.cells[v], Cell::Inst(i) if i == selected));
            }
            Outcome::Violation(v) => {
                assert_eq!(key, end);
                let sources = heap.sources_of(v);
                assert_eq!(sources.len(), 1);
                let Cell::Source(_, Req::Match(args)) = heap.cells[sources[0]] else {
                    panic!("BUG: the exclusive upper endpoint must miss");
                };
                let Some(Outcome::Val(id)) = entry_outcome(&memo, root.frame, key) else {
                    panic!("BUG: expected a numeric key");
                };
                assert_eq!(heap.ids_of(args), [*id]);
            }
        }
        // The binary search visits the second band, then checks both endpoints.
        // Each comparison reads two fractions and forms two cross-products.
        let comparison = [5, 1, 5, 1, 6, 5, 6, 5];
        let mut expected = vec![2, 1, 2, 2];
        expected.extend(comparison.repeat(3));
        assert_eq!(requests, expected);
        for grants in 0..requests.len() {
            let (denied, prefix) = replay_step(ctx, &mut heap, &memo, root, grants);
            assert!(matches!(denied, Err(Stop::Refused)));
            assert_eq!(prefix, requests[..=grants]);
        }
    }
}

/// The keys of the sources of a violation, in order: each source is `keysDistinct`.
fn conflicting_keys(heap: &Heap, o: &Outcome) -> Vec<Vec<usize>> {
    match o {
        Outcome::Violation(v) => heap
            .sources_of(*v)
            .iter()
            .map(|s| match &heap.cells[*s] {
                Cell::Source(_, Req::KeysDistinct(k)) => heap.ids_of(*k).to_vec(),
                _ => panic!("a source of `keysDistinct`"),
            })
            .collect(),
        Outcome::Val(_) => panic!("a violation"),
    }
}

/// The id of a number in the heap.
fn number_id(heap: &mut Heap, n: i64) -> usize {
    heap.intern(Draft::Num(number_draft(&rationals::from_i64(n))))
}

#[test]
fn an_index_with_duplicate_keys_has_a_source_for_each_conflicting_key() {
    let mut b = Builder::new();
    let keys = [1, 2, 1, 3, 2].map(|n| b.num(n));
    let p = indexed(
        b,
        &keys,
        Ty::Elem(Elem::Number),
        KeyPart::Plain(Part::Number),
    );
    let prepared = prepare(p, empty_annotations());
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let (mut heap, memo) = run(ctx);
    let o = outcome_of(ctx, &mut heap, &memo, 1);
    let found = conflicting_keys(&heap, o);
    let one = number_id(&mut heap, 1);
    let two = number_id(&mut heap, 2);
    // the rows 0, 1, 2 and 4 conflict; the two rows of each key give one source
    assert_eq!(found, vec![vec![one], vec![two]]);
}

#[test]
fn an_index_with_overlapping_ranges_has_a_source_for_each_overlapping_range() {
    let mut b = Builder::new();
    let ends = [(11, 12), (5, 6), (10, 11), (0, 10), (1, 2)];
    let keys = ends.map(|(lo, hi)| {
        let lo = b.num(lo);
        let hi = b.num(hi);
        b.exprs.intern(Node::Range(lo, hi))
    });
    let p = indexed(
        b,
        &keys,
        Ty::Elem(Elem::Range(RangeOf::Number)),
        KeyPart::Range(Part::Number),
    );
    let prepared = prepare(p, empty_annotations());
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let (mut heap, memo) = run(ctx);
    let o = outcome_of(ctx, &mut heap, &memo, 1);
    let found = conflicting_keys(&heap, o);
    let range = |heap: &mut Heap, lo: i64, hi: i64| {
        let lo = number_id(heap, lo);
        let hi = number_id(heap, hi);
        heap.intern(Draft::Range(lo, hi))
    };
    let middle = range(&mut heap, 5, 6);
    let wide = range(&mut heap, 0, 10);
    let early = range(&mut heap, 1, 2);
    // `wide` overlaps `middle` and `early`; the ranges 11 to 12 and 10 to 11 touch the others
    // only at an end, which a range does not contain
    assert_eq!(found, vec![vec![middle], vec![wide], vec![early]]);
}

#[test]
fn an_index_whose_keys_all_conflict_over_many_rows_plans_and_runs() {
    let n = 20000;
    let mut b = Builder::new();
    let one = b.num(1);
    let keys = vec![one; n];
    let p = indexed(
        b,
        &keys,
        Ty::Elem(Elem::Number),
        KeyPart::Plain(Part::Number),
    );
    // the evidence: the argument and the application of each row, the list, the name, the index,
    // and the `given` of the key
    let node = |rank: usize, parts: Vec<usize>| AnnNode {
        rank,
        layer: 0,
        parts,
    };
    let mut nodes = Vec::new();
    let mut applies = Vec::new();
    let mut i = 0;
    while i < n {
        nodes.push(node(0, Vec::new()));
        nodes.push(node(1, vec![nodes.len() - 1]));
        applies.push(nodes.len() - 1);
        i += 1;
    }
    nodes.push(node(2, applies));
    let list = nodes.len() - 1;
    nodes.push(node(3, Vec::new()));
    nodes.push(node(4, vec![nodes.len() - 1]));
    let index = nodes.len() - 1;
    nodes.push(node(1, Vec::new()));
    let given = nodes.len() - 1;
    let annotations = Annotations {
        nodes,
        members: vec![
            MemberAnn {
                definition: 0,
                label: 0,
                root: list,
            },
            MemberAnn {
                definition: 0,
                label: 1,
                root: index,
            },
            MemberAnn {
                definition: 1,
                label: 0,
                root: given,
            },
        ],
        sizes: Vec::new(),
        unit_ranks: Vec::new(),
    };
    match plan(&p, &annotations).expect("BUG: the machine has room for the program") {
        Ok(()) => {}
        Err(found) => panic!("not planned: {} reports", found.len()),
    }
    // the tables of the context are not checked against the searches they replace, which take
    // time cubic in the number of rows
    let prepared =
        Prepared::new(p, annotations).expect("BUG: the machine has room for the program");
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let (mut heap, memo) = run(ctx);
    let o = outcome_of(ctx, &mut heap, &memo, 1);
    let found = conflicting_keys(&heap, o);
    let one = number_id(&mut heap, 1);
    assert_eq!(found, vec![vec![one]]);
}

#[test]
fn explanation_reserves_only_reached_entries_and_refuses_each_output_buffer_in_order() {
    use crate::eval::storage::Reservations;

    let mut b = Builder::new();
    let unit_price = b.num(8);
    let price = b.name(0);
    let twice = b.prim(Op::Add, price, price);
    let shipping = b.num(3);
    let total_due = b.prim(Op::Add, twice, shipping);
    let unrelated = b.num(100);
    let prepared = prepare(
        program(
            b,
            vec![definition(vec![
                number_member(0, unit_price),
                number_member(1, unrelated),
                number_member(2, total_due),
            ])],
        ),
        empty_annotations(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    let (mut heap, memo) = run(ctx);
    let roots = ctx.root_places(&mut heap);
    let singleton = [16, 1, 1, 1, 1];
    // total_due retains two reads, then grows the visited memo to two and
    // three entries before both dependencies are on the stack together.
    let invoice = [
        16, 1, 1, 2, 2, 3, 2, 1, 1, 2, 2, 2, 4, 3, 3, 1, 5, 4, 4, 5, 5,
    ];
    for (root, walk, output) in [
        (roots[0], &singleton[..], &[1, 1][..]),
        (roots[2], &invoice[..], &[5, 5, 5][..]),
    ] {
        let sizes = [walk, output].concat();
        for grants in 0..=sizes.len() {
            let mut host = Reservations {
                sizes: vec![],
                grants,
            };
            let result = crate::eval::try_explain(ctx, &mut heap, &memo, root, &mut host);
            assert_eq!(host.sizes, sizes[..(grants + 1).min(sizes.len())]);
            if grants < sizes.len() {
                assert!(matches!(result, Err(Stop::Refused)));
                continue;
            }
            let trace = result.unwrap();
            assert_eq!(trace.len(), output[0]);
            assert!(same_place(trace.last().unwrap().place, root));
            assert!(trace.iter().all(|e| !same_place(e.place, roots[1])));
            if same_place(root, roots[2]) {
                let double = trace.iter().find(|e| e.place.expr == twice).unwrap();
                assert_eq!(double.reads.len(), 2);
                assert!(same_place(double.reads[0], double.reads[1]));
                assert_eq!(double.reads[0].expr, price);
                assert!(is_number(&heap, &trace.last().unwrap().outcome, 19));
            }
        }
    }
}

#[test]
fn supplied_row_arguments_replay_every_allocation_and_keep_distinct_paths() {
    use crate::eval::cells::{frame_instance, instance_argument, instance_path};
    use crate::eval::given::{supplied_member, try_supplied_rows};
    let mut b = Builder::new();
    let rate = b.exprs.intern(Node::Given(0, None));
    let owner = b.num(7);
    let list = b.exprs.intern(Node::Given(2, None));
    let rows = Member {
        label: 2,
        about: 2,
        ty: Ty::List(Elem::Row(0)),
        expr: list,
        row_arguments: vec![(0, 1)],
    };
    let prepared = prepare(
        program(
            b,
            vec![definition(vec![
                number_member(0, rate),
                number_member(1, owner),
                rows,
            ])],
        ),
        empty_annotations(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&prepared, &request);
    crate::eval::storage::Reservations::check_prefixes(|host| {
        let mut heap = Heap::new();
        let places = ctx.root_places(&mut heap);
        let supplied = supplied_member(ctx, &heap, places[2].frame, 2);
        let value = try_supplied_rows(ctx, &mut heap, supplied, 2, host)?;
        let Cell::List(span) = heap.cells[value] else {
            panic!("expected a row list")
        };
        let children = heap
            .ids_of(span)
            .iter()
            .map(|&id| {
                let Cell::Ready(v) = heap.cells[id] else {
                    panic!("expected a ready row")
                };
                let Cell::Inst(row) = heap.cells[v] else {
                    panic!("expected a row instance")
                };
                let arg = instance_argument(&heap, row, 0).unwrap();
                let Cell::Pending(e, f) = heap.cells[arg] else {
                    panic!("expected a lazy argument")
                };
                assert_eq!(e, owner);
                assert_eq!(
                    frame_instance(&heap, f),
                    frame_instance(&heap, places[2].frame)
                );
                assert_eq!(f, places[1].frame);
                (instance_path(&heap, row), arg)
            })
            .collect::<Vec<_>>();
        assert_eq!(children.len(), 2);
        assert_ne!(children[0].0, children[1].0);
        assert_eq!(children[0].1, children[1].1);
        Ok(())
    });
}
