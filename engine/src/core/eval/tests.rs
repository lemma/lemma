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

fn requirement_of(heap: &Heap, o: &Outcome) -> Requirement {
    match o {
        Outcome::Violation(v) => {
            let sources = heap.sources_of(*v);
            assert_eq!(sources.len(), 1);
            match &heap.cells[sources[0]] {
                Cell::Source(_, Req::Present) => Requirement::Present,
                Cell::Source(_, Req::DivisorNotZero) => Requirement::DivisorNotZero,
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

fn given_program(fallback: Option<i64>) -> Prepared {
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
        label,
        ty: Ty::Elem(Elem::Boolean),
        about: label,
        expr,
    };
    let members = vec![
        Member {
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
    let prepared = prepare(p, annotations);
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
            label: 0,
            ty: Ty::List(Elem::Inst(vec![1])),
            about: 0,
            expr: rows,
        },
        Member {
            label: 1,
            ty: Ty::Keyed(vec![1], vec![key_part]),
            about: 1,
            expr: index,
        },
    ]);
    let row = Definition {
        members: vec![Member {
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
