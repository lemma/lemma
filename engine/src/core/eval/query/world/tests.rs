//! The world against the rules of `QueryWorld.lean`.
//!
//! On programs where every place has finitely many outcomes and none has a `present` source, the
//! world is the least fixpoint of `MayOut.step` (the concrete `step` over every memo of outcomes the
//! places it reads may have), `MayRead'.step` and the rules of `ElemFrom` that apply without a
//! `present` source (`list`, `pass`, `member`, `head`, `tail`, `found`, `fallback`). `brute` runs that
//! fixpoint directly and the records of the world are compared with it, place by place.
//!
//! Programs with `Top` places, possible rows and the global reads are checked against what the rules
//! give by hand.

use super::{Kind, Reached, World};
use crate::eval::cells::{
    element, frame_instance, instance_argument, instance_definition, instance_of_value,
    instance_path, list_len, make_frame, make_instance, member_place, path_of_prefix, path_push,
    value_inst,
};
use crate::eval::context::{Ctx, Prepared};
use crate::eval::heap::{Cell, Heap, Seg};
use crate::eval::outcome::{Entry, Memo, Outcome, Place, Stepped};
use crate::eval::query::astep::row_path;
use crate::eval::query::graph::{leads_to, mark_units, nameable_units, site_edges};
use crate::eval::query::table::{Halt, IdSet, Rep};
use crate::eval::query::world::flows;
use crate::eval::reads::element_place;
use crate::eval::request::{ReqFactor, ReqVal, Request};
use crate::eval::steps::step;
use crate::eval::table::KeyTable;
use crate::ir::annotations::{AnnNode, Annotations, MemberAnn, UnitRank};
use crate::ir::program::{
    Argument, Branch, Definition, Exprs, MeasureDecl, Member, Node, Program, Table, UnitRow,
};
use crate::ir::syntax::{Elem, Meas, Op, Ty};
use crate::math::rationals;

fn num_ty() -> Ty {
    Ty::Elem(Elem::Number)
}

fn amount_ty() -> Ty {
    Ty::Elem(Elem::Measure(Meas::Dimension(vec![(0, 1)])))
}

fn member(label: usize, ty: Ty, expr: usize) -> Member {
    Member {
        row_arguments: Vec::new(),
        label,
        ty,
        about: label,
        expr,
    }
}

fn def(members: Vec<Member>) -> Definition {
    Definition {
        members,
        key: Vec::new(),
        tables: Vec::new(),
    }
}

/// A definition with a table of the measure `0` whose unit `0` has the size `size`.
fn unit_def(members: Vec<Member>, size: usize) -> Definition {
    Definition {
        members,
        key: Vec::new(),
        tables: vec![Table {
            measure: 0,
            rows: vec![UnitRow { name: 0, size }],
        }],
    }
}

fn no_annotations() -> Annotations {
    Annotations {
        nodes: Vec::new(),
        members: Vec::new(),
        sizes: Vec::new(),
        unit_ranks: Vec::new(),
    }
}

/// The member `(d, l)` ranks above the unit `0` of the measure `0` of `ud`.
fn ranked(d: usize, l: usize, ud: usize) -> Annotations {
    Annotations {
        nodes: vec![AnnNode {
            rank: 5,
            layer: 0,
            parts: Vec::new(),
        }],
        members: vec![MemberAnn {
            definition: d,
            label: l,
            root: 0,
        }],
        sizes: Vec::new(),
        unit_ranks: vec![UnitRank {
            definition: ud,
            measure: 0,
            unit: 0,
            rank: 1,
        }],
    }
}

fn prepared(exprs: Exprs, definitions: Vec<Definition>, annotations: Annotations) -> Prepared {
    Prepared::new(
        Program {
            exprs,
            definitions,
            measures: vec![MeasureDecl::Own],
            root: 0,
        },
        annotations,
    )
    .expect("BUG: the machine has room for the program")
}

fn num(e: &mut Exprs, n: i64) -> usize {
    e.intern(Node::Number(rationals::from_i64(n)))
}

fn key(heap: &mut Heap, segs: &[Seg]) -> usize {
    path_of_prefix(heap, segs, segs.len())
}

// ---------------------------------------------------------------------------------------------
// The brute force

/// The fixpoint of the rules without a `present` source, over the places met.
struct Brute {
    places: Vec<Place>,
    index: KeyTable,
    outs: Vec<Vec<Outcome>>,
    reads: Vec<Vec<usize>>,
    elems: Vec<Vec<usize>>,
}

fn same_outcome(a: Outcome, b: Outcome) -> bool {
    match (a, b) {
        (Outcome::Val(x), Outcome::Val(y)) => x == y,
        (Outcome::Violation(x), Outcome::Violation(y)) => x == y,
        _ => false,
    }
}

impl Brute {
    fn id(&mut self, p: Place) -> usize {
        match self.index.get((p.frame, p.expr, 0)) {
            Some(i) => i,
            None => {
                let i = self.places.len();
                self.index.insert((p.frame, p.expr, 0), i);
                self.places.push(p);
                self.outs.push(Vec::new());
                self.reads.push(Vec::new());
                self.elems.push(Vec::new());
                i
            }
        }
    }

    fn add_out(&mut self, i: usize, o: Outcome) -> bool {
        if self.outs[i].iter().any(|x| same_outcome(*x, o)) {
            return false;
        }
        self.outs[i].push(o);
        true
    }

    fn add_read(&mut self, i: usize, j: usize) -> bool {
        if self.reads[i].contains(&j) {
            return false;
        }
        self.reads[i].push(j);
        true
    }

    fn add_elem(&mut self, i: usize, t: usize) -> bool {
        if self.elems[i].contains(&t) {
            return false;
        }
        self.elems[i].push(t);
        true
    }

    fn add_elems_of(&mut self, i: usize, j: usize) -> bool {
        let ts = self.elems[j].clone();
        let mut changed = false;
        for t in ts {
            changed |= self.add_elem(i, t);
        }
        changed
    }

    /// `MayOut.step` and `MayRead'.step`: the concrete step over every memo of outcomes.
    fn search(&mut self, ctx: Ctx, heap: &mut Heap, i: usize) -> bool {
        let p = self.places[i];
        let mut changed = false;
        let mut memo = Memo::new();
        let mut stack: Vec<(Place, Vec<Outcome>, usize)> = Vec::new();
        loop {
            let leaf = match step(ctx, heap, &memo, p, 0) {
                Stepped::Done(reads, o) => {
                    changed |= self.add_out(i, o);
                    for r in reads {
                        let j = self.id(r);
                        changed |= self.add_read(i, j);
                    }
                    true
                }
                Stepped::Need(q, _) => {
                    let n = self.places.len();
                    let j = self.id(q);
                    changed |= j == n;
                    let os = self.outs[j].clone();
                    if os.is_empty() {
                        true
                    } else {
                        memo.push(Entry {
                            place: q,
                            outcome: os[0],
                        });
                        stack.push((q, os, 0));
                        false
                    }
                }
            };
            if leaf {
                loop {
                    let Some(top) = stack.last_mut() else {
                        return changed;
                    };
                    memo.pop();
                    if top.2 + 1 < top.1.len() {
                        top.2 += 1;
                        memo.push(Entry {
                            place: top.0,
                            outcome: top.1[top.2],
                        });
                        break;
                    }
                    stack.pop();
                }
            }
        }
    }

    fn has_bool(&self, heap: &Heap, j: usize, b: bool) -> bool {
        self.outs[j].iter().any(|o| match o {
            Outcome::Val(x) => matches!(heap.cells[*x], Cell::Bool(y) if y == b),
            _ => false,
        })
    }

    /// The rules of `ElemFrom` without a `present` source.
    fn elem_rules(&mut self, ctx: Ctx, heap: &mut Heap, i: usize) -> bool {
        let p = self.places[i];
        let mut changed = false;
        // list
        for o in self.outs[i].clone() {
            if let Outcome::Val(v) = o {
                if let Some(n) = list_len(heap, v) {
                    for k in 0..n {
                        let t = element(heap, v, k);
                        changed |= self.add_elem(i, t);
                    }
                }
            }
        }
        // pass
        for j in self.reads[i].clone() {
            if flows(ctx, heap, p, self.places[j]) {
                changed |= self.add_elems_of(i, j);
            }
        }
        let pending = |heap: &Heap, t: usize| match heap.cells[t] {
            Cell::Pending(e, f) => Some(Place { frame: f, expr: e }),
            _ => None,
        };
        match &ctx.program.exprs.nodes[p.expr] {
            Node::Project(e, l, _, _) => {
                let op = self.id(Place {
                    frame: p.frame,
                    expr: *e,
                });
                for o in self.outs[op].clone() {
                    if let Outcome::Val(v) = o {
                        if let Some(j) = instance_of_value(heap, v) {
                            let d = crate::eval::cells::instance_definition(heap, j);
                            let m = ctx.member(d, *l).unwrap();
                            let mp = member_place(heap, j, *l, m.expr);
                            let k = self.id(mp);
                            if self.reads[i].contains(&k) {
                                changed |= self.add_elems_of(i, k);
                            }
                        }
                    }
                }
            }
            Node::First(l) | Node::Last(l) => {
                let first = matches!(ctx.program.exprs.nodes[p.expr], Node::First(_));
                let lj = self.id(Place {
                    frame: p.frame,
                    expr: *l,
                });
                for o in self.outs[lj].clone() {
                    if let Outcome::Val(v) = o {
                        let n = list_len(heap, v).unwrap();
                        if n > 0 {
                            let t = element(heap, v, if first { 0 } else { n - 1 });
                            if let Some(q) = pending(heap, t) {
                                let k = self.id(q);
                                if !self.outs[k].is_empty() {
                                    changed |= self.add_elems_of(i, k);
                                }
                            }
                        }
                    }
                }
            }
            Node::Find(l, c) => {
                let lj = self.id(Place {
                    frame: p.frame,
                    expr: *l,
                });
                for o in self.outs[lj].clone() {
                    if let Outcome::Val(v) = o {
                        let n = list_len(heap, v).unwrap();
                        let mut earlier_false = true;
                        for k in 0..n {
                            if !earlier_false {
                                break;
                            }
                            let t = element(heap, v, k);
                            let cp = element_place(heap, p.expr, p.frame, t, k + 1, *c);
                            let cj = self.id(cp);
                            if self.has_bool(heap, cj, true) {
                                if let Some(q) = pending(heap, t) {
                                    let qj = self.id(q);
                                    if !self.outs[qj].is_empty() {
                                        changed |= self.add_elems_of(i, qj);
                                    }
                                }
                            }
                            earlier_false = self.has_bool(heap, cj, false);
                        }
                    }
                }
            }
            Node::Given(l, Some(e)) => {
                let inst = frame_instance(heap, p.frame);
                let base = crate::eval::cells::instance_path(heap, inst);
                let k = path_push(heap, base, Seg::Label(*l));
                if instance_argument(heap, inst, *l).is_none() && ctx.request.lookup(k).is_none() {
                    let fj = self.id(Place {
                        frame: p.frame,
                        expr: *e,
                    });
                    if !self.outs[fj].is_empty() {
                        changed |= self.add_elems_of(i, fj);
                    }
                }
            }
            _ => {}
        }
        changed
    }
}

fn brute(ctx: Ctx, heap: &mut Heap, entries: &[Place]) -> Brute {
    let mut b = Brute {
        places: Vec::new(),
        index: KeyTable::new(),
        outs: Vec::new(),
        reads: Vec::new(),
        elems: Vec::new(),
    };
    for e in entries {
        b.id(*e);
    }
    loop {
        let mut changed = false;
        let mut i = 0;
        while i < b.places.len() {
            changed |= b.search(ctx, heap, i);
            i += 1;
        }
        let mut i = 0;
        while i < b.places.len() {
            changed |= b.elem_rules(ctx, heap, i);
            i += 1;
        }
        if !changed {
            return b;
        }
    }
}

/// Every place of the brute force has the record that the fixpoint gives.
fn check_against_brute(ctx: Ctx, heap: &mut Heap, entries: &[Place]) -> usize {
    let b = brute(ctx, heap, entries);
    let mut w = World::new(ctx, Kind::Widening);
    for i in 0..b.places.len() {
        let p = b.places[i];
        let r = w.record(heap, p).unwrap();
        let mut rep = Rep::empty();
        for o in &b.outs[i] {
            rep = Rep::add(heap, &rep, *o);
        }
        assert!(
            !rep.is_top(),
            "the brute force is of a world without a present source"
        );
        assert!(
            Rep::same(&r.rep, &rep),
            "outcomes of ({}, {})",
            p.frame,
            p.expr
        );
        let at = w.id(p).expect("room for a place");
        let reads = w.reads_of(at);
        assert_eq!(
            reads.len(),
            b.reads[i].len(),
            "reads of ({}, {})",
            p.frame,
            p.expr
        );
        for j in &b.reads[i] {
            let id = w.id(b.places[*j]).expect("room for a place");
            assert!(reads.contains(id), "a read of ({}, {})", p.frame, p.expr);
        }
        assert_eq!(
            r.elems.len(),
            b.elems[i].len(),
            "elements of ({}, {})",
            p.frame,
            p.expr
        );
        for t in &b.elems[i] {
            assert!(r.elems.contains(*t));
        }
        assert!(r.families.is_empty());
        assert!(!r.global);
    }
    b.places.len()
}

// ---------------------------------------------------------------------------------------------
// Programs without a `present` source

#[test]
fn lists_and_picks_match_the_fixpoint() {
    let mut e = Exprs::new();
    let n1 = num(&mut e, 1);
    let n2 = num(&mut e, 2);
    let n3 = num(&mut e, 3);
    let n0 = num(&mut e, 0);
    let n5 = num(&mut e, 5);
    let xs = e.intern(Node::List(vec![n1, n2, n3], Elem::Number));
    let b0 = e.intern(Node::Binder(0));
    let plus = e.intern(Node::Prim(Op::Add, vec![b0, n1]));
    let name0 = e.intern(Node::Name(0));
    let name1 = e.intern(Node::Name(1));
    let name2 = e.intern(Node::Name(2));
    let name3 = e.intern(Node::Name(3));
    let ys = e.intern(Node::Map(name0, plus));
    let gt = e.intern(Node::Prim(Op::Gt, vec![b0, n2]));
    let gt1 = e.intern(Node::Prim(Op::Gt, vec![b0, n1]));
    let zs = e.intern(Node::Filter(name1, gt));
    let s = e.intern(Node::Sum(name2, b0, Elem::Number));
    let f = e.intern(Node::Find(name0, gt1));
    let h = e.intern(Node::First(name1));
    let t = e.intern(Node::Last(name2));
    let tt = e.intern(Node::Boolean(true));
    let c = e.intern(Node::Choose(
        n0,
        vec![Branch {
            condition: tt,
            value: n5,
        }],
        num_ty(),
    ));
    // append a a: one list read once (R4SamePlaceCex)
    let aa = e.intern(Node::Append(name0, name0));
    let g = e.intern(Node::Given(9, Some(name3)));
    let an = e.intern(Node::Any(name0, gt));
    let al = e.intern(Node::All(name0, gt1));
    let tp = e.intern(Node::Top(name0, n2));
    let srt = e.intern(Node::Sort(name1, b0, crate::ir::syntax::Direction::Desc));
    let lt = Ty::List(Elem::Number);
    let p = prepared(
        e,
        vec![def(vec![
            member(0, Ty::List(Elem::Number), xs),
            member(1, Ty::List(Elem::Number), ys),
            member(2, Ty::List(Elem::Number), zs),
            member(3, num_ty(), s),
            member(4, num_ty(), f),
            member(5, num_ty(), h),
            member(6, num_ty(), t),
            member(7, num_ty(), c),
            member(8, Ty::List(Elem::Number), aa),
            member(9, num_ty(), g),
            member(10, Ty::Elem(Elem::Boolean), an),
            member(11, Ty::Elem(Elem::Boolean), al),
            member(12, Ty::List(Elem::Number), tp),
            member(13, lt, srt),
        ])],
        no_annotations(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let roots = ctx.root_places(&mut heap);
    let n = check_against_brute(ctx, &mut heap, &roots);
    assert!(n > 30);
    // append a a over one list is that list twice, and nothing else
    let mut w = World::new(ctx, Kind::Widening);
    let r = w.record(&mut heap, roots[8]).unwrap();
    match &r.rep {
        Rep::Plain(false, parts) => {
            assert_eq!(parts.lists.len(), 1);
            assert_eq!(list_len(&heap, parts.lists.items[0]), Some(6));
        }
        _ => panic!("append a a has one list"),
    }
}

#[test]
fn a_find_reads_no_element_whose_condition_may_not_be_true() {
    // the root has `a := 1`, `b := 2`, `xs := [a, b]` and `f := find(xs, false)`: `f` reads the
    // list and both conditions, never the elements `a` and `b`
    let mut e = Exprs::new();
    let n1 = num(&mut e, 1);
    let n2 = num(&mut e, 2);
    let name0 = e.intern(Node::Name(0));
    let name1 = e.intern(Node::Name(1));
    let name2 = e.intern(Node::Name(2));
    let xs = e.intern(Node::List(vec![name0, name1], Elem::Number));
    let no = e.intern(Node::Boolean(false));
    let f = e.intern(Node::Find(name2, no));
    let p = prepared(
        e,
        vec![def(vec![
            member(0, num_ty(), n1),
            member(1, num_ty(), n2),
            member(2, Ty::List(Elem::Number), xs),
            member(3, num_ty(), f),
        ])],
        no_annotations(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Widening);
    w.ensure(&mut heap, roots[3]).unwrap();
    let ea = Place {
        frame: roots[2].frame,
        expr: name0,
    };
    let eb = Place {
        frame: roots[2].frame,
        expr: name1,
    };
    crate::eval::storage::Reservations::check_prefixes(|host| {
        let mut heap = Heap::new();
        let roots = ctx.root_places(&mut heap);
        let mut world = World::new(ctx, Kind::Widening);
        let id = world.ensure(&mut heap, roots[3])?;
        let source = world.table.record(id).copy();
        let mut out = super::Elems {
            elems: IdSet::new(),
            families: IdSet::new(),
        };
        match world.elements(
            &mut heap,
            roots[3],
            &source.rep,
            &source.reads,
            &mut out,
            host,
        ) {
            Ok(()) => {}
            Err(Halt::Stop(reason)) => return Err(reason),
            Err(Halt::Need(_)) => panic!("BUG: a completed find has an unresolved condition"),
        }
        assert_eq!(out.elems.items, source.elems.items);
        assert_eq!(out.families.items, source.families.items);
        assert_eq!(world.table.id_of(ea), None);
        assert_eq!(world.table.id_of(eb), None);
        Ok(())
    });
    assert_eq!(w.table.id_of(ea), None);
    assert_eq!(w.table.id_of(eb), None);
    assert_eq!(w.table.id_of(roots[0]), None);
    assert_eq!(w.table.id_of(roots[1]), None);
}

#[test]
fn instances_rows_and_keys_match_the_fixpoint() {
    let mut e = Exprs::new();
    let n5 = num(&mut e, 5);
    let n2 = num(&mut e, 2);
    let n7 = num(&mut e, 7);
    let n1 = num(&mut e, 1);
    let name0 = e.intern(Node::Name(0));
    let name2 = e.intern(Node::Name(2));
    let name5 = e.intern(Node::Name(5));
    let name7 = e.intern(Node::Name(7));
    let name8 = e.intern(Node::Name(8));
    let b0 = e.intern(Node::Binder(0));
    let app = e.intern(Node::Apply(1, 0, vec![Argument { label: 0, expr: n5 }]));
    let q = e.intern(Node::Project(name0, 1, vec![1], num_ty()));
    let rows = e.intern(Node::Given(2, None));
    let pv = e.intern(Node::Project(b0, 0, vec![2], num_ty()));
    let vs = e.intern(Node::Map(name2, pv));
    let w4 = e.intern(Node::Given(4, None));
    let first = e.intern(Node::First(name2));
    let val = e.intern(Node::Project(name5, 0, vec![2], num_ty()));
    // one instance twice in a list, then index (R4SamePlaceCex)
    let keyed_app = e.intern(Node::Apply(3, 1, Vec::new()));
    let twice = e.intern(Node::List(vec![name7, name7], Elem::Inst(vec![3])));
    let idx = e.intern(Node::Index(name8));
    let uniq = e.intern(Node::Unique(name2));
    let x0 = e.intern(Node::Given(0, None));
    let y = e.intern(Node::Prim(Op::Mul, vec![name0, n2]));
    let v = e.intern(Node::Given(0, Some(n7)));
    let mut d2 = def(vec![member(0, num_ty(), v)]);
    d2.key = vec![0];
    let mut d3 = def(vec![member(0, num_ty(), n1)]);
    d3.key = vec![0];
    let p = prepared(
        e,
        vec![
            def(vec![
                member(0, Ty::Elem(Elem::Inst(vec![1])), app),
                member(1, num_ty(), q),
                member(2, Ty::List(Elem::Row(2)), rows),
                member(3, Ty::List(Elem::Number), vs),
                member(4, num_ty(), w4),
                member(5, Ty::Elem(Elem::Inst(vec![2])), first),
                member(6, num_ty(), val),
                member(7, Ty::Elem(Elem::Inst(vec![3])), keyed_app),
                member(8, Ty::List(Elem::Inst(vec![3])), twice),
                member(9, num_ty(), idx),
                member(10, Ty::Elem(Elem::Boolean), uniq),
            ]),
            def(vec![member(0, num_ty(), x0), member(1, num_ty(), y)]),
            d2,
            d3,
        ],
        no_annotations(),
    );
    let mut heap = Heap::new();
    let mut request = Request::new();
    let k2 = key(&mut heap, &[Seg::Label(2)]);
    let k4 = key(&mut heap, &[Seg::Label(4)]);
    let r2 = request.add(ReqVal::Rows(2));
    let r4 = request.add(ReqVal::Num(rationals::from_i64(4)));
    request.supply(k2, r2);
    request.supply(k4, r4);
    let ctx = Ctx::new(&p, &request);
    let roots = ctx.root_places(&mut heap);
    let n = check_against_brute(ctx, &mut heap, &roots);
    assert!(n > 20);
    // the rows a request gives are the elements of the list
    let mut w = World::new(ctx, Kind::Widening);
    let r = w.record(&mut heap, roots[2]).unwrap();
    assert_eq!(r.elems.len(), 2);
    assert!(!r.rep.is_top());
}

// ---------------------------------------------------------------------------------------------
// Top places and possible rows

/// The root holds `rows`, a list of rows of the definition `1` with no fallback, and `total`, a map
/// over `rows`; the rows have `x := 3`.
fn possible_row_program() -> (Prepared, [usize; 3]) {
    let mut e = Exprs::new();
    let n3 = num(&mut e, 3);
    let rows = e.intern(Node::Given(0, None));
    let name0 = e.intern(Node::Name(0));
    let b0 = e.intern(Node::Binder(0));
    let px = e.intern(Node::Project(b0, 0, vec![1], num_ty()));
    let total = e.intern(Node::Map(name0, px));
    let p = prepared(
        e,
        vec![
            def(vec![
                member(0, Ty::List(Elem::Row(1)), rows),
                member(1, Ty::List(Elem::Number), total),
            ]),
            def(vec![member(0, num_ty(), n3)]),
        ],
        no_annotations(),
    );
    (p, [name0, b0, px])
}

fn two_rates_and_a_reference() -> Prepared {
    let mut e = Exprs::new();
    let first = num(&mut e, 8);
    let second = num(&mut e, 13);
    let rates = e.intern(Node::List(vec![first, second], Elem::Number));
    let name = e.intern(Node::Name(0));
    prepared(
        e,
        vec![def(vec![
            member(0, Ty::List(Elem::Number), rates),
            member(1, Ty::List(Elem::Number), name),
        ])],
        no_annotations(),
    )
}

#[test]
fn closure_visits_copy_only_the_dependency_fields_of_a_finished_list() {
    let p = two_rates_and_a_reference();
    for kind in [Kind::Widening, Kind::Accepting] {
        crate::eval::storage::Reservations::check_prefixes(|host| {
            let mut heap = Heap::new();
            let request = Request::new();
            let ctx = Ctx::new(&p, &request);
            let roots = ctx.root_places(&mut heap);
            let mut world = World::try_new(ctx, kind, host)?;
            world.try_ensure(&mut heap, roots[1], host)?;
            let start = host.sizes.len();
            let (reads, ways, global) = world.try_dependencies(&mut heap, roots[1], host)?;
            let projected = host.sizes.len() - start;
            let before = host.sizes.len();
            let record = world.try_record(&mut heap, roots[1], host)?;
            assert_eq!(reads.items, record.reads.items);
            assert_eq!(ways.items, record.ways.items);
            assert_eq!(global, record.global);
            assert_eq!(record.elems.items.len(), 2);
            assert!(projected < host.sizes.len() - before);
            Ok(())
        });
    }
}

#[test]
fn a_fixed_list_reference_keeps_its_own_reads_and_borrows_the_producers_elements() {
    let p = two_rates_and_a_reference();
    for kind in [Kind::Widening, Kind::Accepting] {
        crate::eval::storage::Reservations::check_prefixes(|host| {
            let mut heap = Heap::new();
            let request = Request::new();
            let ctx = Ctx::new(&p, &request);
            let roots = ctx.root_places(&mut heap);
            let mut world = World::try_new(ctx, kind, host)?;
            let id = world.try_ensure(&mut heap, roots[1], host)?;
            let source = world.try_ensure(&mut heap, roots[0], host)?;
            let stored = world.table.record(id);
            assert_eq!(stored.reads.items, [source]);
            assert_eq!(stored.shared, kind == Kind::Widening);
            assert_eq!(stored.elems.is_empty(), kind == Kind::Widening);
            let record = world.try_record(&mut heap, roots[1], host)?;
            assert!(!record.shared);
            assert_eq!(record.reads.items, [source]);
            assert_eq!(record.elems.items.len(), 2);
            assert_eq!(record.elems.items, world.table.record(source).elems.items);
            assert_eq!(
                record.families.items,
                world.table.record(source).families.items
            );
            Ok(())
        });
    }
}

#[test]
fn ensure_preserves_the_reservation_prefix_across_suspended_rows_and_rounds() {
    let mut e = Exprs::new();
    let row = Elem::Inst(vec![1]);
    let empty = e.intern(Node::List(Vec::new(), crate::eval::copies::copy_elem(&row)));
    let rows = e.intern(Node::Given(0, Some(empty)));
    let name = e.intern(Node::Name(0));
    let binder = e.intern(Node::Binder(0));
    let price = e.intern(Node::Project(binder, 0, vec![1], num_ty()));
    let prices = e.intern(Node::Map(name, price));
    let amount = num(&mut e, 3);
    let p = prepared(
        e,
        vec![
            def(vec![
                member(0, Ty::List(row), rows),
                member(1, Ty::List(Elem::Number), prices),
            ]),
            def(vec![member(0, num_ty(), amount)]),
        ],
        no_annotations(),
    );
    for kind in [Kind::Widening, Kind::Accepting] {
        crate::eval::storage::Reservations::check_prefixes(|host| {
            let mut heap = Heap::new();
            let mut request = Request::new();
            if kind == Kind::Widening {
                let two = request.add(ReqVal::Rows(2));
                request.supply(key(&mut heap, &[Seg::Label(0)]), two);
            }
            let ctx = Ctx::new(&p, &request);
            let roots = ctx.root_places(&mut heap);
            let mut world = World::try_new(ctx, kind, host)?;
            let id = world.try_ensure(&mut heap, roots[1], host)?;
            assert!(world.finished[id]);
            assert_eq!(world.stack.top(), None);
            assert!(world.waiting.iter().all(|waiting| !waiting));
            assert!(world.stack_peak > 1);
            let places = world.table.len();
            assert_eq!(world.try_ensure(&mut heap, roots[1], host)?, id);
            let record = world.try_record(&mut heap, roots[1], host)?;
            let stored = world.table.record(id);
            assert_eq!(record.reads.items, stored.reads.items);
            assert_eq!(record.elems.items, stored.elems.items);
            assert_eq!(record.families.items, stored.families.items);
            assert_eq!(record.ways.items, stored.ways.items);
            let reads = world.try_reads_of(id, host)?;
            assert_eq!(reads.items, world.reads_of(id).items);
            assert_eq!(world.table.len(), places);
            Ok(())
        });
    }
}

#[test]
fn the_complete_row_rule_keeps_one_reservation_history() {
    let (p, _) = possible_row_program();
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    crate::eval::storage::Reservations::check_prefixes(|host| {
        let mut heap = Heap::new();
        let roots = ctx.root_places(&mut heap);
        let mut world = World::new(ctx, Kind::Accepting);
        let id = world.try_id(roots[0], host)?;
        let record = match world.try_compute(&mut heap, id, host) {
            Ok(record) => record,
            Err(Halt::Stop(reason)) => return Err(reason),
            Err(Halt::Need(_)) => panic!("BUG: a row without a fallback has no dependency"),
        };
        assert!(record.global);
        assert!(record.rep.is_top());
        assert!(record.families.is_empty());
        assert!(record.reads.is_empty());
        assert_eq!(record.elems.len(), 1);
        assert!(!world.finished[id]);
        Ok(())
    });
}

#[test]
fn an_accepting_row_preserves_the_allocation_history_through_the_last_join() {
    let (p, _) = possible_row_program();
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    crate::eval::storage::Reservations::check_prefixes(|host| {
        let mut heap = Heap::new();
        let roots = ctx.root_places(&mut heap);
        let mut world = World::new(ctx, Kind::Accepting);
        let step = Rep::empty();
        let mut rep = Rep::empty();
        let mut el = super::Elems {
            elems: IdSet::new(),
            families: IdSet::new(),
        };
        let global = match world.given_rules(&mut heap, roots[0], &step, &mut rep, &mut el, host) {
            Ok(global) => global,
            Err(Halt::Stop(reason)) => return Err(reason),
            Err(Halt::Need(_)) => panic!("BUG: a row without a fallback has no dependency"),
        };
        assert!(global);
        assert!(rep.is_top());
        assert!(el.families.is_empty());
        let path = row_path(&mut heap);
        let row = make_instance(&mut heap, 1, path, Vec::new());
        let value = value_inst(&mut heap, row);
        let thunk = crate::eval::cells::thunk_ready(&mut heap, value);
        assert_eq!(el.elems.items.as_slice(), &[thunk]);
        Ok(())
    });
}

#[test]
fn a_list_that_may_change_and_its_unknown_element() {
    let (p, [name0, b0, px]) = possible_row_program();
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Accepting);
    // rows: Supplied (shape, the possible row), opened: Top; RowsGiven, so no family
    let rows = w.record(&mut heap, roots[0]).unwrap();
    assert!(rows.rep.is_top());
    assert!(rows.global);
    assert!(rows.families.is_empty());
    assert_eq!(rows.elems.len(), 1);
    let r0 = row_path(&mut heap);
    let row = make_instance(&mut heap, 1, r0, Vec::new());
    let rv = value_inst(&mut heap, row);
    let rt = crate::eval::cells::thunk_ready(&mut heap, rv);
    assert!(rows.elems.contains(rt));
    // total: map of a list that changes: changing, listOf, body, ElemFrom.map, its own family
    let total = w.record(&mut heap, roots[1]).unwrap();
    assert!(total.rep.is_top());
    assert!(w
        .changes(
            &mut heap,
            Place {
                frame: roots[1].frame,
                expr: name0
            },
            &mut crate::plan::occurrences::Direct
        )
        .unwrap());
    let lt = crate::eval::cells::thunk_pending(&mut heap, name0, roots[1].frame);
    let bf = crate::eval::cells::frame_extend(&mut heap, roots[1].frame, roots[1].expr, lt, 0);
    let body = Place {
        frame: bf,
        expr: px,
    };
    let list = Place {
        frame: roots[1].frame,
        expr: name0,
    };
    let body_id = w.id(body).expect("room for a place");
    let list_id = w.id(list).expect("room for a place");
    assert_eq!(total.reads.len(), 2);
    assert!(total.reads.contains(body_id) && total.reads.contains(list_id));
    let body_thunk = crate::eval::cells::thunk_pending(&mut heap, px, bf);
    assert!(total.elems.contains(body_thunk));
    let total_id = w.id(roots[1]).expect("room for a place");
    assert!(total.families.contains(total_id));
    // the unknown element: Top, with the row the list may hold; it reads no place
    let el = w
        .record(
            &mut heap,
            Place {
                frame: bf,
                expr: b0,
            },
        )
        .unwrap();
    match &el.rep {
        Rep::Top(parts) => {
            assert_eq!(parts.insts.len(), 1);
            assert!(parts.insts.contains(rv));
        }
        _ => panic!("the unknown element is Top"),
    }
    assert!(el.reads.is_empty());
    // the projection of the element: Top (projectNone), and the member of the row: 3
    let pr = w.record(&mut heap, body).unwrap();
    assert!(pr.rep.is_top());
    let xp = member_place(&mut heap, row, 0, ctx.member_expr(1, 0).unwrap());
    let xid = w.id(xp).expect("room for a place");
    // the row stands for every row that a request may yet give, and is one of them: what its member
    // is, is read late (`Late.AStep.member`, `Late.MayOut.lateMember`), and is no read
    let el_id = w
        .id(Place {
            frame: bf,
            expr: b0,
        })
        .expect("room for a place");
    assert!(pr.reads.contains(el_id));
    assert!(!pr.reads.contains(xid));
    let x = w.record(&mut heap, xp).unwrap();
    assert!(matches!(x.rep, Rep::Single(_)));
}

// ---------------------------------------------------------------------------------------------
// The global reads by brute force

/// The global reads of a member at concrete places: every instance that `AInstanceAt` reaches,
/// walked one by one, with the reads on the ways to it.
fn brute_globals(w: &mut World, heap: &mut Heap, d: usize, l: usize) -> IdSet {
    loop {
        match brute_globals_of(w, heap, d, l) {
            Ok(x) => return x,
            Err(Halt::Need(q)) => {
                w.ensure(heap, q).unwrap();
            }
            Err(Halt::Stop(_)) => panic!("a small world has room"),
        }
    }
}

fn brute_globals_of(w: &mut World, heap: &mut Heap, d: usize, l: usize) -> Result<IdSet, Halt> {
    let ctx = w.ctx;
    let units = nameable_units(ctx, d, l).expect("the integers of a test have room");
    let edges = site_edges(ctx);
    let mut targets = vec![false; edges.len()];
    mark_units(&mut targets, &units);
    let leads = leads_to(&edges, targets);
    let mut out = IdSet::new();
    if units.is_empty() {
        return Ok(out);
    }
    let root = make_instance(heap, ctx.program.root, 0, Vec::new());
    let mut level = vec![Reached {
        instance: root,
        reads: IdSet::new(),
    }];
    while !level.is_empty() {
        let mut next: Vec<Reached> = Vec::new();
        for s in &level {
            let i = s.instance;
            let def = instance_definition(heap, i);
            let path = instance_path(heap, i);
            let site = ctx.site(heap, path);
            if let Some(sd) = site {
                for u in &units {
                    if u.0 == sd {
                        let frame = make_frame(heap, i, None);
                        let expr = ctx.size_of_expr(u.1, u.2);
                        out.insert_all(&s.reads);
                        out.insert(w.id(Place { frame, expr }).expect("room for a place"));
                    }
                }
            }
            for entry in &ctx.tables.application_of.entries {
                if entry.key.0 == def {
                    next.extend(super::try_app_children(
                        w,
                        heap,
                        s,
                        entry.key.1,
                        &mut super::Direct,
                    )?);
                }
            }
            let dm = ctx.definition(def).unwrap();
            for (mi, m) in dm.members.iter().enumerate() {
                if ctx.member_index(def, m.label) != Some(mi) {
                    continue;
                }
                if let Some(lp) =
                    super::allocated(w.try_rows_place(heap, i, m.label, &mut super::Direct))?
                {
                    if let (Some(_), Some(f)) = (site, Ctx::row_definition(&m.ty)) {
                        if leads[f] && ctx.is_given(m) {
                            out.insert_all(&s.reads);
                            out.insert(w.id(lp).expect("room for a place"));
                        }
                    }
                    next.extend(super::try_row_children(
                        w,
                        heap,
                        s,
                        m.label,
                        None,
                        &mut super::Direct,
                    )?);
                }
            }
        }
        level = next;
    }
    Ok(out)
}

/// The global reads of a member, checked against the brute walk.
fn checked_globals(w: &mut World, heap: &mut Heap, d: usize, l: usize) -> IdSet {
    let reads = w.global_reads(heap, d, l).unwrap();
    let brute = brute_globals(w, heap, d, l);
    assert_eq!(reads.len(), brute.len(), "global reads of ({d}, {l})");
    for id in &brute.items {
        assert!(reads.contains(*id), "a global read of ({d}, {l})");
    }
    reads
}

// ---------------------------------------------------------------------------------------------
// The global reads

/// The root has `a` and `b`, lists of rows of `1` with the empty fallback; the definition `1` has the
/// unit `0` of the measure `0` and `g`, an amount with no fallback, ranked above the unit.
fn two_lists() -> (Prepared, usize) {
    let mut e = Exprs::new();
    let se = num(&mut e, 100);
    let empty = e.intern(Node::List(Vec::new(), Elem::Row(1)));
    let a = e.intern(Node::Given(0, Some(empty)));
    let b = e.intern(Node::Given(1, Some(empty)));
    let g = e.intern(Node::Given(0, None));
    let p = prepared(
        e,
        vec![
            def(vec![
                member(0, Ty::List(Elem::Row(1)), a),
                member(1, Ty::List(Elem::Row(1)), b),
            ]),
            unit_def(vec![member(0, amount_ty(), g)], se),
        ],
        ranked(1, 0, 1),
    );
    (p, g)
}

/// The place of `g` and of the size of the unit in the row of definition `d` at a key.
fn row_places(ctx: Ctx, heap: &mut Heap, d: usize, segs: &[Seg], g: usize) -> (Place, Place) {
    let k = key(heap, segs);
    let r = make_instance(heap, d, k, Vec::new());
    let gp = member_place(heap, r, 0, g);
    let sf = make_frame(heap, r, None);
    (
        gp,
        Place {
            frame: sf,
            expr: ctx.size_of_expr(0, 0),
        },
    )
}

#[test]
fn row_walk_resumes_from_the_registered_prefix_and_retains_each_way() {
    use crate::eval::storage::Reservations;
    let (program, _) = two_lists();
    Reservations::check_prefixes(|host| {
        let mut heap = Heap::new();
        let mut request = Request::new();
        let two = request.add(ReqVal::Rows(2));
        let list = key(&mut heap, &[Seg::Label(0)]);
        request.supply(list, two);
        let ctx = Ctx::new(&program, &request);
        let root = ctx.root_places(&mut heap)[0];
        let mut world = World::new(ctx, Kind::Widening);
        let second = key(&mut heap, &[Seg::Label(0), Seg::Position(2)]);
        match super::try_walk(&mut world, &mut heap, second, host) {
            Err(Halt::Stop(reason)) => return Err(reason),
            Err(Halt::Need(place)) => assert!(crate::eval::outcome::same_place(place, root)),
            Ok(_) => panic!("BUG: the list has no record"),
        }
        let id = world.ensure(&mut heap, root)?;
        for position in [2, 1, 2] {
            let path = key(&mut heap, &[Seg::Label(0), Seg::Position(position)]);
            let index = match super::try_walk(&mut world, &mut heap, path, host) {
                Err(Halt::Stop(reason)) => return Err(reason),
                Err(Halt::Need(_)) => panic!("BUG: the list is finished"),
                Ok(index) => index,
            };
            let (instance, way) = world.walks[index].state.expect("a supplied row");
            assert_eq!(instance_path(&heap, instance), path);
            assert!(world.ways.way(way).own.contains(id));
            assert_eq!(index, 4 - position);
        }
        assert_eq!(world.walks.len(), 4);
        Ok(())
    });
}

#[test]
fn unit_walks_reuse_the_row_prefix_and_keep_the_first_size_read() {
    use crate::eval::storage::Reservations;
    let (program, g) = two_lists();
    Reservations::check_prefixes(|host| {
        let mut heap = Heap::new();
        let mut request = Request::new();
        let two = request.add(ReqVal::Rows(2));
        let list = key(&mut heap, &[Seg::Label(0)]);
        request.supply(list, two);
        let ctx = Ctx::new(&program, &request);
        let root = ctx.root_places(&mut heap)[0];
        let mut world = World::new(ctx, Kind::Widening);
        let id = world.ensure(&mut heap, root)?;
        let mut factors = Vec::new();
        let mut sizes = Vec::new();
        for position in [2, 1, 2] {
            let path = [Seg::Label(0), Seg::Position(position)];
            let row = key(&mut heap, &path);
            factors.push((row, 0, 0));
            sizes.push(row_places(ctx, &mut heap, 1, &path, g).1);
        }
        let ways = match world.try_unit_ways(&mut heap, &factors, host) {
            Err(Halt::Stop(reason)) => return Err(reason),
            Err(Halt::Need(_)) => panic!("BUG: the list is finished"),
            Ok(ways) => ways,
        };
        assert_eq!(world.walks.len(), 4);
        assert_eq!(ways.items.len(), 3);
        let mut ids = Vec::new();
        for (i, &way) in ways.items.iter().enumerate() {
            let size = world.table.id_of(sizes[i]).expect("the size was read");
            assert_eq!(world.ways.way(way).own.items, [size]);
            ids.push(size);
        }
        assert_eq!(ids[0], ids[2]);
        assert_ne!(ids[0], ids[1]);
        let mut reads = super::IdSet::try_new(host)?;
        world.ways.try_places(&ways, &mut reads, host)?;
        assert_eq!(reads.items, [ids[0], ids[1], id]);
        Ok(())
    });
}

#[test]
fn shared_global_children_keep_read_order_and_each_reservation_prefix() {
    let (program, _) = two_lists();
    let request = Request::new();
    let ctx = Ctx::new(&program, &request);
    crate::eval::storage::Reservations::check_prefixes(|host| {
        let mut world = World::try_new(ctx, Kind::Widening, host)?;
        let mut first = IdSet::try_new(host)?;
        first.try_insert(2, host)?;
        first.try_insert(1, host)?;
        let mut second = IdSet::try_new(host)?;
        second.try_insert(1, host)?;
        second.try_insert(0, host)?;
        let mut children = Vec::new();
        super::try_push_reached(
            &mut children,
            &[
                Reached {
                    instance: 1,
                    reads: first,
                },
                Reached {
                    instance: 1,
                    reads: second,
                },
                Reached {
                    instance: 2,
                    reads: IdSet::try_new(host)?,
                },
            ],
            host,
        )?;
        let mut walk = super::GlobalWalk {
            insts: vec![0],
            index: KeyTable::new(),
            own: Vec::new(),
            steps: Vec::new(),
        };
        walk.index.insert((0, 0, 0), 0);
        super::try_global_steps(0, &children, &mut walk, host)?;
        assert_eq!(walk.insts, [0, 1, 2]);
        assert_eq!(walk.steps.len(), 3);
        assert_eq!(walk.steps[0].1, 1);
        assert_eq!(walk.steps[1].1, 1);
        let mut own = IdSet::try_new(host)?;
        own.try_insert(3, host)?;
        let mut out = IdSet::try_new(host)?;
        let mut wanted = super::try_own_reads(
            &[IdSet::try_new(host)?, own, IdSet::try_new(host)?],
            &mut out,
            host,
        )?;
        super::want_parents(&walk.steps, &mut wanted);
        assert_eq!(wanted, [true, true, false]);
        super::try_step_reads(&walk.steps, &wanted, &mut out, host)?;
        assert_eq!(out.items, [3, 2, 1, 0]);
        world.try_keep_globals(1, 0, &out, host)?;
        assert_eq!(world.globals.get((1, 0, 0)), Some(0));
        assert_eq!(world.global_sets[0].items, out.items);
        Ok(())
    });
}

#[test]
fn the_global_walk_keeps_the_allocation_history_across_row_retries() {
    use crate::eval::table::KeyTable;
    let (program, g) = two_lists();
    crate::eval::storage::Reservations::check_prefixes(|host| {
        let mut heap = Heap::new();
        let mut request = Request::new();
        let two = request.add(ReqVal::Rows(2));
        request.supply(key(&mut heap, &[Seg::Label(0)]), two);
        let ctx = Ctx::new(&program, &request);
        let roots = ctx.root_places(&mut heap);
        let units = nameable_units(ctx, 1, 0)?;
        let mut targets = vec![false; ctx.program.definitions.len()];
        mark_units(&mut targets, &units);
        let leads = leads_to(&site_edges(ctx), targets);
        let root = make_instance(&mut heap, ctx.program.root, 0, Vec::new());
        let mut walk = super::GlobalWalk {
            insts: vec![root],
            index: KeyTable::new(),
            own: Vec::new(),
            steps: Vec::new(),
        };
        walk.index.insert((root, 0, 0), 0);
        let mut world = World::new(ctx, Kind::Widening);
        world.try_global_walk(&mut heap, &units, &leads, &mut walk, host)?;
        assert_eq!(walk.insts.len(), 3);
        assert_eq!(walk.own.len(), 3);
        assert_eq!(walk.steps.len(), 2);
        let list = world.id(roots[0])?;
        for j in 1..=2 {
            let path = [Seg::Label(0), Seg::Position(j)];
            let size = row_places(ctx, &mut heap, 1, &path, g).1;
            assert_eq!(walk.own[j].items, [world.id(size)?]);
            let (parent, child, reads) = &walk.steps[j - 1];
            assert_eq!((*parent, *child), (0, j));
            assert_eq!(reads.items, [list]);
        }
        Ok(())
    });
}

#[test]
fn unit_discovery_keeps_the_same_host_from_site_rows_through_parent_reads() {
    let (program, g) = two_lists();
    crate::eval::storage::Reservations::check_prefixes(|host| {
        let mut heap = Heap::new();
        let mut request = Request::new();
        let two = request.add(ReqVal::Rows(2));
        request.supply(key(&mut heap, &[Seg::Label(0)]), two);
        let ctx = Ctx::new(&program, &request);
        let roots = ctx.root_places(&mut heap);
        let units = nameable_units(ctx, 1, 0)?;
        let mut world = World::new(ctx, Kind::Widening);
        let reads = world.try_unit_places(&mut heap, &units, host)?;
        let mut direct = World::new(ctx, Kind::Widening);
        let expected =
            direct.try_unit_places(&mut heap, &units, &mut crate::plan::occurrences::Direct)?;
        assert_eq!(reads.items, expected.items);
        let size =
            |heap: &mut Heap, j| row_places(ctx, heap, 1, &[Seg::Label(0), Seg::Position(j)], g).1;
        assert_eq!(
            reads.items,
            [
                world.id(roots[0])?,
                world.id(size(&mut heap, 1))?,
                world.id(size(&mut heap, 2))?,
            ]
        );
        Ok(())
    });
}

#[test]
fn global_reads_share_reservations_from_unit_selection_through_the_cache_hit() {
    let (program, _) = two_lists();
    crate::eval::storage::Reservations::check_prefixes(|host| {
        let mut heap = Heap::new();
        let mut request = Request::new();
        let two = request.add(ReqVal::Rows(2));
        request.supply(key(&mut heap, &[Seg::Label(0)]), two);
        let ctx = Ctx::new(&program, &request);
        let mut world = World::new(ctx, Kind::Widening);
        let reads = world.try_global_reads(&mut heap, 1, 0, host)?;
        assert_eq!(reads.items.len(), 3);
        assert_eq!(world.global_sets.len(), 1);
        assert_eq!(world.global_sets[0].items, reads.items);
        let before = host.sizes.len();
        let again = world.try_global_reads(&mut heap, 1, 0, host)?;
        assert!(host.sizes.len() > before);
        assert_eq!(again.items, reads.items);
        assert_eq!(world.global_sets.len(), 1);
        Ok(())
    });
}

#[test]
fn the_global_reads_are_the_sizes_in_the_rows_of_the_request_and_their_lists() {
    let (p, g) = two_lists();
    let mut heap = Heap::new();
    let mut request = Request::new();
    let two = request.add(ReqVal::Rows(2));
    let ka = key(&mut heap, &[Seg::Label(0)]);
    request.supply(ka, two);
    let ctx = Ctx::new(&p, &request);
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Widening);
    let at = |heap: &mut Heap, l: usize, j: usize| {
        row_places(ctx, heap, 1, &[Seg::Label(l), Seg::Position(j)], g)
    };
    let (g1, s1) = at(&mut heap, 0, 1);
    let (g2, s2) = at(&mut heap, 0, 2);
    let (_, missing) = at(&mut heap, 1, 1);
    let global = checked_globals(&mut w, &mut heap, 1, 0);
    let (s1, s2, missing) = (
        w.id(s1).expect("room for a place"),
        w.id(s2).expect("room for a place"),
        w.id(missing).expect("room for a place"),
    );
    // the list `a`, and the size of the unit in each of its rows; the request makes no row of `b`
    assert_eq!(global.len(), 3);
    for id in [w.id(roots[0]).expect("room for a place"), s1, s2] {
        assert!(global.contains(id));
    }
    assert!(!global.contains(missing));
    // the size of the unit is a global read of the `g` of each row, not its own read
    for (gp, size) in [(g1, s1), (g2, s2)] {
        let r = w.record(&mut heap, gp).unwrap();
        assert!(r.global);
        assert!(!r.reads.contains(size));
    }
    let again = w.global_reads(&mut heap, 1, 0).unwrap();
    assert_eq!(again.items, global.items);
}

#[test]
fn a_supplied_amount_over_a_size_that_may_change_is_top() {
    // SuppliedFamilyCex: `g` is supplied a list of one amount in the unit of the root, whose size
    // reads `s`, which no request supplies and which has no fallback
    let mut e = Exprs::new();
    let name1 = e.intern(Node::Name(1));
    let g = e.intern(Node::Given(0, None));
    let s = e.intern(Node::Given(1, None));
    let p = prepared(
        e,
        vec![unit_def(
            vec![
                member(0, Ty::List(Elem::Measure(Meas::Dimension(vec![(0, 1)]))), g),
                member(1, num_ty(), s),
            ],
            name1,
        )],
        ranked(0, 0, 0),
    );
    let mut heap = Heap::new();
    let mut request = Request::new();
    let amount = request.add(ReqVal::Amount(
        rationals::from_i64(1),
        vec![ReqFactor {
            path: 0,
            measure: 0,
            unit: 0,
            exponent: 1,
        }],
    ));
    let list = request.add(ReqVal::List(vec![amount]));
    let k0 = key(&mut heap, &[Seg::Label(0)]);
    request.supply(k0, list);
    let ctx = Ctx::new(&p, &request);
    for kind in [Kind::Widening, Kind::Accepting] {
        crate::eval::storage::Reservations::check_prefixes(|host| {
            let mut store = Heap::new();
            assert_eq!(key(&mut store, &[Seg::Label(0)]), k0);
            let empty = Request::new();
            let current = match kind {
                Kind::Widening => ctx,
                Kind::Accepting => Ctx::new(&p, &empty),
            };
            let input = current.root_places(&mut store)[0];
            let mut world = World::new(current, kind);
            let before = world.ways.count();
            let (followed, ways) = match world.try_named_by(&mut store, input, host) {
                Err(Halt::Stop(reason)) => return Err(reason),
                Err(Halt::Need(_)) => panic!("BUG: a root unit has no list to recall"),
                Ok(result) => result,
            };
            assert!(followed.met.is_empty());
            if kind == Kind::Accepting {
                assert!(ways.items.is_empty());
                assert_eq!(world.ways.count(), before);
                return Ok(());
            }
            assert_eq!(ways.items.len(), 1);
            let root = make_instance(&mut store, 0, 0, Vec::new());
            let frame = make_frame(&mut store, root, None);
            let size = Place {
                frame,
                expr: ctx.size_of_expr(0, 0),
            };
            let id = world.table.id_of(size).expect("the root size was read");
            assert_eq!(world.ways.way(ways.items[0]).own.items, [id]);
            Ok(())
        });
    }
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Widening);
    let r = w.record(&mut heap, roots[0]).unwrap();
    assert!(r.rep.is_top());
    assert!(!r.global);
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let sf = make_frame(&mut heap, root, None);
    let size = Place {
        frame: sf,
        expr: ctx.size_of_expr(0, 0),
    };
    let sid = w.id(size).expect("room for a place");
    let at = w.id(roots[0]).expect("room for a place");
    assert!(w.reads_of(at).contains(sid));
    assert!(w
        .changes(&mut heap, size, &mut crate::plan::occurrences::Direct)
        .unwrap());
    assert!(w.record(&mut heap, roots[1]).unwrap().global);
}

#[test]
fn the_global_walk_reads_no_place_off_a_way_to_a_unit() {
    // the root has `a`, a list of rows of `1` (the unit `0` of the measure `0`, and `g`, ranked
    // above it), `o`, an application of `2`, and `b`, a list of rows of `2`; no unit is of `2`
    let mut e = Exprs::new();
    let se = num(&mut e, 100);
    let fg = num(&mut e, 1);
    let n3 = num(&mut e, 3);
    let no_units = e.intern(Node::List(Vec::new(), Elem::Row(1)));
    let no_others = e.intern(Node::List(Vec::new(), Elem::Row(2)));
    let a = e.intern(Node::Given(0, Some(no_units)));
    let o = e.intern(Node::Apply(2, 0, Vec::new()));
    let b = e.intern(Node::Given(2, Some(no_others)));
    let g = e.intern(Node::Given(0, Some(fg)));
    let p = prepared(
        e,
        vec![
            def(vec![
                member(0, Ty::List(Elem::Row(1)), a),
                member(1, Ty::Elem(Elem::Inst(vec![2])), o),
                member(2, Ty::List(Elem::Row(2)), b),
            ]),
            unit_def(vec![member(0, amount_ty(), g)], se),
            def(vec![member(0, num_ty(), n3)]),
        ],
        ranked(1, 0, 1),
    );
    let mut heap = Heap::new();
    let mut request = Request::new();
    let one = request.add(ReqVal::Rows(1));
    for l in [0, 2] {
        let k = key(&mut heap, &[Seg::Label(l)]);
        request.supply(k, one);
    }
    let ctx = Ctx::new(&p, &request);
    let mut w = World::new(ctx, Kind::Widening);
    let global = w.global_reads(&mut heap, 1, 0).unwrap();
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    // the list `a` leads to the unit and is read
    let af = make_frame(&mut heap, root, Some(0));
    let ap = Place { frame: af, expr: a };
    let aid = w
        .table
        .id_of(ap)
        .expect("the list of rows of the unit is read");
    assert!(global.contains(aid));
    // neither the application `o` nor the list `b` leads to a unit: neither is asked
    let (owner, oe) = ctx.application(0, 0).expect("the application `o`");
    let of = make_frame(&mut heap, root, owner);
    assert_eq!(
        w.table.id_of(Place {
            frame: of,
            expr: oe
        }),
        None
    );
    let bf = make_frame(&mut heap, root, Some(2));
    assert_eq!(w.table.id_of(Place { frame: bf, expr: b }), None);
    // the global reads are what the brute walk reaches
    checked_globals(&mut w, &mut heap, 1, 0);
}

/// The root has `r`, a list of rows of `1`; a row has `a` and `b`, lists of rows of `1`, all with the
/// empty fallback, and `g`, an amount ranked above the unit `0` of the row.
fn two_recursive_lists() -> Prepared {
    let mut e = Exprs::new();
    let se = num(&mut e, 100);
    let empty = e.intern(Node::List(Vec::new(), Elem::Row(1)));
    let r = e.intern(Node::Given(0, Some(empty)));
    let b = e.intern(Node::Given(1, Some(empty)));
    let g = e.intern(Node::Given(2, None));
    prepared(
        e,
        vec![
            def(vec![member(0, Ty::List(Elem::Row(1)), r)]),
            unit_def(
                vec![
                    member(0, Ty::List(Elem::Row(1)), r),
                    member(1, Ty::List(Elem::Row(1)), b),
                    member(2, amount_ty(), g),
                ],
                se,
            ),
        ],
        ranked(1, 2, 1),
    )
}

#[test]
fn the_global_reads_of_nested_rows_are_those_of_every_row() {
    // one row of the root, and below it 5 levels of two rows in `a` and one in `b`
    let p = two_recursive_lists();
    let mut heap = Heap::new();
    let mut request = Request::new();
    let one = request.add(ReqVal::Rows(1));
    let two = request.add(ReqVal::Rows(2));
    let top = key(&mut heap, &[Seg::Label(0)]);
    request.supply(top, one);
    let mut rows = vec![path_push(&mut heap, top, Seg::Position(1))];
    let mut count = 1;
    for _ in 0..5 {
        let mut below = Vec::new();
        for row in rows {
            for (l, made, n) in [(0, two, 2), (1, one, 1)] {
                let list = path_push(&mut heap, row, Seg::Label(l));
                request.supply(list, made);
                for j in 1..=n {
                    below.push(path_push(&mut heap, list, Seg::Position(j)));
                }
            }
        }
        count += below.len();
        rows = below;
    }
    let ctx = Ctx::new(&p, &request);
    let mut w = World::new(ctx, Kind::Widening);
    let global = checked_globals(&mut w, &mut heap, 1, 2);
    // the list of the root, the size of each row, and the two lists of each row with rows below it
    let lowest = rows.len();
    assert_eq!(global.len(), 1 + count + 2 * (count - lowest));
}

// ---------------------------------------------------------------------------------------------
// The stack of `ensure`

/// The quote of a shipment priced in tiers (with `r = 1`): one member `quote` whose
/// expression nests the tiers `tier_1 > ... > tier_d`, so that every tier is a place of the one
/// frame of `quote` and the tiers read the same places. Each tier but the last is the next tier
/// when the shipment is express, else the freight; `express` is a flag that no request supplies
/// (`Top`, so both branches are searched). So the step of each tier needs the next tier and then
/// the freight, which is not computed before the last tier, the base price. The member labels:
/// the freight `0`, the flag `1`, the quote `2`. The tiers, the first first.
fn tiered_quote_program(tiers: usize) -> (Prepared, Vec<usize>) {
    let mut e = Exprs::new();
    let freight = num(&mut e, 12);
    let express = e.intern(Node::Given(1, None));
    let freight_name = e.intern(Node::Name(0));
    let express_name = e.intern(Node::Name(1));
    // the tiers from the last
    let mut tier_exprs = vec![num(&mut e, 100)];
    while tier_exprs.len() < tiers {
        let next = tier_exprs[tier_exprs.len() - 1];
        tier_exprs.push(e.intern(Node::Choose(
            freight_name,
            vec![Branch {
                condition: express_name,
                value: next,
            }],
            num_ty(),
        )));
    }
    tier_exprs.reverse();
    let members = vec![
        member(0, num_ty(), freight),
        member(1, Ty::Elem(Elem::Boolean), express),
        member(2, num_ty(), tier_exprs[0]),
    ];
    (
        prepared(e, vec![def(members)], no_annotations()),
        tier_exprs,
    )
}

#[test]
fn the_stack_of_ensure_holds_each_place_once() {
    let tiers = 24;
    let (p, tier_exprs) = tiered_quote_program(tiers);
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let roots = ctx.root_places(&mut heap);
    let quote = roots[2];
    // from the quote: each tier needs the next tier and then the freight
    let mut w = World::new(ctx, Kind::Widening);
    let r = w.record(&mut heap, quote).unwrap();
    // the tiers from the last: no tier needs a place that is not computed yet
    let mut bottom_up = World::new(ctx, Kind::Widening);
    for k in (0..tiers).rev() {
        let tier = Place {
            frame: quote.frame,
            expr: tier_exprs[k],
        };
        bottom_up.ensure(&mut heap, tier).unwrap();
    }
    let expected = bottom_up.record(&mut heap, quote).unwrap();
    assert!(Rep::same(&r.rep, &expected.rep));
    assert_eq!(r.reads.len(), expected.reads.len());
    // a flag that no request supplies may be `present`
    assert!(r.rep.is_top());
    // the runs of the step of a tier need the flag, the next tier and the freight, each once
    assert!(!w.asked_twice);
    for (k, expr) in tier_exprs.iter().enumerate().take(tiers - 1) {
        let tier = Place {
            frame: quote.frame,
            expr: *expr,
        };
        let id = w.id(tier).expect("room for a place");
        assert!(
            w.asked_peak[id] <= 3,
            "tier {}: {}",
            k + 1,
            w.asked_peak[id]
        );
    }
    let places = w.table.len();
    assert!(
        w.stack_peak <= places,
        "the stack held {} entries for {} places",
        w.stack_peak,
        places
    );
}

#[test]
fn a_new_place_pads_once_and_record_reads_preserve_the_reservation_prefix() {
    use crate::eval::outcome::same_place;
    use crate::eval::query::table::Record;
    use crate::eval::storage::Reservations;

    let mut exprs = Exprs::new();
    let price = num(&mut exprs, 18);
    let qty = num(&mut exprs, 3);
    let program = prepared(
        exprs,
        vec![def(vec![
            member(0, num_ty(), price),
            member(1, num_ty(), qty),
        ])],
        no_annotations(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&program, &request);
    let roots = ctx.root_places(&mut Heap::new());
    for kind in [Kind::Widening, Kind::Accepting] {
        Reservations::check_prefixes(|host| {
            let mut world = World::new(ctx, kind);
            for (id, &p) in roots.iter().enumerate() {
                match world.try_recall(p, host) {
                    Err(Halt::Stop(reason)) => return Err(reason),
                    Err(Halt::Need(q)) => assert!(same_place(p, q)),
                    Ok(_) => panic!("a new place has no finished record"),
                }
                let paid = host.sizes.len();
                assert_eq!(world.try_id(p, host)?, id);
                assert_eq!(host.sizes.len(), paid);
                assert_eq!(world.finished.len(), id + 1);
                assert_eq!(world.waiting.len(), id + 1);
                assert_eq!(world.prev.len(), id + 1);
                assert_eq!(world.asked.len(), id + 1);
                assert!(!world.finished[id]);
                assert!(!world.waiting[id]);
                assert!(world.asked[id].is_empty());
                let mut record = Record::empty();
                record.reads.insert(id);
                world.table.set(id, record);
                world.finished[id] = true;
                match world.try_recall(p, host) {
                    Err(Halt::Stop(reason)) => return Err(reason),
                    Err(Halt::Need(_)) => panic!("a finished place has a record"),
                    Ok(copy) => assert!(Record::same(&copy, world.table.record(id))),
                }
                if kind == Kind::Accepting {
                    world.prev[id].families.insert(id);
                    match world.try_late(p, host) {
                        Err(Halt::Stop(reason)) => return Err(reason),
                        Err(Halt::Need(_)) => panic!("a late read uses the previous round"),
                        Ok(copy) => assert!(Record::same(&copy, &world.prev[id])),
                    }
                    assert!(world.later.contains(id));
                }
            }
            assert_eq!(world.table.len(), 2);
            Ok(())
        });
    }
}

#[test]
fn a_finished_scalar_operand_does_not_allocate_for_its_dependencies() {
    use super::ReadBuffer;
    use crate::eval::storage::Reservations;

    let mut exprs = Exprs::new();
    let price = num(&mut exprs, 18);
    let qty = num(&mut exprs, 3);
    let total = exprs.intern(Node::Prim(Op::Mul, vec![price, qty]));
    let program = prepared(
        exprs,
        vec![def(vec![member(0, num_ty(), total)])],
        no_annotations(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&program, &request);
    for kind in [Kind::Widening, Kind::Accepting] {
        let mut heap = Heap::new();
        let root = ctx.root_places(&mut heap)[0];
        let mut world = World::new(ctx, kind);
        let id = world.ensure(&mut heap, root).unwrap();
        assert_eq!(world.table.record(id).reads.len(), 2);
        let mut host = Reservations {
            sizes: vec![13],
            grants: 1,
        };
        let Ok(rep) = host.operand(&mut world, root) else {
            panic!("reading a finished scalar must not request storage");
        };
        assert!(Rep::same(&rep, &world.table.record(id).rep));
        assert_eq!(host.sizes, [13]);
    }
}

#[test]
fn operand_reservations_follow_missing_and_cached_reads_in_order() {
    use crate::eval::outcome::same_place;
    use crate::eval::paths::Followed;
    use crate::eval::storage::Reservations;

    let mut exprs = Exprs::new();
    let yes = exprs.intern(Node::Boolean(true));
    let no = exprs.intern(Node::Boolean(false));
    let both = exprs.intern(Node::And(vec![yes, no]));
    let program = prepared(
        exprs,
        vec![def(vec![member(0, Ty::Elem(Elem::Boolean), both)])],
        no_annotations(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&program, &request);
    for kind in [Kind::Widening, Kind::Accepting] {
        for cached in [false, true] {
            Reservations::check_prefixes(|host| {
                let mut heap = Heap::new();
                let root = ctx.root_places(&mut heap)[0];
                let operands = [yes, no].map(|expr| Place {
                    frame: root.frame,
                    expr,
                });
                let mut world = World::new(ctx, kind);
                let id = world.try_id(root, host)?;
                for (i, operand) in operands.into_iter().enumerate() {
                    if !cached {
                        match super::try_step_of(
                            &mut world,
                            &mut heap,
                            id,
                            root,
                            Followed::new(),
                            host,
                        ) {
                            Err(Halt::Stop(reason)) => return Err(reason),
                            Err(Halt::Need(first)) => {
                                assert!(same_place(first, operand));
                                assert!(world.wanted.is_empty());
                                assert_eq!(world.asked[id].len(), i + 1);
                            }
                            Ok(_) => panic!("a conjunction still needs its next operand"),
                        }
                    }
                    world.ensure(&mut heap, operand)?;
                }
                let result = match super::try_step_of(
                    &mut world,
                    &mut heap,
                    id,
                    root,
                    Followed::new(),
                    host,
                ) {
                    Err(Halt::Stop(reason)) => return Err(reason),
                    Err(Halt::Need(_)) => panic!("both operands have records"),
                    Ok(result) => result,
                };
                for reads in [&world.asked[id], &result.reads] {
                    assert_eq!(reads.len(), 2);
                    assert!(same_place(reads[0], operands[0]));
                    assert!(same_place(reads[1], operands[1]));
                }
                Ok(())
            });
        }
    }
}

#[test]
fn accepting_projection_keeps_current_reads_and_schedules_the_possible_row() {
    use crate::eval::outcome::same_place;
    use crate::eval::paths::Followed;
    use crate::eval::query::table::{Parts, Record};
    use crate::eval::storage::Reservations;

    let mut exprs = Exprs::new();
    let rows = exprs.intern(Node::Given(1, None));
    let first = exprs.intern(Node::First(rows));
    let ty = Ty::Elem(Elem::Inst(vec![1]));
    let projected = exprs.intern(Node::Project(
        first,
        0,
        vec![1],
        Ty::Elem(Elem::Inst(vec![1])),
    ));
    let immediate = exprs.intern(Node::SelfInstance);
    let program = prepared(
        exprs,
        vec![
            def(vec![
                member(0, ty, projected),
                member(1, Ty::List(Elem::Row(1)), rows),
            ]),
            def(vec![member(0, Ty::Elem(Elem::Inst(vec![1])), immediate)]),
        ],
        no_annotations(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&program, &request);
    Reservations::check_prefixes(|host| {
        let mut world = World::new(ctx, Kind::Accepting);
        let mut heap = Heap::new();
        let root = ctx.root_places(&mut heap)[0];
        let id = world.try_id(root, host)?;
        let operand = Place {
            frame: root.frame,
            expr: first,
        };
        let source = world.try_id(operand, host)?;
        let concrete = key(&mut heap, &[Seg::Label(1), Seg::Position(1)]);
        let possible = row_path(&mut heap);
        let mut parts = Parts::empty();
        let mut members = Vec::new();
        for path in [concrete, possible] {
            let j = make_instance(&mut heap, 1, path, Vec::new());
            let value = value_inst(&mut heap, j);
            parts.insts.insert(value);
            let p = member_place(&mut heap, j, 0, immediate);
            let i = world.try_id(p, host)?;
            members.push((p, i));
            let mut record = Record::empty();
            record.rep = Rep::add(&heap, &record.rep, Outcome::Val(value));
            if path == concrete {
                world.table.set(i, record);
                world.finished[i] = true;
            } else {
                world.prev[i] = record;
            }
        }
        let mut record = Record::empty();
        record.rep = Rep::Top(parts);
        world.table.set(source, record);
        world.finished[source] = true;
        let result =
            match super::try_step_of(&mut world, &mut heap, id, root, Followed::new(), host) {
                Err(Halt::Stop(reason)) => return Err(reason),
                Err(Halt::Need(_)) => panic!("the possible row reads the preceding round"),
                Ok(result) => result,
            };
        assert_eq!(result.reads.len(), 2);
        assert!(same_place(result.reads[0], operand));
        assert!(same_place(result.reads[1], members[0].0));
        assert_eq!(world.later.items, [members[1].1]);
        assert!(result.rep.is_top());
        assert_eq!(
            result.rep.instances(),
            world.table.record(source).rep.instances()
        );
        let (rep, reads, pending) = match super::try_rule_inputs(&mut world, &result, host) {
            Ok(inputs) => inputs,
            Err(Halt::Stop(reason)) => return Err(reason),
            Err(Halt::Need(_)) => panic!("collecting step reads never demands a value"),
        };
        assert_eq!(reads.items, [source, members[0].1]);
        assert!(rep.is_top());
        assert_eq!(rep.instances(), result.rep.instances());
        assert!(pending.elems.is_empty());
        assert!(pending.families.is_empty());
        Ok(())
    });
}

#[test]
fn rule_reads_keep_first_use_order_across_index_growth_and_repeated_places() {
    use crate::eval::storage::Reservations;

    let mut exprs = Exprs::new();
    let members = (0..16)
        .map(|label| member(label, num_ty(), num(&mut exprs, 18)))
        .collect();
    let program = prepared(exprs, vec![def(members)], no_annotations());
    let request = Request::new();
    let ctx = Ctx::new(&program, &request);
    let roots = ctx.root_places(&mut Heap::new());
    assert_eq!(roots.len(), 16);
    for kind in [Kind::Widening, Kind::Accepting] {
        Reservations::check_prefixes(|host| {
            let mut world = World::new(ctx, kind);
            let mut ids = IdSet::try_new(host)?;
            let last = world.try_id(roots[15], host)?;
            assert_eq!(last, 0);
            let mut paid = None;
            for _ in 0..2 {
                match super::try_insert_ids(&mut world, &roots, &mut ids, host) {
                    Ok(()) => (),
                    Err(Halt::Stop(reason)) => return Err(reason),
                    Err(Halt::Need(_)) => panic!("collecting step reads never demands a value"),
                }
                assert_eq!(
                    ids.items,
                    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0]
                );
                assert_eq!(world.finished.len(), 16);
                if let Some(first) = paid {
                    assert_eq!(first, host.sizes.len());
                }
                paid = Some(host.sizes.len());
            }
            Ok(())
        });
    }
}

#[test]
fn repeated_amounts_preserve_factor_order_across_reservations() {
    use crate::eval::storage::Reservations;

    let mut exprs = Exprs::new();
    let size = num(&mut exprs, 1);
    let list = exprs.intern(Node::Given(0, None));
    let program = prepared(
        exprs,
        vec![unit_def(
            vec![member(
                0,
                Ty::List(Elem::Measure(Meas::Dimension(vec![(0, 1)]))),
                list,
            )],
            size,
        )],
        ranked(0, 0, 0),
    );
    let mut request = Request::new();
    let amount = request.add(ReqVal::Amount(
        rationals::from_i64(1),
        vec![ReqFactor {
            path: 0,
            measure: 0,
            unit: 0,
            exponent: 1,
        }],
    ));
    let items = request.add(ReqVal::List(vec![amount; 17]));
    let ctx = Ctx::new(&program, &request);
    let factors = Reservations::check_prefixes(|host| super::try_named(ctx, items, host));
    assert_eq!(factors, vec![(0, 0, 0); 17]);
    assert_eq!(
        super::try_named(ctx, items, &mut crate::plan::occurrences::Direct).unwrap(),
        factors
    );
}

#[test]
fn projected_instances_preserve_row_order_across_reservations() {
    use crate::eval::query::table::Parts;
    use crate::eval::storage::Reservations;

    let mut heap = Heap::new();
    let mut parts = Parts::empty();
    let mut expected = Vec::new();
    for row in (1..=17).rev() {
        let path = key(&mut heap, &[Seg::Label(1), Seg::Position(row)]);
        let j = make_instance(&mut heap, 1, path, Vec::new());
        parts.insts.insert(value_inst(&mut heap, j));
        expected.push(j);
    }
    let rep = Rep::Top(parts);
    let ids = Reservations::check_prefixes(|host| super::try_insts_of(&heap, &rep, host));
    assert_eq!(ids, expected);
    assert_eq!(super::insts_of(&heap, &rep), ids);
}
