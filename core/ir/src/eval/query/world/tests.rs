//! The world against the rules of `QueryWorld.lean`.
//!
//! On programs where every place has finitely many outcomes and none has a `present` source, the
//! world is the least fixpoint of `MayOut.step` (the concrete `step` over every memo of outcomes the
//! places it reads may have), `MayRead'.step` and the rules of `ElemFrom` that apply without a
//! `present` source (`list`, `pass`, `member`, `head`, `tail`, `found`, `fallback`). `brute` runs that
//! fixpoint directly and the records of the world are compared with it, place by place.
//!
//! Programs with `Top` places, regions and the global reads are checked against what the rules give
//! by hand, among them the counterexamples of design revision 3 (scratchpad `q5`), with neutral
//! names.

use super::{Kind, Reached, World};
use crate::eval::cells::{
    element, frame_instance, instance_argument, instance_definition, instance_of_value,
    instance_path, list_len, make_frame, make_instance, member_place, path_push, value_inst,
};
use crate::eval::context::{Ctx, Prepared};
use crate::eval::heap::{Cell, Heap, Seg};
use crate::eval::outcome::{Entry, Memo, Outcome, Place, Stepped};
use crate::eval::query::canon::{path_of, zero_to_one};
use crate::eval::query::graph::{
    known_graph, leads_to_units, nameable_units, needed_graph, site_edges, KeyGraph, SegPat,
};
use crate::eval::query::machine::{close, Closure};
use crate::eval::query::table::{DepthTable, IdSet, Rep};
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

const DEEP: usize = 1000;

fn num_ty() -> Ty {
    Ty::Elem(Elem::Number)
}

fn amount_ty() -> Ty {
    Ty::Elem(Elem::Measure(Meas::Dimension(vec![(0, 1)])))
}

fn member(label: usize, ty: Ty, expr: usize) -> Member {
    Member {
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
            length: 1,
            total: 1,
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
}

fn num(e: &mut Exprs, n: i64) -> usize {
    e.intern(Node::Number(rationals::from_i64(n)))
}

fn key(heap: &mut Heap, segs: &[Seg]) -> usize {
    path_of(heap, segs)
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
    fn search(&mut self, ctx: Ctx, heap: &mut Heap, depths: &mut DepthTable, i: usize) -> bool {
        let p = self.places[i];
        let mut changed = false;
        let mut memo = Memo::new();
        let mut stack: Vec<(Place, Vec<Outcome>, usize)> = Vec::new();
        loop {
            let leaf = match step(ctx, heap, &memo, p, 0) {
                Stepped::Done(reads, o) => {
                    if depths.within(heap, o, DEEP) {
                        changed |= self.add_out(i, o);
                        for r in reads {
                            let j = self.id(r);
                            changed |= self.add_read(i, j);
                        }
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
    let mut depths = DepthTable::new();
    loop {
        let mut changed = false;
        let mut i = 0;
        while i < b.places.len() {
            changed |= b.search(ctx, heap, &mut depths, i);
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
    let mut w = World::new(ctx, Kind::Widening, 4, DEEP);
    for i in 0..b.places.len() {
        let p = b.places[i];
        let r = w.record(heap, p);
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
        assert_eq!(
            r.reads.len(),
            b.reads[i].len(),
            "reads of ({}, {})",
            p.frame,
            p.expr
        );
        for j in &b.reads[i] {
            let id = w.id(b.places[*j]);
            assert!(r.reads.contains(id), "a read of ({}, {})", p.frame, p.expr);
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
    let mut w = World::new(ctx, Kind::Widening, 4, DEEP);
    let r = w.record(&mut heap, roots[8]);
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
    let mut w = World::new(ctx, Kind::Widening, 4, DEEP);
    w.ensure(&mut heap, roots[3]);
    let ea = Place {
        frame: roots[2].frame,
        expr: name0,
    };
    let eb = Place {
        frame: roots[2].frame,
        expr: name1,
    };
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
    let mut w = World::new(ctx, Kind::Widening, 4, DEEP);
    let r = w.record(&mut heap, roots[2]);
    assert_eq!(r.elems.len(), 2);
    assert!(!r.rep.is_top());
}

// ---------------------------------------------------------------------------------------------
// Top places and regions

/// The root holds `rows` and `others`, lists of rows of the definition `1` with no fallback, and
/// `total`, a map over `rows`; the rows have `x := 3` and `me := self`.
fn region_program() -> (Prepared, [usize; 4]) {
    let mut e = Exprs::new();
    let n3 = num(&mut e, 3);
    let rows = e.intern(Node::Given(0, None));
    let others = e.intern(Node::Given(2, None));
    let name0 = e.intern(Node::Name(0));
    let b0 = e.intern(Node::Binder(0));
    let px = e.intern(Node::Project(b0, 0, vec![1], num_ty()));
    let total = e.intern(Node::Map(name0, px));
    let me = e.intern(Node::SelfInstance);
    let p = prepared(
        e,
        vec![
            def(vec![
                member(0, Ty::List(Elem::Row(1)), rows),
                member(1, Ty::List(Elem::Number), total),
                member(2, Ty::List(Elem::Row(1)), others),
            ]),
            def(vec![
                member(0, num_ty(), n3),
                member(1, Ty::Elem(Elem::Inst(vec![1])), me),
            ]),
        ],
        no_annotations(),
    );
    (p, [name0, b0, px, me])
}

#[test]
fn a_list_that_may_change_and_its_unknown_element() {
    let (p, [name0, b0, px, _]) = region_program();
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Widening, 4, DEEP);
    // rows: Supplied (shape, the row at the position 0), opened: Top; RowsGiven, so no family
    let rows = w.record(&mut heap, roots[0]);
    assert!(rows.rep.is_top());
    assert!(rows.global);
    assert!(rows.families.is_empty());
    assert_eq!(rows.elems.len(), 1);
    let r0 = key(&mut heap, &[Seg::Label(0), Seg::Position(0)]);
    let row = make_instance(&mut heap, 1, r0, Vec::new());
    let rv = value_inst(&mut heap, row);
    let rt = crate::eval::cells::thunk_ready(&mut heap, rv);
    assert!(rows.elems.contains(rt));
    // total: map of a list that changes: changing, listOf, body, ElemFrom.map, its own family
    let total = w.record(&mut heap, roots[1]);
    assert!(total.rep.is_top());
    assert!(w.changes(
        &mut heap,
        Place {
            frame: roots[1].frame,
            expr: name0
        }
    ));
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
    let body_id = w.id(body);
    let list_id = w.id(list);
    assert_eq!(total.reads.len(), 2);
    assert!(total.reads.contains(body_id) && total.reads.contains(list_id));
    let body_thunk = crate::eval::cells::thunk_pending(&mut heap, px, bf);
    assert!(total.elems.contains(body_thunk));
    let total_id = w.id(roots[1]);
    assert!(total.families.contains(total_id));
    // the unknown element: Top, with the row the list may hold; it reads no place
    let el = w.record(
        &mut heap,
        Place {
            frame: bf,
            expr: b0,
        },
    );
    match &el.rep {
        Rep::Top(parts) => {
            assert_eq!(parts.insts.len(), 1);
            assert!(parts.insts.contains(rv));
        }
        _ => panic!("the unknown element is Top"),
    }
    assert!(el.reads.is_empty());
    // the projection of the element: Top (projectNone), and the member of the row: 3
    let pr = w.record(&mut heap, body);
    assert!(pr.rep.is_top());
    let xp = member_place(&mut heap, row, 0, ctx.member_expr(1, 0).unwrap());
    let xid = w.id(xp);
    assert!(pr.reads.contains(xid));
    let x = w.record(&mut heap, xp);
    assert!(matches!(x.rep, Rep::Single(_)));
}

#[test]
fn roots_of_one_class_share_a_record() {
    let (p, [_, _, _, me]) = region_program();
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Widening, 4, DEEP);
    w.record(&mut heap, roots[0]);
    w.record(&mut heap, roots[2]);
    let ka = key(&mut heap, &[Seg::Label(0), Seg::Position(0)]);
    let kb = key(&mut heap, &[Seg::Label(2), Seg::Position(0)]);
    let ra = make_instance(&mut heap, 1, ka, Vec::new());
    let rb = make_instance(&mut heap, 1, kb, Vec::new());
    let mea = member_place(&mut heap, ra, 1, me);
    let meb = member_place(&mut heap, rb, 1, me);
    let a = w.record(&mut heap, mea);
    let b = w.record(&mut heap, meb);
    let ida = w.id(mea);
    let idb = w.id(meb);
    // one class: the record of the second is that of the first, swapped back
    assert_eq!(w.canonical(ida), Some(ida));
    assert_eq!(w.canonical(idb), Some(ida));
    assert_eq!(w.swaps_of(idb).len(), 1);
    let va = value_inst(&mut heap, ra);
    let vb = value_inst(&mut heap, rb);
    match (&a.rep, &b.rep) {
        (Rep::Plain(false, pa), Rep::Plain(false, pb)) => {
            assert!(pa.insts.contains(va) && pa.insts.len() == 1);
            assert!(pb.insts.contains(vb) && pb.insts.len() == 1);
        }
        _ => panic!("self is its instance"),
    }
}

// ---------------------------------------------------------------------------------------------
// The global reads by brute force

/// The global reads of a member at concrete places: every instance that `AInstanceAt` reaches,
/// walked one by one (exponential in the rows limit in general), with the reads on the ways to it.
fn brute_globals(w: &mut World, heap: &mut Heap, d: usize, l: usize) -> IdSet {
    loop {
        match brute_globals_of(w, heap, d, l) {
            Ok(x) => return x,
            Err(q) => {
                w.ensure(heap, q);
            }
        }
    }
}

fn brute_globals_of(w: &mut World, heap: &mut Heap, d: usize, l: usize) -> Result<IdSet, Place> {
    let ctx = w.ctx;
    let units = nameable_units(ctx, d, l);
    let leads = leads_to_units(&site_edges(ctx), &units);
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
            let one = zero_to_one(heap, path);
            let site = ctx.site(heap, one);
            if let Some(sd) = site {
                for u in &units {
                    if u.0 == sd {
                        let frame = make_frame(heap, i, None);
                        let expr = ctx.size_of_expr(u.1, u.2);
                        out.insert_all(&s.reads);
                        out.insert(w.id(Place { frame, expr }));
                    }
                }
            }
            for entry in &ctx.tables.application_of.entries {
                if entry.key.0 == def {
                    next.extend(w.app_children(heap, s, entry.key.1)?);
                }
            }
            let dm = ctx.definition(def).unwrap();
            for (mi, m) in dm.members.iter().enumerate() {
                if ctx.member_index(def, m.label) != Some(mi) {
                    continue;
                }
                if let Some(lp) = w.rows_place(heap, i, m.label) {
                    if let (Some(_), Some(f)) = (site, Ctx::row_definition(&m.ty)) {
                        if leads[f] && ctx.is_given(m) {
                            out.insert_all(&s.reads);
                            out.insert(w.id(lp));
                        }
                    }
                    next.extend(w.row_children(heap, s, m.label, None)?);
                }
            }
        }
        level = next;
    }
    Ok(out)
}

/// The places the global reads of a member stand for, checked against the brute walk.
fn concrete_globals(w: &mut World, heap: &mut Heap, d: usize, l: usize) -> IdSet {
    let expanded = w.global_places(heap, d, l);
    let brute = brute_globals(w, heap, d, l);
    assert_eq!(expanded.len(), brute.len(), "global reads of ({d}, {l})");
    for id in &brute.items {
        assert!(expanded.contains(*id), "a global read of ({d}, {l})");
    }
    expanded
}

// ---------------------------------------------------------------------------------------------
// The counterexamples of revision 3, with neutral names

/// The root has `a` (a list of rows of `1`, with a fallback when `a_fallback`) and `b` (no
/// fallback); the definition `1` has the unit `0` of the measure `0` and `g`, an amount with a
/// fallback, ranked above the unit.
fn two_lists(a_fallback: bool) -> (Prepared, usize) {
    let mut e = Exprs::new();
    let se = num(&mut e, 100);
    let fg = num(&mut e, 1);
    let fa = e.intern(Node::List(Vec::new(), Elem::Row(1)));
    let a = e.intern(Node::Given(0, if a_fallback { Some(fa) } else { None }));
    let b = e.intern(Node::Given(1, None));
    let g = e.intern(Node::Given(0, Some(fg)));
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
fn a_root_that_is_not_reached_is_a_class_of_its_own() {
    // RenameRegionCex: `a` has a fallback, so nothing reaches its row at the position 0
    let (p, g) = two_lists(true);
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let mut w = World::new(ctx, Kind::Accepting, 4, DEEP);
    let (ga, sa) = row_places(ctx, &mut heap, 1, &[Seg::Label(0), Seg::Position(0)], g);
    let (gb, sb) = row_places(ctx, &mut heap, 1, &[Seg::Label(1), Seg::Position(0)], g);
    let ra = w.record(&mut heap, ga);
    let rb = w.record(&mut heap, gb);
    let ida = w.id(ga);
    let idb = w.id(gb);
    assert_eq!(w.canonical(ida), Some(ida));
    assert_eq!(w.canonical(idb), Some(idb));
    assert!(ra.global && rb.global);
    let global = concrete_globals(&mut w, &mut heap, 1, 0);
    let sa_id = w.id(sa);
    let sb_id = w.id(sb);
    assert!(global.contains(sb_id));
    assert!(!global.contains(sa_id));
}

#[test]
fn a_root_reached_through_an_unreached_owner_is_a_class_of_its_own() {
    // RenameRegionCex2: the roots [a,0,b,0] and [c,0,b,0]; `a` has a fallback, `c` not
    let mut e = Exprs::new();
    let se = num(&mut e, 100);
    let fg = num(&mut e, 1);
    let fa = e.intern(Node::List(Vec::new(), Elem::Row(1)));
    let a = e.intern(Node::Given(0, Some(fa)));
    let c = e.intern(Node::Given(1, None));
    let b = e.intern(Node::Given(0, None));
    let g = e.intern(Node::Given(0, Some(fg)));
    let p = prepared(
        e,
        vec![
            def(vec![
                member(0, Ty::List(Elem::Row(1)), a),
                member(1, Ty::List(Elem::Row(1)), c),
            ]),
            def(vec![member(0, Ty::List(Elem::Row(2)), b)]),
            unit_def(vec![member(0, amount_ty(), g)], se),
        ],
        ranked(2, 0, 2),
    );
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let mut w = World::new(ctx, Kind::Accepting, 4, DEEP);
    let k1 = [
        Seg::Label(0),
        Seg::Position(0),
        Seg::Label(0),
        Seg::Position(0),
    ];
    let k2 = [
        Seg::Label(1),
        Seg::Position(0),
        Seg::Label(0),
        Seg::Position(0),
    ];
    let (g1, s1) = row_places(ctx, &mut heap, 2, &k1, g);
    let (g2, s2) = row_places(ctx, &mut heap, 2, &k2, g);
    w.record(&mut heap, g1);
    w.record(&mut heap, g2);
    let id1 = w.id(g1);
    let id2 = w.id(g2);
    assert_eq!(w.canonical(id1), Some(id1));
    assert_eq!(w.canonical(id2), Some(id2));
    let global = concrete_globals(&mut w, &mut heap, 2, 0);
    let s1_id = w.id(s1);
    let s2_id = w.id(s2);
    assert!(global.contains(s2_id));
    assert!(!global.contains(s1_id));
}

#[test]
fn the_global_reads_are_a_set_the_swap_maps_onto_itself() {
    // OpenReadFixedCex: no fallback on either list, both roots reached, one class
    let (p, g) = two_lists(false);
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let mut w = World::new(ctx, Kind::Accepting, 4, DEEP);
    let (ga, sa) = row_places(ctx, &mut heap, 1, &[Seg::Label(0), Seg::Position(0)], g);
    let (gb, sb) = row_places(ctx, &mut heap, 1, &[Seg::Label(1), Seg::Position(0)], g);
    let ra = w.record(&mut heap, ga);
    let rb = w.record(&mut heap, gb);
    let ida = w.id(ga);
    let idb = w.id(gb);
    assert_eq!(w.canonical(idb), Some(ida));
    assert!(ra.global && rb.global);
    assert!(rb.rep.is_top());
    let global = concrete_globals(&mut w, &mut heap, 1, 0);
    let sa_id = w.id(sa);
    let sb_id = w.id(sb);
    assert!(global.contains(sa_id) && global.contains(sb_id));
    // kept as one canonical place, with an edge for each root
    let kept = w.global_reads(&mut heap, 1, 0);
    assert!(kept.places.contains(sa_id) && !kept.places.contains(sb_id));
    let ka = key(&mut heap, &[Seg::Label(0), Seg::Position(0)]);
    let kb = key(&mut heap, &[Seg::Label(1), Seg::Position(0)]);
    assert!(kept.edges.contains(&(0, ka, ka)) && kept.edges.contains(&(0, kb, ka)));
    // the read of the size of each row is a global read of `g` of either row, not its own read
    assert!(!ra.reads.contains(sa_id) && !rb.reads.contains(sb_id));
}

#[test]
fn the_global_walk_reuses_the_first_row_instance_without_renaming_cells() {
    let (p, g) = two_lists(false);
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let mut w = World::new(ctx, Kind::Widening, 4, DEEP);
    let (first, size) = row_places(ctx, &mut heap, 1, &[Seg::Label(0), Seg::Position(0)], g);
    let rep = instance_path(&heap, frame_instance(&heap, first.frame));
    let other = key(&mut heap, &[Seg::Label(1), Seg::Position(0)]);
    let global = w.global_reads(&mut heap, 1, 0);
    assert_eq!(global.edges, vec![(0, rep, rep), (0, other, rep)]);
    let roots = ctx.root_places(&mut heap);
    assert_eq!(
        global.places.items,
        vec![w.id(roots[0]), w.id(roots[1]), w.id(size)]
    );
    assert_eq!(w.renamer.memo_len(), 0);
    let cached = w.global_reads(&mut heap, 1, 0);
    assert_eq!(cached.edges, global.edges);
    assert_eq!(cached.places.items, global.places.items);
    assert_eq!(w.renamer.memo_len(), 0);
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
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Widening, 4, DEEP);
    let r = w.record(&mut heap, roots[0]);
    assert!(r.rep.is_top());
    assert!(!r.global);
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let sf = make_frame(&mut heap, root, None);
    let size = Place {
        frame: sf,
        expr: ctx.size_of_expr(0, 0),
    };
    let sid = w.id(size);
    assert!(r.reads.contains(sid));
    assert!(w.changes(&mut heap, size));
    assert!(w.record(&mut heap, roots[1]).global);
}

#[test]
fn the_global_walk_reads_no_place_off_a_way_to_a_unit() {
    // the root has `a`, a list of rows of `1` (the unit `0` of the measure `0`, and `g`, ranked
    // above it), `o`, an application of `2`, and `b`, a list of rows of `2`; no unit is of `2`
    let mut e = Exprs::new();
    let se = num(&mut e, 100);
    let fg = num(&mut e, 1);
    let n3 = num(&mut e, 3);
    let a = e.intern(Node::Given(0, None));
    let o = e.intern(Node::Apply(2, 0, Vec::new()));
    let b = e.intern(Node::Given(2, None));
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
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let mut w = World::new(ctx, Kind::Accepting, 4, DEEP);
    let global = w.global_reads(&mut heap, 1, 0);
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    // the list `a` leads to the unit and is read
    let af = make_frame(&mut heap, root, Some(0));
    let ap = Place { frame: af, expr: a };
    let aid = w
        .table
        .id_of(ap)
        .expect("the list of rows of the unit is read");
    assert!(global.places.contains(aid));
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
    // what the global reads stand for is what the brute walk reaches
    concrete_globals(&mut w, &mut heap, 1, 0);
}

// ---------------------------------------------------------------------------------------------
// Growth in the rows limit

/// The root has `r`, a list of rows of `1`; a row has `a` and `b`, lists of rows of `1`, and `g`,
/// an amount ranked above the unit `0` of the row, none with a fallback (design 0.3.1).
fn two_recursive_lists() -> Prepared {
    let mut e = Exprs::new();
    let se = num(&mut e, 100);
    let r = e.intern(Node::Given(0, None));
    let a = e.intern(Node::Given(0, None));
    let b = e.intern(Node::Given(1, None));
    let g = e.intern(Node::Given(2, None));
    prepared(
        e,
        vec![
            def(vec![member(0, Ty::List(Elem::Row(1)), r)]),
            unit_def(
                vec![
                    member(0, Ty::List(Elem::Row(1)), a),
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
fn global_reads_grow_polynomially_in_the_rows_limit() {
    let p = two_recursive_lists();
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut counts = Vec::new();
    let mut n = 1;
    while n <= 10 {
        let mut heap = Heap::new();
        let mut w = World::new(ctx, Kind::Accepting, n, DEEP);
        let g = w.global_reads(&mut heap, 1, 2);
        let places = w.table.len();
        eprintln!(
            "N={n} global places={} edges={} world places={places} cells={}",
            g.places.len(),
            g.edges.len(),
            heap.cells.len()
        );
        // what they stand for is what the brute walk reaches, while that is small
        if n <= 5 {
            concrete_globals(&mut w, &mut heap, 1, 2);
        }
        counts.push(g.places.len() + g.edges.len() + places);
        n += 1;
    }
    // c at N = 1, and the count at N = 10 at most c N^2
    let c = counts[0];
    assert!(counts[9] <= c * 100, "counts {counts:?}");
}

// ---------------------------------------------------------------------------------------------
// The stack of `ensure`

/// The quote of a shipment priced in tiers (rd-run-4, with `r = 1`): one member `quote` whose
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
    let mut w = World::new(ctx, Kind::Widening, 4, DEEP);
    let r = w.record(&mut heap, quote);
    // the tiers from the last: no tier needs a place that is not computed yet
    let mut bottom_up = World::new(ctx, Kind::Widening, 4, DEEP);
    for k in (0..tiers).rev() {
        let tier = Place {
            frame: quote.frame,
            expr: tier_exprs[k],
        };
        bottom_up.ensure(&mut heap, tier);
    }
    let expected = bottom_up.record(&mut heap, quote);
    assert!(Rep::same(&r.rep, &expected.rep));
    assert_eq!(r.reads.len(), expected.reads.len());
    // a flag that no request supplies may be `present`
    assert!(r.rep.is_top());
    // the runs of the step of a tier need the flag, the next tier and the freight, each once:
    // within `rd` of a choose of one branch, its three parts (`plan/room.rs`, `reads`)
    assert!(!w.asked_twice);
    for (k, expr) in tier_exprs.iter().enumerate().take(tiers - 1) {
        let tier = Place {
            frame: quote.frame,
            expr: *expr,
        };
        let id = w.id(tier);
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

// ---------------------------------------------------------------------------------------------
// The ids of the place table

/// Two lists of rows `a` and `b` of the item definition `1`, whose lists of rows `k1` and `k2` are
/// of the line definition `2` (`x = 3`, `y = x`), and `u = s + t` with `s` the `y` of the first
/// line of `k2` of the first item of `a` and `t` the `y` of the first line of `k1` of the first
/// item of `b`. The first item of `a` and its first line of `k2` are met first, so the first line
/// of `k1` of the first item of `b` is two swaps from its canonical place (scratchpad `q5`,
/// c10_split.md lc-run-4).
fn two_swap_program() -> Prepared {
    let mut e = Exprs::new();
    // root 0: a (0), b (1), s (2), t (3), u (4)
    let a = e.intern(Node::Given(0, None));
    let b = e.intern(Node::Given(1, None));
    let name_a = e.intern(Node::Name(0));
    let name_b = e.intern(Node::Name(1));
    let first_a = e.intern(Node::First(name_a));
    let first_b = e.intern(Node::First(name_b));
    let k2_of_a = e.intern(Node::Project(first_a, 1, vec![1], Ty::List(Elem::Row(2))));
    let k1_of_b = e.intern(Node::Project(first_b, 0, vec![1], Ty::List(Elem::Row(2))));
    let line_a = e.intern(Node::First(k2_of_a));
    let line_b = e.intern(Node::First(k1_of_b));
    let s = e.intern(Node::Project(line_a, 1, vec![2], num_ty()));
    let t = e.intern(Node::Project(line_b, 1, vec![2], num_ty()));
    let u = e.intern(Node::Prim(Op::Add, vec![s, t]));
    // 1 (item): k1 (0), k2 (1)
    let k1 = e.intern(Node::Given(0, None));
    let k2 = e.intern(Node::Given(1, None));
    // 2 (line): x (0) = 3, y (1) = x
    let three = num(&mut e, 3);
    let y = e.intern(Node::Name(0));
    prepared(
        e,
        vec![
            def(vec![
                member(0, Ty::List(Elem::Row(1)), a),
                member(1, Ty::List(Elem::Row(1)), b),
                member(2, num_ty(), s),
                member(3, num_ty(), t),
                member(4, num_ty(), u),
            ]),
            def(vec![
                member(0, Ty::List(Elem::Row(2)), k1),
                member(1, Ty::List(Elem::Row(2)), k2),
            ]),
            def(vec![member(0, num_ty(), three), member(1, num_ty(), y)]),
        ],
        no_annotations(),
    )
}

/// The ids of the table that are none of: a place with a canonical place decided (a canonical
/// place, or a place asked for), a read or a family of a record (of a canonical place, or the final
/// image of one materialized).
fn ids_of_no_kind(w: &World) -> Vec<usize> {
    let n = w.table.len();
    let mut kind = vec![false; n];
    let mut i = 0;
    while i < n {
        if w.canon[i].is_some() {
            kind[i] = true;
        }
        if w.finished[i] {
            let r = w.table.record(i);
            for id in r.reads.items.iter().chain(r.families.items.iter()) {
                kind[*id] = true;
            }
        }
        i += 1;
    }
    (0..n).filter(|i| !kind[*i]).collect()
}

/// A key graph as text: its nodes, its edges in order, its ends.
fn graph_text(g: &KeyGraph) -> String {
    let mut out = format!("nodes {};", g.nodes);
    for (from, p, to) in &g.edges {
        let part = match p {
            SegPat::Label(l) => format!("label {}", l),
            SegPat::Application(n) => format!("application {}", n),
            SegPat::Positions(i, j) => format!("positions {}..{}", i, j),
            SegPat::AnyPosition => "any position".to_string(),
        };
        out.push_str(&format!(" {} -{}-> {};", from, part, to));
    }
    out.push_str(&format!(" ends {:?}", g.ends));
    out
}

#[test]
fn only_the_final_images_of_a_materialized_place_get_ids() {
    let p = two_swap_program();
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let roots = ctx.root_places(&mut heap);
    let u = roots[4];
    // as `query` runs
    let mut w = World::new(ctx, Kind::Widening, 4, DEEP);
    let pending = close(&mut w, &mut heap, u, Closure::Pending);
    let needed = needed_graph(&heap, &pending);
    let reaches = close(&mut w, &mut heap, u, Closure::Reaches);
    let known = known_graph(&mut w, &mut heap, &reaches);
    let no_kind = ids_of_no_kind(&w);
    assert!(
        no_kind.is_empty(),
        "ids of no kind {:?} of {}",
        no_kind,
        w.table.len()
    );
    // the place two swaps from its canonical place: the y of the first line of k1 of the first
    // item of b, canonical the y of the first line of k2 of the first item of a
    let line_at = |heap: &mut Heap, segs: &[Seg], l: usize, expr: usize| {
        let k = key(heap, segs);
        let i = make_instance(heap, 2, k, Vec::new());
        member_place(heap, i, l, expr)
    };
    let (x_expr, y_expr) = match &ctx.program.definitions[2].members[..] {
        [x, y] => (x.expr, y.expr),
        _ => panic!("BUG: the line has two members"),
    };
    let a_k2 = [
        Seg::Label(0),
        Seg::Position(0),
        Seg::Label(1),
        Seg::Position(0),
    ];
    let a_k1 = [
        Seg::Label(0),
        Seg::Position(0),
        Seg::Label(0),
        Seg::Position(0),
    ];
    let b_k1 = [
        Seg::Label(1),
        Seg::Position(0),
        Seg::Label(0),
        Seg::Position(0),
    ];
    let y_b_k1 = line_at(&mut heap, &b_k1, 1, y_expr);
    let y_a_k2 = line_at(&mut heap, &a_k2, 1, y_expr);
    let x_b_k1 = line_at(&mut heap, &b_k1, 0, x_expr);
    let x_a_k1 = line_at(&mut heap, &a_k1, 0, x_expr);
    let id_y_b_k1 = w.table.id_of(y_b_k1).expect("y of [b,0,k1,0] has an id");
    let id_y_a_k2 = w.table.id_of(y_a_k2).expect("y of [a,0,k2,0] has an id");
    let id_x_b_k1 = w.table.id_of(x_b_k1).expect("x of [b,0,k1,0] has an id");
    assert_eq!(w.swaps_of(id_y_b_k1).len(), 2);
    assert_eq!(w.canonical(id_y_b_k1), Some(id_y_a_k2));
    assert!(w.table.record(id_y_b_k1).reads.contains(id_x_b_k1));
    // the halfway image, x of [a,0,k1,0], is never needed
    assert!(w.table.id_of(x_a_k1).is_none());
    // the answer, the same as when the halfway images got ids: a, b, k1 of an item of b and k2 of
    // an item of a are needed, nothing is known
    assert_eq!(
        graph_text(&needed),
        "nodes 6; 3 -any position-> 1; 0 -label 1-> 3; 4 -any position-> 2; 0 -label 0-> 4; \
         1 -label 0-> 5; 0 -label 1-> 5; 2 -label 1-> 5; 0 -label 0-> 5; ends [5]"
    );
    assert_eq!(graph_text(&known), "nodes 1; ends []");
}
