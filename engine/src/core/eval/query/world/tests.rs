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
            }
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
                            out.insert(w.id(lp).expect("room for a place"));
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
    assert!(w.changes(&mut heap, size).unwrap());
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
