//! The demand machine against the Lean definitions.
//!
//! `Reaches` and `Pending` (`QueryWorld.lean`) are computed by brute force: the closure of the reads of
//! the records of the world (`MayRead'`) and of the global reads, through places that may be
//! `present` for `Pending`. The places and the keys of the `given`s are compared with the closure of
//! the machine.
//!
//! `RequiredByForm` (`Query.lean`) is computed by brute force as the least fixpoint of its rules, iterated
//! over the concrete places the rules meet, and compared with `required`; the expected keys are also
//! given by hand.

use super::{close, required, Closed, Closure, RequiredKeys};
use crate::eval::cells::{
    frame_instance, instance_argument, instance_definition, instance_path, make_instance,
    member_place, path_of_prefix, path_push, path_segments,
};
use crate::eval::context::{Ctx, Prepared};
use crate::eval::heap::{Heap, Seg};
use crate::eval::outcome::Place;
use crate::eval::query::astep::row_path;
use crate::eval::query::machine::strict_parts;
use crate::eval::query::world::{Kind, World};
use crate::eval::request::{ReqFactor, ReqVal, Request};
use crate::ir::annotations::{AnnNode, Annotations, MemberAnn, UnitRank};
use crate::ir::program::{
    Argument, Branch, Definition, Exprs, MeasureDecl, Member, Node, Program, Table, UnitRow,
};
use crate::ir::syntax::{Elem, Meas, Op, Ty};
use crate::math::rationals;

fn bool_ty() -> Ty {
    Ty::Elem(Elem::Boolean)
}

fn rows_ty() -> Ty {
    Ty::List(Elem::Row(1))
}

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
// Reaches and Pending by brute force

/// The closure, as world place ids, in the order first met.
pub(crate) fn brute_close(
    w: &mut World,
    heap: &mut Heap,
    entry: Place,
    closure: Closure,
) -> Vec<usize> {
    let follows = |w: &mut World, heap: &mut Heap, q: Place| match closure {
        Closure::Reaches => true,
        Closure::Pending => w.record(heap, q).unwrap().rep.is_top(),
    };
    let mut seen: Vec<usize> = Vec::new();
    if follows(w, heap, entry) {
        seen.push(w.id(entry).expect("room for a place"));
    }
    let mut k = 0;
    while k < seen.len() {
        let p = w.table.place(seen[k]);
        let r = w.record(heap, p).unwrap();
        let mut next: Vec<usize> = w.reads_of(seen[k]).items;
        if r.global {
            let (d, l) = match &w.ctx.program.exprs.nodes[p.expr] {
                Node::Given(l, _) => (instance_definition(heap, frame_instance(heap, p.frame)), *l),
                _ => panic!("a place with global reads is a given"),
            };
            next.extend(w.global_reads(heap, d, l).unwrap().items);
        }
        for id in next {
            let q = w.table.place(id);
            if !seen.contains(&id) && follows(w, heap, q) {
                seen.push(id);
            }
        }
        k += 1;
    }
    seen
}

/// The keys of the `given`s that no argument binds among places.
fn given_keys(w: &mut World, heap: &mut Heap, ids: &[usize]) -> Vec<usize> {
    let mut out = Vec::new();
    for id in ids {
        let p = w.table.place(*id);
        if let Node::Given(l, _) = w.ctx.program.exprs.nodes[p.expr] {
            let i = frame_instance(heap, p.frame);
            if instance_argument(heap, i, l).is_none() {
                let k = path_push(heap, instance_path(heap, i), Seg::Label(l));
                if !out.contains(&k) {
                    out.push(k);
                }
            }
        }
    }
    out
}

fn same_sets(a: &[usize], b: &[usize]) -> bool {
    a.len() == b.len() && a.iter().all(|x| b.contains(x))
}

/// The machine and the brute force agree on an entry, for both closures. The keys of the pending
/// `given`s.
fn check_closures(w: &mut World, heap: &mut Heap, entry: Place) -> (Closed, Closed) {
    let mut out = Vec::new();
    for closure in [Closure::Reaches, Closure::Pending] {
        let cl = close(w, heap, entry, closure).unwrap();
        let brute = brute_close(w, heap, entry, closure);
        let keys = keys_of(heap, &cl, false);
        assert!(same_sets(&cl.places.items, &brute), "places of the closure");
        let bkeys = given_keys(w, heap, &brute);
        assert!(same_sets(&keys, &bkeys), "keys of the givens");
        out.push(cl);
    }
    let pending = out.pop().unwrap();
    let reaches = out.pop().unwrap();
    (reaches, pending)
}

/// The keys of the `given`s of a closure, without a fallback when `open`.
fn keys_of(heap: &mut Heap, cl: &Closed, open: bool) -> Vec<usize> {
    let mut out = Vec::new();
    for g in &cl.givens {
        if open && g.fallback {
            continue;
        }
        let k = path_push(heap, g.instance, Seg::Label(g.label));
        if !out.contains(&k) {
            out.push(k);
        }
    }
    out
}

/// A set of keys is the set of keys of some parts.
fn same_keys(a: &[usize], b: &[Vec<Seg>], heap: &mut Heap) -> bool {
    let ids: Vec<usize> = b.iter().map(|segs| key(heap, segs)).collect();
    same_sets(a, &ids)
}

// ---------------------------------------------------------------------------------------------
// The required keys by brute force

#[derive(Clone, PartialEq, Debug)]
pub(crate) enum Ks {
    All,
    Keys(Vec<usize>),
}

fn uni(a: &Ks, b: &Ks) -> Ks {
    match (a, b) {
        (Ks::Keys(x), Ks::Keys(y)) => {
            let mut s = x.clone();
            for k in y {
                if !s.contains(k) {
                    s.push(*k);
                }
            }
            Ks::Keys(s)
        }
        _ => Ks::All,
    }
}

fn int(a: &Ks, b: &Ks) -> Ks {
    match (a, b) {
        (Ks::All, x) | (x, Ks::All) => x.clone(),
        (Ks::Keys(x), Ks::Keys(y)) => {
            Ks::Keys(x.iter().filter(|k| y.contains(k)).copied().collect())
        }
    }
}

pub(crate) fn same_ks(a: &Ks, b: &Ks) -> bool {
    match (a, b) {
        (Ks::All, Ks::All) => true,
        (Ks::Keys(x), Ks::Keys(y)) => same_sets(x, y),
        _ => false,
    }
}

/// The sets of the places met so far, and the places met first now.
struct Snapshot {
    places: Vec<Place>,
    sets: Vec<Ks>,
    met: Vec<Place>,
}

impl Snapshot {
    /// The set of a place so far: none for a place met first.
    fn get(&mut self, q: Place) -> Ks {
        match self
            .places
            .iter()
            .position(|x| x.frame == q.frame && x.expr == q.expr)
        {
            Some(i) => self.sets[i].clone(),
            None => {
                self.met.push(q);
                Ks::Keys(Vec::new())
            }
        }
    }
}

/// The set of a place by the rules of `RequiredByForm` from the sets of the places they need.
fn required_rule(w: &mut World, heap: &mut Heap, p: Place, snap: &mut Snapshot) -> Ks {
    let ctx = w.ctx;
    let node = &ctx.program.exprs.nodes[p.expr];
    let i = frame_instance(heap, p.frame);
    let pend = |heap: &Heap, t: usize| match heap.cells[t] {
        crate::eval::heap::Cell::Pending(e, f) => Some(Place { frame: f, expr: e }),
        _ => None,
    };
    let at = |e: usize| Place {
        frame: p.frame,
        expr: e,
    };
    let mut acc = Ks::Keys(Vec::new());
    match node {
        Node::Given(l, fb) => match instance_argument(heap, i, *l) {
            Some(t) => {
                if let Some(q) = pend(heap, t) {
                    acc = uni(&acc, &snap.get(q));
                }
            }
            None => {
                let path = instance_path(heap, i);
                if fb.is_none() {
                    acc = uni(&acc, &Ks::Keys(vec![path_push(heap, path, Seg::Label(*l))]));
                }
            }
        },
        Node::Name(l) => {
            if let Some(m) = ctx.member(instance_definition(heap, i), *l) {
                let q = member_place(heap, i, *l, m.expr);
                acc = uni(&acc, &snap.get(q));
            }
        }
        Node::Binder(k) => {
            let pos = crate::eval::cells::frame_positions(heap, p.frame);
            if let Some(t) = crate::eval::cells::frame_binder(heap, p.frame, *k) {
                if pos[*k] != 0 {
                    if let Some(q) = pend(heap, t) {
                        acc = uni(&acc, &snap.get(q));
                    }
                }
            }
        }
        Node::And(es) | Node::Or(es) if !es.is_empty() => {
            let mut all = Ks::All;
            for e in es {
                all = int(&all, &snap.get(at(*e)));
            }
            acc = uni(&acc, &all);
        }
        Node::Choose(d, bs, _) => {
            // RequiredChoose over bs.reverse, unfolded from the first read
            let read: Vec<&Branch> = bs.iter().rev().collect();
            let mut alts = Vec::new();
            // the default after every way, or a condition after the ways before it
            let mut ways = Ks::All;
            for b in &read {
                alts.push(int(&ways, &snap.get(at(b.condition))));
                ways = int(&ways, &snap.get(at(b.value)));
            }
            alts.push(int(&ways, &snap.get(at(*d))));
            for a in alts {
                acc = uni(&acc, &a);
            }
        }
        Node::Project(e, l, _, _) => {
            acc = uni(&acc, &snap.get(at(*e)));
            let r = w.record(heap, at(*e)).unwrap();
            let mut all = Ks::All;
            if let crate::eval::query::table::Rep::Top(ps)
            | crate::eval::query::table::Rep::Plain(_, ps) = &r.rep
            {
                for v in ps.insts.items.clone() {
                    let j = crate::eval::cells::instance_of_value(heap, v).unwrap();
                    if let Some(m) = ctx.member(instance_definition(heap, j), *l) {
                        let q = member_place(heap, j, *l, m.expr);
                        all = int(&all, &snap.get(q));
                    }
                }
            }
            acc = uni(&acc, &all);
        }
        Node::Violate(_, _, _) => acc = Ks::All,
        _ => {}
    }
    for e in strict_parts(node) {
        acc = uni(&acc, &snap.get(at(e)));
    }
    acc
}

/// `RequiredByForm` over the places its rules meet from a place. Below a possible row a place must have every
/// key or none: every key unless the rules give it a value, by the greatest fixpoint. The other places
/// have the least fixpoint of the rules over those.
pub(crate) fn brute_required(w: &mut World, heap: &mut Heap, entry: Place) -> Ks {
    let none = || Ks::Keys(Vec::new());
    // the places met: which they are does not depend on the sets
    let mut places: Vec<Place> = vec![entry];
    let mut k = 0;
    while k < places.len() {
        let mut snap = Snapshot {
            places: Vec::new(),
            sets: Vec::new(),
            met: Vec::new(),
        };
        required_rule(w, heap, places[k], &mut snap);
        for q in snap.met {
            if !places
                .iter()
                .any(|x| x.frame == q.frame && x.expr == q.expr)
            {
                places.push(q);
            }
        }
        k += 1;
    }
    let possible: Vec<bool> = places
        .iter()
        .map(|p| {
            let at = instance_path(heap, frame_instance(heap, p.frame));
            matches!(path_segments(heap, at).first(), Some(Seg::Position(0)))
        })
        .collect();
    let mut sets: Vec<Ks> = possible
        .iter()
        .map(|p| if *p { Ks::All } else { none() })
        .collect();
    for below in [true, false] {
        let mut changed = true;
        while changed {
            changed = false;
            for k in 0..places.len() {
                if possible[k] != below {
                    continue;
                }
                let mut snap = Snapshot {
                    places: places.clone(),
                    sets: sets.clone(),
                    met: Vec::new(),
                };
                let s = match required_rule(w, heap, places[k], &mut snap) {
                    Ks::Keys(_) if below => none(),
                    s => s,
                };
                assert!(snap.met.is_empty());
                if !same_ks(&s, &sets[k]) {
                    sets[k] = s;
                    changed = true;
                }
            }
        }
    }
    sets[0].clone()
}

pub(crate) fn required_ks(m: RequiredKeys) -> Ks {
    match m {
        RequiredKeys::All => Ks::All,
        RequiredKeys::Keys(ks) => Ks::Keys(ks),
    }
}

/// `required` and the brute force agree; the set.
fn check_required(w: &mut World, heap: &mut Heap, p: Place) -> Ks {
    let m = required_ks(required(w, heap, p).unwrap());
    let b = brute_required(w, heap, p);
    assert!(
        same_ks(&m, &b),
        "required {:?} and the brute force {:?}",
        m,
        b
    );
    m
}

// ---------------------------------------------------------------------------------------------
// Programs

/// Recursive rows. The root: `items` (label 0), a list of rows of `1`, with the empty fallback when
/// `fallback`, and `total` (label 1) the sum of the `total`s of the rows. A row: `rows` (label 0), a
/// list of rows of `1` like `items`, `v` (label 1) a number with no fallback, and `total` (label 2)
/// `v` plus the sum of the `total`s of its rows.
fn rows_program(fallback: bool) -> Prepared {
    let mut e = Exprs::new();
    let empty = e.intern(Node::List(Vec::new(), Elem::Row(1)));
    let list = e.intern(Node::Given(0, if fallback { Some(empty) } else { None }));
    let v = e.intern(Node::Given(1, None));
    let name0 = e.intern(Node::Name(0));
    let name1 = e.intern(Node::Name(1));
    let b0 = e.intern(Node::Binder(0));
    let pt = e.intern(Node::Project(b0, 2, vec![1], num_ty()));
    let sum0 = e.intern(Node::Sum(name0, pt, Elem::Number));
    let row_total = e.intern(Node::Prim(Op::Add, vec![name1, sum0]));
    prepared(
        e,
        vec![
            def(vec![member(0, rows_ty(), list), member(1, num_ty(), sum0)]),
            def(vec![
                member(0, rows_ty(), list),
                member(1, num_ty(), v),
                member(2, num_ty(), row_total),
            ]),
        ],
        no_annotations(),
    )
}

#[test]
fn required_binder_stops_on_refused_position_storage() {
    use crate::eval::cells::{frame_extend, make_instance, thunk_ready, value_inst};
    use crate::eval::storage::{Reservations, Stop};

    let p = rows_program(true);
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let sum = ctx.root_places(&mut heap)[1];
    let Node::Sum(_, projection, _) = ctx.program.exprs.nodes[sum.expr] else {
        panic!("BUG: the second member sums the rows");
    };
    let Node::Project(expr, ..) = ctx.program.exprs.nodes[projection] else {
        panic!("BUG: the body projects the row total");
    };
    let path = key(&mut heap, &[Seg::Label(0), Seg::Position(1)]);
    let row = make_instance(&mut heap, 1, path, Vec::new());
    let value = value_inst(&mut heap, row);
    let thunk = thunk_ready(&mut heap, value);
    let frame = frame_extend(&mut heap, sum.frame, sum.expr, thunk, 1);
    let mut world = World::new(ctx, Kind::Accepting);
    let mut host = Reservations {
        sizes: vec![13],
        grants: 1,
    };
    let result = super::Requireds::new(true).try_form_set(
        &mut world,
        &mut heap,
        Place { frame, expr },
        &mut Vec::new(),
        &mut host,
    );
    assert!(matches!(result, Err(super::Halt::Stop(Stop::Refused))));
    assert_eq!(host.sizes, [13, 1]);
}

#[test]
fn recursive_rows_partly_supplied() {
    // `items` has two rows; the first has `v` and one row below it
    let p = rows_program(true);
    let mut heap = Heap::new();
    let mut request = Request::new();
    let l = |x| Seg::Label(x);
    let q = |x| Seg::Position(x);
    let k_items = key(&mut heap, &[l(0)]);
    let k_v1 = key(&mut heap, &[l(0), q(1), l(1)]);
    let k_rows1 = key(&mut heap, &[l(0), q(1), l(0)]);
    let r_items = request.add(ReqVal::Rows(2));
    let r_v1 = request.add(ReqVal::Num(rationals::from_i64(7)));
    let r_rows1 = request.add(ReqVal::Rows(1));
    request.supply(k_items, r_items);
    request.supply(k_v1, r_v1);
    request.supply(k_rows1, r_rows1);
    let ctx = Ctx::new(&p, &request);
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Widening);
    let (reaches, pending) = check_closures(&mut w, &mut heap, roots[1]);
    // `v` of the second row and of the row below the first
    let got = keys_of(&mut heap, &pending, true);
    let expected = vec![vec![l(0), q(2), l(1)], vec![l(0), q(1), l(0), q(1), l(1)]];
    assert!(same_keys(&got, &expected, &mut heap), "{:?}", got);
    // Reaches has the keys of every row there is
    let all = keys_of(&mut heap, &reaches, false);
    let mut expected = vec![vec![l(0)]];
    for row in [
        vec![l(0), q(1)],
        vec![l(0), q(2)],
        vec![l(0), q(1), l(0), q(1)],
    ] {
        for m in [0, 1] {
            let mut k = row.clone();
            k.push(l(m));
            expected.push(k);
        }
    }
    assert!(same_keys(&all, &expected, &mut heap), "{:?}", all);
    let supplied: Vec<_> = reaches
        .givens
        .iter()
        .filter(|g| g.supplied.is_some())
        .collect();
    assert_eq!(supplied.len(), 3);
}

#[test]
fn a_given_with_a_fallback() {
    // x (0) := given with fallback y; y (1) := given; z (2) := x + 1
    let mut e = Exprs::new();
    let n1 = num(&mut e, 1);
    let name1 = e.intern(Node::Name(1));
    let name0 = e.intern(Node::Name(0));
    let x = e.intern(Node::Given(0, Some(name1)));
    let y = e.intern(Node::Given(1, None));
    let z = e.intern(Node::Prim(Op::Add, vec![name0, n1]));
    let p = prepared(
        e,
        vec![def(vec![
            member(0, num_ty(), x),
            member(1, num_ty(), y),
            member(2, num_ty(), z),
        ])],
        no_annotations(),
    );
    let mut heap = Heap::new();
    let k0 = key(&mut heap, &[Seg::Label(0)]);
    let k1 = key(&mut heap, &[Seg::Label(1)]);
    // nothing supplied: z may be present through the fallback
    {
        let request = Request::new();
        let ctx = Ctx::new(&p, &request);
        let roots = ctx.root_places(&mut heap);
        let mut w = World::new(ctx, Kind::Widening);
        let (reaches, pending) = check_closures(&mut w, &mut heap, roots[2]);
        let open = keys_of(&mut heap, &pending, true);
        assert!(same_keys(&open, &[vec![Seg::Label(1)]], &mut heap));
        let all = keys_of(&mut heap, &reaches, false);
        assert!(same_keys(
            &all,
            &[vec![Seg::Label(0)], vec![Seg::Label(1)]],
            &mut heap
        ));
        let gx = reaches.givens.iter().find(|g| g.label == 0).unwrap();
        assert!(gx.fallback && !gx.open);
        let gy = reaches.givens.iter().find(|g| g.label == 1).unwrap();
        assert!(!gy.fallback && gy.open);
    }
    // y supplied: nothing pending
    {
        let mut request = Request::new();
        let r = request.add(ReqVal::Num(rationals::from_i64(5)));
        request.supply(k1, r);
        let ctx = Ctx::new(&p, &request);
        let roots = ctx.root_places(&mut heap);
        let mut w = World::new(ctx, Kind::Widening);
        let (reaches, pending) = check_closures(&mut w, &mut heap, roots[2]);
        assert!(pending.places.is_empty());
        let all = keys_of(&mut heap, &reaches, false);
        assert!(same_keys(
            &all,
            &[vec![Seg::Label(0)], vec![Seg::Label(1)]],
            &mut heap
        ));
    }
    // x supplied: its fallback is not read
    {
        let mut request = Request::new();
        let r = request.add(ReqVal::Num(rationals::from_i64(3)));
        request.supply(k0, r);
        let ctx = Ctx::new(&p, &request);
        let roots = ctx.root_places(&mut heap);
        let mut w = World::new(ctx, Kind::Widening);
        let (reaches, _) = check_closures(&mut w, &mut heap, roots[2]);
        let all = keys_of(&mut heap, &reaches, false);
        assert!(same_keys(&all, &[vec![Seg::Label(0)]], &mut heap));
    }
    // required: a given with a fallback must have nothing (a request may supply it or not)
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Accepting);
    assert_eq!(
        check_required(&mut w, &mut heap, roots[2]),
        Ks::Keys(Vec::new())
    );
    assert_eq!(
        check_required(&mut w, &mut heap, roots[1]),
        Ks::Keys(vec![k1])
    );
}

/// A member that names units: `g` (label 0) an amount with no fallback, ranked above the unit `0`
/// of the root, whose size is `s` (label 1), with no fallback.
fn unit_program() -> Prepared {
    let mut e = Exprs::new();
    let name1 = e.intern(Node::Name(1));
    let g = e.intern(Node::Given(0, None));
    let s = e.intern(Node::Given(1, None));
    prepared(
        e,
        vec![Definition {
            members: vec![member(0, amount_ty(), g), member(1, num_ty(), s)],
            key: Vec::new(),
            tables: vec![Table {
                measure: 0,
                rows: vec![UnitRow {
                    name: 0,
                    size: name1,
                }],
            }],
        }],
        ranked(0, 0, 0),
    )
}

#[test]
fn a_member_that_names_units() {
    let p = unit_program();
    let mut heap = Heap::new();
    let l = |x| vec![Seg::Label(x)];
    // unsupplied: g may be supplied an amount in the unit, whose size reads s (global reads)
    {
        let request = Request::new();
        let ctx = Ctx::new(&p, &request);
        let roots = ctx.root_places(&mut heap);
        let mut w = World::new(ctx, Kind::Widening);
        let (reaches, pending) = check_closures(&mut w, &mut heap, roots[0]);
        assert!(same_keys(
            &keys_of(&mut heap, &pending, true),
            &[l(0), l(1)],
            &mut heap
        ));
        assert!(same_keys(
            &keys_of(&mut heap, &reaches, false),
            &[l(0), l(1)],
            &mut heap
        ));
    }
    // g supplied in the unit: it reads the size, which reads s, which may still change
    {
        let mut request = Request::new();
        let amount = request.add(ReqVal::Amount(
            rationals::from_i64(2),
            vec![ReqFactor {
                path: 0,
                measure: 0,
                unit: 0,
                exponent: 1,
            }],
        ));
        let k0 = key(&mut heap, &[Seg::Label(0)]);
        request.supply(k0, amount);
        let ctx = Ctx::new(&p, &request);
        let roots = ctx.root_places(&mut heap);
        let mut w = World::new(ctx, Kind::Widening);
        let (reaches, pending) = check_closures(&mut w, &mut heap, roots[0]);
        assert!(same_keys(
            &keys_of(&mut heap, &pending, true),
            &[l(0), l(1)],
            &mut heap
        ));
        let gg = reaches.givens.iter().find(|g| g.label == 0).unwrap();
        assert_eq!(gg.supplied, Some(amount));
        assert!(!gg.open);
    }
    // g and s supplied: nothing pending
    {
        let mut request = Request::new();
        let amount = request.add(ReqVal::Amount(
            rationals::from_i64(2),
            vec![ReqFactor {
                path: 0,
                measure: 0,
                unit: 0,
                exponent: 1,
            }],
        ));
        let size = request.add(ReqVal::Num(rationals::from_i64(10)));
        let k0 = key(&mut heap, &[Seg::Label(0)]);
        let k1 = key(&mut heap, &[Seg::Label(1)]);
        request.supply(k0, amount);
        request.supply(k1, size);
        let ctx = Ctx::new(&p, &request);
        let roots = ctx.root_places(&mut heap);
        let mut w = World::new(ctx, Kind::Widening);
        let (reaches, pending) = check_closures(&mut w, &mut heap, roots[0]);
        assert!(pending.givens.is_empty());
        assert!(same_keys(
            &keys_of(&mut heap, &reaches, false),
            &[l(0), l(1)],
            &mut heap
        ));
    }
    // required: g must have its own key only (a value need not name the unit)
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Accepting);
    let k0 = key(&mut heap, &[Seg::Label(0)]);
    assert_eq!(
        check_required(&mut w, &mut heap, roots[0]),
        Ks::Keys(vec![k0])
    );
}

#[test]
fn required_of_recursive_rows() {
    let p = rows_program(false);
    let mut heap = Heap::new();
    let empty = Request::new();
    let actx = Ctx::new(&p, &empty);
    let l = |x| Seg::Label(x);
    // unsupplied: the answer places of the root
    let roots = actx.root_places(&mut heap);
    let mut w = World::new(actx, Kind::Accepting);
    let k_items = key(&mut heap, &[l(0)]);
    assert_eq!(
        check_required(&mut w, &mut heap, roots[1]),
        Ks::Keys(vec![k_items])
    );
    // the places of a possible row must have nothing (no key of them is one request's)
    let r0 = row_path(&mut heap);
    let row0 = make_instance(&mut heap, 1, r0, Vec::new());
    let tot = ctx_member(actx, &mut heap, row0, 2);
    assert_eq!(check_required(&mut w, &mut heap, tot), Ks::Keys(Vec::new()));
    // the places of supplied rows (partly supplied request): v and the rows of the row
    for pos in [1, 2] {
        let rk = key(&mut heap, &[l(0), Seg::Position(pos)]);
        let row = make_instance(&mut heap, 1, rk, Vec::new());
        let tot = ctx_member(actx, &mut heap, row, 2);
        let kv = key(&mut heap, &[l(0), Seg::Position(pos), l(1)]);
        let kr = key(&mut heap, &[l(0), Seg::Position(pos), l(0)]);
        let got = check_required(&mut w, &mut heap, tot);
        assert!(same_ks(&got, &Ks::Keys(vec![kv, kr])), "{:?}", got);
    }
    // with fallbacks, the root must have nothing, and a row its `v`
    let p = rows_program(true);
    let actx = Ctx::new(&p, &empty);
    let roots = actx.root_places(&mut heap);
    let mut w = World::new(actx, Kind::Accepting);
    assert_eq!(
        check_required(&mut w, &mut heap, roots[1]),
        Ks::Keys(Vec::new())
    );
    let rk = key(&mut heap, &[l(0), Seg::Position(1)]);
    let row = make_instance(&mut heap, 1, rk, Vec::new());
    let tot = ctx_member(actx, &mut heap, row, 2);
    let kv = key(&mut heap, &[l(0), Seg::Position(1), l(1)]);
    assert_eq!(check_required(&mut w, &mut heap, tot), Ks::Keys(vec![kv]));
}

fn ctx_member(ctx: Ctx, heap: &mut Heap, instance: usize, l: usize) -> Place {
    let d = instance_definition(heap, instance);
    let e = ctx.member_expr(d, l).unwrap();
    member_place(heap, instance, l, e)
}

#[test]
fn required_of_junctions_choose_projections_and_violate() {
    // root: a (0), b (1), c (2) givens with no fallback; and_ab (3) = a and b; or_ac (4) = a or c;
    // ch (5) = choose default b, ways [(c, a), (a, b)]; inst (6) = apply of def 1 binding its
    // member 0 to a; pr (7) = inst.1; bad (8) = violate; mix (9) = a + bad; pr0 (10) = inst.0;
    // (11) = a and bad; (12) = b or b
    let mut e = Exprs::new();
    let a = e.intern(Node::Given(0, None));
    let b = e.intern(Node::Given(1, None));
    let c = e.intern(Node::Given(2, None));
    let n0 = e.intern(Node::Name(0));
    let n1 = e.intern(Node::Name(1));
    let n2 = e.intern(Node::Name(2));
    let n6 = e.intern(Node::Name(6));
    let n8 = e.intern(Node::Name(8));
    let and_ab = e.intern(Node::And(vec![n0, n1]));
    let or_ac = e.intern(Node::Or(vec![n0, n2]));
    let ch = e.intern(Node::Choose(
        n1,
        vec![
            Branch {
                condition: n2,
                value: n0,
            },
            Branch {
                condition: n0,
                value: n1,
            },
        ],
        num_ty(),
    ));
    let app = e.intern(Node::Apply(1, 0, vec![Argument { label: 0, expr: n0 }]));
    let pr = e.intern(Node::Project(n6, 1, vec![1], num_ty()));
    let pr0 = e.intern(Node::Project(n6, 0, vec![1], num_ty()));
    let bad = e.intern(Node::Violate(0, Vec::new(), num_ty()));
    let mix = e.intern(Node::Prim(Op::Add, vec![n0, n8]));
    let and_a_bad = e.intern(Node::And(vec![n0, n8]));
    let or_bb = e.intern(Node::Or(vec![n1, n1]));
    // def 1: x (0) given, w (1) = x + y, y (2) given
    let x = e.intern(Node::Given(0, None));
    let y = e.intern(Node::Given(2, None));
    let w1 = e.intern(Node::Prim(Op::Add, vec![n0, n2]));

    let p = prepared(
        e,
        vec![
            def(vec![
                member(0, bool_ty(), a),
                member(1, bool_ty(), b),
                member(2, bool_ty(), c),
                member(3, bool_ty(), and_ab),
                member(4, bool_ty(), or_ac),
                member(5, bool_ty(), ch),
                member(6, Ty::Elem(Elem::Inst(vec![1])), app),
                member(7, num_ty(), pr),
                member(8, num_ty(), bad),
                member(9, num_ty(), mix),
                member(10, bool_ty(), pr0),
                member(11, bool_ty(), and_a_bad),
                member(12, bool_ty(), or_bb),
            ]),
            def(vec![
                member(0, num_ty(), x),
                member(1, num_ty(), w1),
                member(2, num_ty(), y),
            ]),
        ],
        no_annotations(),
    );
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Accepting);
    let ka = key(&mut heap, &[Seg::Label(0)]);
    let kb = key(&mut heap, &[Seg::Label(1)]);
    let ky = key(&mut heap, &[Seg::Application(0), Seg::Label(2)]);
    for label in [3, 5, 7, 9] {
        let checked = crate::eval::storage::Reservations::check_prefixes(|host| {
            let mut cells = Heap::new();
            let root = ctx.root_places(&mut cells)[label];
            let mut world = World::new(ctx, Kind::Accepting);
            let result = super::try_required(&mut world, &mut cells, root, host)?;
            Ok((
                required_ks(result),
                brute_required(&mut world, &mut cells, root),
            ))
        });
        assert!(same_ks(&checked.0, &checked.1));
    }
    // and, or: the keys every operand must have
    assert_eq!(
        check_required(&mut w, &mut heap, roots[3]),
        Ks::Keys(Vec::new())
    );
    assert_eq!(
        check_required(&mut w, &mut heap, roots[4]),
        Ks::Keys(Vec::new())
    );
    // choose: read (a, b) first: a; else (b ∩ ((c ∪ (a ∩ b)))) = nothing more
    assert_eq!(
        check_required(&mut w, &mut heap, roots[5]),
        Ks::Keys(vec![ka])
    );
    // projection: what the member must have in the instance, x bound to a
    let got = check_required(&mut w, &mut heap, roots[7]);
    assert!(same_ks(&got, &Ks::Keys(vec![ka, ky])), "{:?}", got);
    assert_eq!(
        check_required(&mut w, &mut heap, roots[10]),
        Ks::Keys(vec![ka])
    );
    // violate never gives a value
    assert_eq!(check_required(&mut w, &mut heap, roots[8]), Ks::All);
    assert_eq!(check_required(&mut w, &mut heap, roots[9]), Ks::All);
    // and of a key and a violation: the key
    assert_eq!(
        check_required(&mut w, &mut heap, roots[11]),
        Ks::Keys(vec![ka])
    );
    // and of two keys: none; or of a key with itself: the key
    assert_eq!(
        check_required(&mut w, &mut heap, roots[12]),
        Ks::Keys(vec![kb])
    );
}

#[test]
fn a_member_that_names_units_in_a_row() {
    // root: items (0) a list of rows of 1 with no fallback, total (1) the sum of the `g`s of the
    // rows. A row: g (0) an amount with no fallback, ranked above the unit 0 of the row, whose
    // size is s (1), with no fallback; h (2) a given with the fallback s, not read
    let mut e = Exprs::new();
    let items = e.intern(Node::Given(0, None));
    let name0 = e.intern(Node::Name(0));
    let name1 = e.intern(Node::Name(1));
    let b0 = e.intern(Node::Binder(0));
    let pg = e.intern(Node::Project(b0, 0, vec![1], amount_ty()));
    let total = e.intern(Node::Sum(
        name0,
        pg,
        Elem::Measure(Meas::Dimension(vec![(0, 1)])),
    ));
    let g = e.intern(Node::Given(0, None));
    let s = e.intern(Node::Given(1, None));
    let h = e.intern(Node::Given(2, Some(name1)));
    let p = prepared(
        e,
        vec![
            def(vec![
                member(0, rows_ty(), items),
                member(1, amount_ty(), total),
            ]),
            Definition {
                members: vec![
                    member(0, amount_ty(), g),
                    member(1, num_ty(), s),
                    member(2, num_ty(), h),
                ],
                key: Vec::new(),
                tables: vec![Table {
                    measure: 0,
                    rows: vec![UnitRow {
                        name: 0,
                        size: name1,
                    }],
                }],
            },
        ],
        ranked(1, 0, 1),
    );
    let mut heap = Heap::new();
    let l = |x| Seg::Label(x);
    {
        // two rows supplied, the first with g in the unit of the row and s: the second row is
        // pending at g and s; the first at nothing
        let mut request = Request::new();
        let k_items = key(&mut heap, &[l(0)]);
        let k_row1 = key(&mut heap, &[l(0), Seg::Position(1)]);
        let k_g1 = key(&mut heap, &[l(0), Seg::Position(1), l(0)]);
        let k_s1 = key(&mut heap, &[l(0), Seg::Position(1), l(1)]);
        let rows = request.add(ReqVal::Rows(2));
        let amount = request.add(ReqVal::Amount(
            rationals::from_i64(2),
            vec![ReqFactor {
                path: k_row1,
                measure: 0,
                unit: 0,
                exponent: 1,
            }],
        ));
        let size = request.add(ReqVal::Num(rationals::from_i64(10)));
        request.supply(k_items, rows);
        request.supply(k_g1, amount);
        request.supply(k_s1, size);
        let ctx = Ctx::new(&p, &request);
        let roots = ctx.root_places(&mut heap);
        let mut w = World::new(ctx, Kind::Widening);
        let (reaches, pending) = check_closures(&mut w, &mut heap, roots[1]);
        let open = keys_of(&mut heap, &pending, true);
        let p2 = Seg::Position(2);
        let expected = [vec![l(0), p2, l(0)], vec![l(0), p2, l(1)]];
        assert!(same_keys(&open, &expected, &mut heap), "{:?}", open);
        let all = keys_of(&mut heap, &reaches, false);
        assert!(all.contains(&k_g1) && all.contains(&k_s1) && all.contains(&k_items));
    }
    // required: the total must have items only (a row may be supplied or not)
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Accepting);
    let k_items = key(&mut heap, &[l(0)]);
    assert_eq!(
        check_required(&mut w, &mut heap, roots[1]),
        Ks::Keys(vec![k_items])
    );
}

/// One definition of rows of itself. `rows` (0), with the empty fallback; `x` (1), `x` of the first
/// row, and `y` (2) the same, but 5 when `stop` (3), a boolean; `a` (4), `b` of the first row, and `b`
/// (5), `a` of the first row; `v` (6), a number, and `d` (7), `v` plus 1; `c` (8), `d` of the first
/// row; `bad` (9), a violation, and `e` (10), `bad` of the first row.
fn first_row_program() -> Prepared {
    let mut e = Exprs::new();
    let empty = e.intern(Node::List(Vec::new(), Elem::Row(0)));
    let rows = e.intern(Node::Given(0, Some(empty)));
    let name0 = e.intern(Node::Name(0));
    let first = e.intern(Node::First(name0));
    let of_first = |e: &mut Exprs, l: usize| e.intern(Node::Project(first, l, vec![0], num_ty()));
    let x = of_first(&mut e, 1);
    let deeper = of_first(&mut e, 2);
    let a = of_first(&mut e, 5);
    let b = of_first(&mut e, 4);
    let c = of_first(&mut e, 7);
    let of_bad = of_first(&mut e, 9);
    let five = num(&mut e, 5);
    let one = num(&mut e, 1);
    let stop = e.intern(Node::Given(3, None));
    let name3 = e.intern(Node::Name(3));
    let y = e.intern(Node::Choose(
        deeper,
        vec![Branch {
            condition: name3,
            value: five,
        }],
        num_ty(),
    ));
    let v = e.intern(Node::Given(6, None));
    let name6 = e.intern(Node::Name(6));
    let d = e.intern(Node::Prim(Op::Add, vec![name6, one]));
    let bad = e.intern(Node::Violate(0, Vec::new(), num_ty()));
    prepared(
        e,
        vec![def(vec![
            member(0, Ty::List(Elem::Row(0)), rows),
            member(1, num_ty(), x),
            member(2, num_ty(), y),
            member(3, bool_ty(), stop),
            member(4, num_ty(), a),
            member(5, num_ty(), b),
            member(6, num_ty(), v),
            member(7, num_ty(), d),
            member(8, num_ty(), c),
            member(9, num_ty(), bad),
            member(10, num_ty(), of_bad),
        ])],
        no_annotations(),
    )
}

#[test]
fn required_of_a_member_of_the_first_row() {
    let p = first_row_program();
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let roots = ctx.root_places(&mut heap);
    let stop = key(&mut heap, &[Seg::Label(3)]);
    let v = key(&mut heap, &[Seg::Label(6)]);
    let expected = [
        // no number of rows gives `x` a value
        (1, Ks::All),
        // `stop` in the last row gives `y` one; each row reads its own `stop`
        (2, Ks::Keys(vec![stop])),
        // `a` and `b` read each other, one row deeper each time
        (4, Ks::All),
        (5, Ks::All),
        (7, Ks::Keys(vec![v])),
        // the row and its `v` may be given: no key of this instance is one that `c` must have
        (8, Ks::Keys(Vec::new())),
        // every row violates its requirement
        (10, Ks::All),
    ];
    // in one world for all places, and in a world of its own for each
    let mut shared = World::new(ctx, Kind::Accepting);
    for (l, want) in expected {
        assert_eq!(check_required(&mut shared, &mut heap, roots[l]), want);
        let mut own = World::new(ctx, Kind::Accepting);
        assert_eq!(check_required(&mut own, &mut heap, roots[l]), want);
    }
}

#[test]
fn decision_sets_preserve_order_and_stop_at_each_refused_growth() {
    use crate::eval::query::table::IdSet;
    use crate::eval::storage::Reservations;

    let mut left = IdSet::new();
    let mut right = IdSet::new();
    for id in (0..48).rev() {
        left.insert(id);
    }
    for id in 16..80 {
        right.insert(id);
    }
    let union = Reservations::check_prefixes(|host| IdSet::try_union(&left, &right, host));
    assert_eq!(union.items, (0..48).rev().chain(48..80).collect::<Vec<_>>());
    let common = Reservations::check_prefixes(|host| super::try_meet(&left, &right, host));
    assert_eq!(common.items, (16..48).rev().collect::<Vec<_>>());
    let mut host = Reservations {
        sizes: vec![13],
        grants: 1,
    };
    assert!(!left.try_insert_all(&common, &mut host).unwrap());
    assert_eq!(host.sizes, [13]);
    assert_eq!(left.items, (0..48).rev().collect::<Vec<_>>());
}

#[test]
fn required_union_keeps_the_prefix_buffer_and_only_reserves_new_members() {
    use super::KeySet;
    use crate::eval::query::table::IdSet;
    use crate::eval::storage::Reservations;

    let mut prefix = IdSet::new();
    let mut suffix = IdSet::new();
    for id in (0..32).rev() {
        prefix.insert(id);
    }
    for id in 16..96 {
        suffix.insert(id);
    }
    let merged = Reservations::check_prefixes(|host| {
        KeySet::try_union(
            KeySet::Keys(prefix.copy()),
            KeySet::Keys(suffix.copy()),
            host,
        )
    });
    let KeySet::Keys(keys) = merged else {
        panic!("union of finite keys must be finite")
    };
    assert_eq!(keys.items, (0..32).rev().chain(32..96).collect::<Vec<_>>());

    let mut host = Reservations {
        sizes: vec![13],
        grants: 1,
    };
    let original = keys.items.as_ptr();
    let first =
        KeySet::try_union(KeySet::Keys(IdSet::new()), KeySet::Keys(keys), &mut host).unwrap();
    let KeySet::Keys(same) = KeySet::try_union(first, KeySet::Keys(prefix), &mut host).unwrap()
    else {
        panic!("adding a subset keeps the finite keys")
    };
    assert_eq!(same.items.as_ptr(), original);
    assert_eq!(host.sizes, [13]);
    assert!(
        KeySet::try_union(KeySet::Keys(same), KeySet::All, &mut host)
            .unwrap()
            .is_all()
    );
    assert_eq!(host.sizes, [13]);
}

#[test]
fn selection_uses_value_viability_without_dropping_inspection_or_shared_inputs() {
    // When the guard selects the product, its missing factor and final
    // cause coexist. The same factor can still change a different arm.
    let mut e = Exprs::new();
    let approved = e.intern(Node::Given(0, None));
    let quantity = e.intern(Node::Given(1, None));
    let guard = e.intern(Node::Name(0));
    let factor = e.intern(Node::Name(1));
    let discontinued = e.intern(Node::Violate(0, vec![], num_ty()));
    let product = e.intern(Node::Prim(Op::Mul, vec![factor, discontinued]));
    let inspection = e.intern(Node::IsVeto(product));
    let fixed = num(&mut e, 1);
    let mut choose = |default, value| {
        e.intern(Node::Choose(
            default,
            vec![Branch {
                condition: guard,
                value,
            }],
            num_ty(),
        ))
    };
    let blocked = choose(fixed, product);
    let shared = choose(factor, product);
    let p = prepared(
        e,
        vec![def(vec![
            member(0, bool_ty(), approved),
            member(1, num_ty(), quantity),
            member(2, num_ty(), product),
            member(3, bool_ty(), inspection),
            member(4, num_ty(), blocked),
            member(5, num_ty(), shared),
        ])],
        no_annotations(),
    );

    for supplied in [None, Some(true), Some(false)] {
        let mut heap = Heap::new();
        let mut request = Request::new();
        let approval_key = key(&mut heap, &[Seg::Label(0)]);
        let quantity_key = key(&mut heap, &[Seg::Label(1)]);
        if let Some(value) = supplied {
            let input = request.add(ReqVal::Bool(value));
            request.supply(approval_key, input);
        }
        let ctx = Ctx::new(&p, &request);
        let roots = ctx.root_places(&mut heap);
        let mut world = World::new(ctx, Kind::Widening);
        for (root, guard_open, quantity_open) in [
            (2, false, false),
            (3, false, true),
            (4, supplied.is_none(), false),
            (5, supplied.is_none(), supplied != Some(true)),
        ] {
            let (selected, _) = super::viable_pending(&mut world, &mut heap, roots[root]).unwrap();
            let keys = keys_of(&mut heap, &selected, true);
            assert_eq!(keys.contains(&approval_key), guard_open);
            assert_eq!(keys.contains(&quantity_key), quantity_open);
            let pending = close(&mut world, &mut heap, roots[root], Closure::Pending).unwrap();
            let sources = keys_of(&mut heap, &pending, true);
            assert!(keys.iter().all(|k| sources.contains(k)));
            if root == 2 || (root == 4 && supplied != Some(false)) {
                assert!(sources.contains(&quantity_key));
            }
        }
    }
}

#[test]
fn viable_sources_share_a_fallback_with_a_blocked_alternative() {
    // The fallback and the blocked sum both read the same quantity.
    // Supplying the price overrides only the former read.
    let mut e = Exprs::new();
    let approved = e.intern(Node::Given(0, None));
    let quantity = e.intern(Node::Given(1, None));
    let guard = e.intern(Node::Name(0));
    let factor = e.intern(Node::Name(1));
    let price = e.intern(Node::Given(2, Some(factor)));
    let fallback = e.intern(Node::Name(2));
    let failure = e.intern(Node::Violate(0, vec![], num_ty()));
    let sum = e.intern(Node::Prim(Op::Add, vec![factor, failure]));
    let choice = e.intern(Node::Choose(
        fallback,
        vec![Branch {
            condition: guard,
            value: sum,
        }],
        num_ty(),
    ));
    let p = prepared(
        e,
        vec![def(vec![
            member(0, bool_ty(), approved),
            member(1, num_ty(), quantity),
            member(2, num_ty(), price),
            member(3, num_ty(), choice),
        ])],
        no_annotations(),
    );

    let empty = Request::new();
    let ctx = Ctx::new(&p, &empty);
    let (selected, _) = crate::eval::storage::Reservations::check_prefixes(|host| {
        let mut cells = Heap::new();
        let root = ctx.root_places(&mut cells)[3];
        let mut world = World::new(ctx, Kind::Widening);
        super::try_viable_pending(&mut world, &mut cells, root, host)
    });
    let labels = selected.givens.iter().map(|g| g.label).collect::<Vec<_>>();
    // The work stack visits the fallback, then its quantity, before the guard.
    assert_eq!(labels, [2, 1, 0]);

    for supplied in [false, true] {
        let mut heap = Heap::new();
        let mut request = Request::new();
        if supplied {
            let input = request.add(ReqVal::Num(rationals::from_i64(5)));
            request.supply(key(&mut heap, &[Seg::Label(2)]), input);
        }
        let ctx = Ctx::new(&p, &request);
        let root = ctx.root_places(&mut heap)[3];
        let mut world = World::new(ctx, Kind::Widening);
        let (selected, _) = super::viable_pending(&mut world, &mut heap, root).unwrap();
        let open = super::super::graph::open_graph(&heap, &selected).unwrap();
        assert!(open.spells(&[Seg::Label(0)]));
        assert_eq!(open.spells(&[Seg::Label(1)]), !supplied);
        assert!(!open.spells(&[Seg::Label(2)]));
        let reached = close(&mut world, &mut heap, root, Closure::Reaches).unwrap();
        let known = super::super::graph::known_graph(&mut world, &heap, &reached).unwrap();
        assert!(known.spells(&[Seg::Label(2)]));
    }
}

#[test]
fn viable_given_keeps_global_unit_reads() {
    let p = unit_program();
    let mut heap = Heap::new();
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let root = ctx.root_places(&mut heap)[0];
    let mut world = World::new(ctx, Kind::Widening);
    let (selected, _) = super::viable_pending(&mut world, &mut heap, root).unwrap();
    let sources = close(&mut world, &mut heap, root, Closure::Pending).unwrap();
    assert_eq!(selected.places.items, sources.places.items);
    let keys = keys_of(&mut heap, &selected, true);
    assert_eq!(keys, keys_of(&mut heap, &sources, true));
    assert!(same_keys(
        &keys,
        &[vec![Seg::Label(0)], vec![Seg::Label(1)]],
        &mut heap
    ));
}

#[test]
fn viability_of_a_strict_chain_retains_no_growing_key_sets() {
    for count in [256, 1024, 4096] {
        let mut e = Exprs::new();
        let mut members = Vec::new();
        let mut total = num(&mut e, 0);
        for label in 0..count {
            let amount = e.intern(Node::Given(label, None));
            let read = e.intern(Node::Name(label));
            total = e.intern(Node::Prim(Op::Add, vec![total, read]));
            members.push(member(label, num_ty(), amount));
        }
        members.push(member(count, num_ty(), total));
        let p = prepared(e, vec![def(members)], no_annotations());
        let mut heap = Heap::new();
        let request = Request::new();
        let ctx = Ctx::new(&p, &request);
        let root = ctx.root_places(&mut heap)[count];
        let mut accepting = World::new(ctx, Kind::Accepting);
        let (sets, id) =
            super::try_solve(&mut accepting, &mut heap, root, false, &mut super::Direct).unwrap();
        assert!(sets.viable(id));
        assert_eq!(sets.made.len(), 3 * count + 1);
        for set in sets.sets {
            let super::KeySet::Keys(keys) = set else {
                panic!("each partial sum can have a value")
            };
            assert!(keys.is_empty());
        }
    }
}

#[test]
fn visiting_a_given_and_following_shared_ways_preserves_the_reservation_order() {
    use crate::eval::query::table::IdSet;
    use crate::eval::storage::Reservations;

    let p = unit_program();
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut ways = IdSet::new();
    for k in (0..48).rev() {
        ways.insert(k);
    }
    let (givens, stack) = Reservations::check_prefixes(|host| {
        let mut world = World::new(ctx, Kind::Widening);
        let mut heap = Heap::new();
        let root = ctx.root_places(&mut heap)[0];
        let id = world.id(root)?;
        let mut machine = super::Machine::new(Closure::Pending);
        machine.try_visit_given(&mut world, &mut heap, id, root, host)?;
        let mut stack = Vec::new();
        machine.try_push_ways(&ways, &mut stack, host)?;
        machine.try_push_ways(&ways, &mut stack, host)?;
        Ok((machine.out.givens, stack))
    });
    let [given] = givens.as_slice() else {
        panic!("one unbound given must be recorded")
    };
    assert_eq!((given.place, given.definition, given.label), (0, 0, 0));
    assert!(given.open);
    assert!(!given.fallback);
    assert_eq!(given.supplied, None);
    assert_eq!(stack, (0..48).rev().collect::<Vec<_>>());
}

#[test]
fn visited_reads_queue_a_place_once_and_preserve_every_refusal() {
    use crate::eval::query::table::IdSet;
    use crate::eval::storage::Reservations;

    let p = unit_program();
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    for closure in [Closure::Pending, Closure::Reaches] {
        let (places, work) = Reservations::check_prefixes(|host| {
            let mut world = World::new(ctx, Kind::Widening);
            let mut heap = Heap::new();
            let roots = ctx.root_places(&mut heap);
            let mut reads = IdSet::new();
            reads.insert(world.id(roots[1])?);
            reads.insert(world.id(roots[0])?);
            let mut machine = super::Machine::new(closure);
            machine.try_visit_reads(&mut world, &mut heap, &reads, host)?;
            machine.try_visit_reads(&mut world, &mut heap, &reads, host)?;
            Ok((machine.out.places.items, machine.work))
        });
        assert_eq!(places, [0, 1]);
        assert_eq!(work, [0, 1]);
    }
}

#[test]
fn two_routes_visit_their_shared_predecessor_once_across_refusals() {
    use crate::eval::query::table::IdSet;
    use crate::eval::storage::Reservations;

    let p = unit_program();
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    for closure in [Closure::Pending, Closure::Reaches] {
        let (places, work, followed) = Reservations::check_prefixes(|host| {
            let mut world = World::new(ctx, Kind::Widening);
            let mut heap = Heap::new();
            let roots = ctx.root_places(&mut heap);
            let first = world.id(roots[0])?;
            let second = world.id(roots[1])?;
            let mut common = IdSet::new();
            common.insert(first);
            let predecessor = world.ways.add(common, IdSet::new());
            let mut before = IdSet::new();
            before.insert(predecessor);
            let left = world.ways.add(IdSet::new(), before.copy());
            let mut own = IdSet::new();
            own.insert(second);
            let right = world.ways.add(own, before);
            let mut ways = IdSet::new();
            ways.insert(left);
            ways.insert(right);
            let mut machine = super::Machine::try_new(closure, host)?;
            machine.try_visit_ways(&mut world, &mut heap, &ways, host)?;
            machine.try_visit_ways(&mut world, &mut heap, &ways, host)?;
            Ok((
                machine.out.places.items,
                machine.work,
                machine.followed.entries.len(),
            ))
        });
        assert_eq!(places, [1, 0]);
        assert_eq!(work, [1, 0]);
        assert_eq!(followed, 3);
    }
}

#[test]
fn pending_and_reaches_share_the_host_across_global_reads_and_cache_hits() {
    use crate::eval::storage::Reservations;

    let p = unit_program();
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let (pending, reaches) = Reservations::check_prefixes(|host| {
        let mut world = World::new(ctx, Kind::Widening);
        let mut heap = Heap::new();
        let root = ctx.root_places(&mut heap)[0];
        let pending = super::try_close(&mut world, &mut heap, root, Closure::Pending, host)?;
        let reaches = super::try_close(&mut world, &mut heap, root, Closure::Reaches, host)?;
        Ok((pending, reaches))
    });
    let mut world = World::new(ctx, Kind::Widening);
    let mut heap = Heap::new();
    let root = ctx.root_places(&mut heap)[0];
    for actual in [pending, reaches] {
        let direct = close(&mut world, &mut heap, root, actual.closure).unwrap();
        assert_eq!(actual.places.items, direct.places.items);
        let keys = actual.givens.iter().map(|g| g.label).collect::<Vec<_>>();
        assert_eq!(keys, [0, 1]);
        assert_eq!(actual.givens.len(), direct.givens.len());
        for (a, b) in actual.givens.iter().zip(&direct.givens) {
            assert_eq!(
                (a.place, a.instance, a.definition, a.label),
                (b.place, b.instance, b.definition, b.label)
            );
            assert_eq!(
                (a.open, a.fallback, a.supplied),
                (b.open, b.fallback, b.supplied)
            );
        }
    }
}
