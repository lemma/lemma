//! The demand machine against the Lean definitions.
//!
//! `Reaches` and `Pending` (`QueryWorld.lean`) are computed by brute force at concrete places: the
//! closure of the reads of the records of the world (`MayRead'`) and of the global reads, through
//! places that may be `present` for `Pending`, with no canonical place and no node. The closure of
//! the machine is expanded back to concrete places (every path of edges from node 0, its root
//! swapped in for the root of the node) and to the keys of its `given`s, and both are compared.
//!
//! `Must` (`Query.lean`) is computed by brute force as the least fixpoint of its rules, iterated
//! over the concrete places the rules meet, and compared with `must`; the expected keys are also
//! given by hand.

use super::{close, must, Closed, Closure, MustKeys};
use crate::eval::cells::{
    frame_instance, instance_argument, instance_definition, instance_path, make_instance,
    member_place, path_push, path_segments,
};
use crate::eval::context::{Ctx, Prepared};
use crate::eval::heap::{Heap, Seg};
use crate::eval::outcome::Place;
use crate::eval::query::canon::{has_zero, path_of, Renamer, Swap};
use crate::eval::query::machine::strict_parts;
use crate::eval::query::world::{Kind, World};
use crate::eval::request::{ReqFactor, ReqVal, Request};
use crate::ir::annotations::{AnnNode, Annotations, MemberAnn, UnitRank};
use crate::ir::program::{
    Argument, Branch, Definition, Exprs, MeasureDecl, Member, Node, Program, Table, UnitRow,
};
use crate::ir::syntax::{Elem, Meas, Op, Ty};
use crate::math::rationals;

const DEEP: usize = 1000;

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
// Reaches and Pending by brute force

/// The closure at concrete places, as world place ids, in the order first met.
pub(crate) fn brute_close(
    w: &mut World,
    heap: &mut Heap,
    entry: Place,
    closure: Closure,
) -> Vec<usize> {
    let follows = |w: &mut World, heap: &mut Heap, q: Place| match closure {
        Closure::Reaches => true,
        Closure::Pending => w.record(heap, q).rep.is_top(),
    };
    let mut seen: Vec<usize> = Vec::new();
    if follows(w, heap, entry) {
        seen.push(w.id(entry));
    }
    let mut k = 0;
    while k < seen.len() {
        let p = w.table.place(seen[k]);
        let r = w.record(heap, p);
        let mut next: Vec<usize> = r.reads.items.clone();
        if r.global {
            let (d, l) = match &w.ctx.program.exprs.nodes[p.expr] {
                Node::Given(l, _) => (instance_definition(heap, frame_instance(heap, p.frame)), *l),
                _ => panic!("a place with global reads is a given"),
            };
            next.extend(w.global_places(heap, d, l).items);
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

/// The keys of the `given`s that no argument binds among concrete places.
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

/// Every root a node is at (path ids): the labels of every path of edges from node 0.
fn roots_of(heap: &mut Heap, cl: &Closed) -> Vec<Vec<usize>> {
    let mut roots: Vec<Vec<usize>> = vec![Vec::new(); cl.contexts.len()];
    let mut work: Vec<(usize, usize)> = vec![(0, 0)];
    while let Some((n, r)) = work.pop() {
        if !roots[n].contains(&r) {
            roots[n].push(r);
        }
        for e in &cl.edges {
            if e.from == n {
                let mut segs = path_segments(heap, r);
                segs.extend(path_segments(heap, e.path));
                work.push((e.to, path_of(heap, &segs)));
            }
        }
    }
    roots
}

/// The key of a `given` met at a root.
fn given_key(heap: &mut Heap, root: usize, instance: usize, label: usize) -> usize {
    let mut segs = path_segments(heap, root);
    segs.extend(path_segments(heap, instance));
    segs.push(Seg::Label(label));
    path_of(heap, &segs)
}

/// The closure of the machine at concrete places, and the keys of its `given`s.
fn expand(w: &mut World, heap: &mut Heap, cl: &Closed) -> (Vec<usize>, Vec<usize>) {
    let roots = roots_of(heap, cl);
    let mut ren = Renamer::new();
    let mut places = Vec::new();
    for (n, at) in roots.iter().enumerate() {
        assert!(n == 0 || !at.is_empty(), "every node is entered");
        for r in at {
            let concrete = *r;
            for c in cl.places[n].items.clone() {
                let p = w.table.place(c);
                let q = if n == 0 || concrete == cl.contexts[n].base {
                    p
                } else {
                    ren.place(
                        heap,
                        Swap {
                            a: cl.contexts[n].base,
                            b: concrete,
                        },
                        p,
                    )
                };
                let id = w.id(q);
                if !places.contains(&id) {
                    places.push(id);
                }
            }
        }
    }
    let mut keys = Vec::new();
    for g in &cl.givens {
        assert!(!has_zero(heap, g.instance));
        for r in &roots[g.node] {
            let k = given_key(heap, *r, g.instance, g.label);
            if !keys.contains(&k) {
                keys.push(k);
            }
        }
    }
    (places, keys)
}

fn same_sets(a: &[usize], b: &[usize]) -> bool {
    a.len() == b.len() && a.iter().all(|x| b.contains(x))
}

/// The machine and the brute force agree on an entry, for both closures. The keys of the pending
/// `given`s.
fn check_closures(w: &mut World, heap: &mut Heap, entry: Place) -> (Closed, Closed) {
    let mut out = Vec::new();
    for closure in [Closure::Reaches, Closure::Pending] {
        let cl = close(w, heap, entry, closure);
        let brute = brute_close(w, heap, entry, closure);
        let (places, keys) = expand(w, heap, &cl);
        assert!(same_sets(&places, &brute), "places of the closure");
        let bkeys = given_keys(w, heap, &brute);
        assert!(same_sets(&keys, &bkeys), "keys of the givens");
        out.push(cl);
    }
    let pending = out.pop().unwrap();
    let reaches = out.pop().unwrap();
    (reaches, pending)
}

/// The keys (with the position 0) of the `given`s of a closure, without a fallback when `needed`.
fn keys_of(heap: &mut Heap, cl: &Closed, needed: bool) -> Vec<usize> {
    let roots = roots_of(heap, cl);
    let mut out = Vec::new();
    for g in &cl.givens {
        if needed && g.fallback {
            continue;
        }
        for r in &roots[g.node] {
            let k = given_key(heap, *r, g.instance, g.label);
            if !out.contains(&k) {
                out.push(k);
            }
        }
    }
    out
}

/// A set of keys is the set of keys of some parts.
fn same_keys(a: &[usize], b: &[Vec<Seg>], heap: &mut Heap) -> bool {
    let ids: Vec<usize> = b.iter().map(|segs| path_of(heap, segs)).collect();
    same_sets(a, &ids)
}

// ---------------------------------------------------------------------------------------------
// Must by brute force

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

/// The places the rules of `Must` at a place need, at concrete places, and its set from theirs.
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

fn must_rule(w: &mut World, heap: &mut Heap, p: Place, snap: &mut Snapshot) -> Ks {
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
                if fb.is_none() && !has_zero(heap, path) {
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
            // MustChoose over bs.reverse, unfolded from the first read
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
            let r = w.record(heap, at(*e));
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

/// The least fixpoint of `Must` over the concrete places its rules meet from a place.
pub(crate) fn brute_must(w: &mut World, heap: &mut Heap, entry: Place) -> Ks {
    let mut places: Vec<Place> = vec![entry];
    let mut sets: Vec<Ks> = vec![Ks::Keys(Vec::new())];
    loop {
        let mut changed = false;
        let mut k = 0;
        while k < places.len() {
            let p = places[k];
            let mut snap = Snapshot {
                places: places.clone(),
                sets: sets.clone(),
                met: Vec::new(),
            };
            let s = must_rule(w, heap, p, &mut snap);
            for q in snap.met {
                if !places
                    .iter()
                    .any(|x| x.frame == q.frame && x.expr == q.expr)
                {
                    places.push(q);
                    sets.push(Ks::Keys(Vec::new()));
                    changed = true;
                }
            }
            if !same_ks(&s, &sets[k]) {
                sets[k] = uni(&sets[k], &s);
                changed = true;
            }
            k += 1;
        }
        if !changed {
            return sets[0].clone();
        }
    }
}

pub(crate) fn must_ks(m: MustKeys) -> Ks {
    match m {
        MustKeys::All => Ks::All,
        MustKeys::Keys(ks) => Ks::Keys(ks),
    }
}

/// `must` and the brute force agree; the set.
fn check_must(w: &mut World, heap: &mut Heap, p: Place) -> Ks {
    let m = must_ks(must(w, heap, p));
    let b = brute_must(w, heap, p);
    assert!(same_ks(&m, &b), "must {:?} and the brute force {:?}", m, b);
    m
}

// ---------------------------------------------------------------------------------------------
// Programs

/// Recursive rows. The root: `items` (label 0), a list of rows of `1` with no fallback, `total`
/// (label 1) the sum of the `total`s of the rows, and, when `two`, `others` (label 3), a second
/// list of rows of `1`, summed into `both` (label 4). A row: `rows` (label 0), a list of rows of
/// `1`, `v` (label 1) a number with no fallback, and `total` (label 2) `v` plus the sum of the
/// `total`s of its rows.
fn rows_program(two: bool) -> Prepared {
    let mut e = Exprs::new();
    let list = e.intern(Node::Given(0, None));
    let others = e.intern(Node::Given(3, None));
    let v = e.intern(Node::Given(1, None));
    let name0 = e.intern(Node::Name(0));
    let name1 = e.intern(Node::Name(1));
    let name3 = e.intern(Node::Name(3));
    let b0 = e.intern(Node::Binder(0));
    let pt = e.intern(Node::Project(b0, 2, vec![1], num_ty()));
    let sum0 = e.intern(Node::Sum(name0, pt, Elem::Number));
    let sum3 = e.intern(Node::Sum(name3, pt, Elem::Number));
    let row_total = e.intern(Node::Prim(Op::Add, vec![name1, sum0]));
    let both = e.intern(Node::Prim(Op::Add, vec![sum0, sum3]));
    let mut root = vec![member(0, rows_ty(), list), member(1, num_ty(), sum0)];
    if two {
        root.push(member(3, rows_ty(), others));
        root.push(member(4, num_ty(), both));
    }
    prepared(
        e,
        vec![
            def(root),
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
fn recursive_rows_unsupplied() {
    let p = rows_program(false);
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let roots = ctx.root_places(&mut heap);
    for limit in 1..4 {
        let mut w = World::new(ctx, Kind::Widening, limit, DEEP);
        let (_, pending) = check_closures(&mut w, &mut heap, roots[1]);
        // needed: [items], and per depth k ≤ limit, [items,0,(rows,0)^(k-1), v] and [.., rows]
        let mut expected: Vec<Vec<Seg>> = vec![vec![Seg::Label(0)]];
        let mut pre = vec![Seg::Label(0), Seg::Position(0)];
        for _ in 0..limit {
            let mut a = pre.clone();
            a.push(Seg::Label(1));
            let mut b = pre.clone();
            b.push(Seg::Label(0));
            expected.push(a);
            expected.push(b);
            pre.extend([Seg::Label(0), Seg::Position(0)]);
        }
        let got = keys_of(&mut heap, &pending, true);
        assert!(
            same_keys(&got, &expected, &mut heap),
            "limit {}: {:?}",
            limit,
            got
        );
        // one region node per depth, each entered at the member `total` of its row
        assert_eq!(pending.contexts.len(), limit + 1);
        assert_eq!(pending.edges.len(), limit);
        for (n, c) in pending.contexts.iter().enumerate().skip(1) {
            assert_eq!(c.rows, n);
            assert_eq!(c.definition, 1);
        }
    }
}

#[test]
fn recursive_rows_partly_supplied() {
    // `items` has two rows; the first has `v`; the rows of each row are not supplied
    let p = rows_program(false);
    let mut heap = Heap::new();
    let mut request = Request::new();
    let k_items = key(&mut heap, &[Seg::Label(0)]);
    let k_v1 = key(&mut heap, &[Seg::Label(0), Seg::Position(1), Seg::Label(1)]);
    let r_items = request.add(ReqVal::Rows(2));
    let r_v1 = request.add(ReqVal::Num(rationals::from_i64(7)));
    request.supply(k_items, r_items);
    request.supply(k_v1, r_v1);
    let ctx = Ctx::new(&p, &request);
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Widening, 3, DEEP);
    let (reaches, pending) = check_closures(&mut w, &mut heap, roots[1]);
    let got = keys_of(&mut heap, &pending, true);
    // the supplied keys are no longer pending; the rows of each row at the position 0 are
    let l = |x| Seg::Label(x);
    let p0 = Seg::Position(0);
    let expected = vec![
        vec![l(0), Seg::Position(2), l(1)],
        vec![l(0), Seg::Position(1), l(0)],
        vec![l(0), Seg::Position(2), l(0)],
        vec![l(0), Seg::Position(1), l(0), p0, l(1)],
        vec![l(0), Seg::Position(1), l(0), p0, l(0)],
        vec![l(0), Seg::Position(2), l(0), p0, l(1)],
        vec![l(0), Seg::Position(2), l(0), p0, l(0)],
        vec![l(0), Seg::Position(1), l(0), p0, l(0), p0, l(1)],
        vec![l(0), Seg::Position(1), l(0), p0, l(0), p0, l(0)],
        vec![l(0), Seg::Position(2), l(0), p0, l(0), p0, l(1)],
        vec![l(0), Seg::Position(2), l(0), p0, l(0), p0, l(0)],
    ];
    assert!(same_keys(&got, &expected, &mut heap), "{:?}", got);
    // the regions below the two rows are one class per depth, so they share nodes
    assert_eq!(pending.contexts.len(), 3);
    // Reaches also has the supplied keys
    let all = keys_of(&mut heap, &reaches, false);
    let k_v1 = key(&mut heap, &[l(0), Seg::Position(1), l(1)]);
    assert!(all.contains(&k_items) && all.contains(&k_v1));
    let supplied: Vec<_> = reaches
        .givens
        .iter()
        .filter(|g| g.supplied.is_some())
        .collect();
    assert_eq!(supplied.len(), 2);
}

#[test]
fn two_lists_of_one_class_share_their_nodes() {
    let p = rows_program(true);
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Widening, 2, DEEP);
    let (_, pending) = check_closures(&mut w, &mut heap, roots[3]);
    // [items,0] and [others,0] are one class: one node per depth, two edges from node 0
    assert_eq!(pending.contexts.len(), 3);
    assert_eq!(pending.edges.iter().filter(|e| e.from == 0).count(), 2);
    let got = keys_of(&mut heap, &pending, true);
    // [items], [others], and below each of the two roots 2 keys at depth 1 and 2 at depth 2
    assert_eq!(got.len(), 2 + 2 * 4);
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
        let mut w = World::new(ctx, Kind::Widening, 2, DEEP);
        let (reaches, pending) = check_closures(&mut w, &mut heap, roots[2]);
        let needed = keys_of(&mut heap, &pending, true);
        assert!(same_keys(&needed, &[vec![Seg::Label(1)]], &mut heap));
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
        let mut w = World::new(ctx, Kind::Widening, 2, DEEP);
        let (reaches, pending) = check_closures(&mut w, &mut heap, roots[2]);
        assert!(pending.places[0].is_empty());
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
        let mut w = World::new(ctx, Kind::Widening, 2, DEEP);
        let (reaches, _) = check_closures(&mut w, &mut heap, roots[2]);
        let all = keys_of(&mut heap, &reaches, false);
        assert!(same_keys(&all, &[vec![Seg::Label(0)]], &mut heap));
    }
    // must: a given with a fallback must have nothing (a request may supply it or not)
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Accepting, 2, DEEP);
    assert_eq!(
        check_must(&mut w, &mut heap, roots[2]),
        Ks::Keys(Vec::new())
    );
    assert_eq!(check_must(&mut w, &mut heap, roots[1]), Ks::Keys(vec![k1]));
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
        let mut w = World::new(ctx, Kind::Widening, 2, DEEP);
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
        let mut w = World::new(ctx, Kind::Widening, 2, DEEP);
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
        let mut w = World::new(ctx, Kind::Widening, 2, DEEP);
        let (reaches, pending) = check_closures(&mut w, &mut heap, roots[0]);
        assert!(pending.givens.is_empty());
        assert!(same_keys(
            &keys_of(&mut heap, &reaches, false),
            &[l(0), l(1)],
            &mut heap
        ));
    }
    // must: g must have its own key only (a value need not name the unit)
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Accepting, 2, DEEP);
    let k0 = key(&mut heap, &[Seg::Label(0)]);
    assert_eq!(check_must(&mut w, &mut heap, roots[0]), Ks::Keys(vec![k0]));
}

#[test]
fn must_of_recursive_rows() {
    let p = rows_program(false);
    let mut heap = Heap::new();
    let empty = Request::new();
    let actx = Ctx::new(&p, &empty);
    let l = |x| Seg::Label(x);
    // unsupplied: the answer places of the root
    let roots = actx.root_places(&mut heap);
    let mut w = World::new(actx, Kind::Accepting, 3, DEEP);
    let k_items = key(&mut heap, &[l(0)]);
    assert_eq!(
        check_must(&mut w, &mut heap, roots[1]),
        Ks::Keys(vec![k_items])
    );
    // the places of a row at the position 0 must have nothing (no key of them is one request's)
    let r0 = key(&mut heap, &[l(0), Seg::Position(0)]);
    let row0 = make_instance(&mut heap, 1, r0, Vec::new());
    let tot = ctx_member(actx, &mut heap, row0, 2);
    assert_eq!(check_must(&mut w, &mut heap, tot), Ks::Keys(Vec::new()));
    // the places of supplied rows (partly supplied request): v and the rows of the row
    for pos in [1, 2] {
        let rk = key(&mut heap, &[l(0), Seg::Position(pos)]);
        let row = make_instance(&mut heap, 1, rk, Vec::new());
        let tot = ctx_member(actx, &mut heap, row, 2);
        let kv = key(&mut heap, &[l(0), Seg::Position(pos), l(1)]);
        let kr = key(&mut heap, &[l(0), Seg::Position(pos), l(0)]);
        let got = check_must(&mut w, &mut heap, tot);
        assert!(same_ks(&got, &Ks::Keys(vec![kv, kr])), "{:?}", got);
    }
}

fn ctx_member(ctx: Ctx, heap: &mut Heap, instance: usize, l: usize) -> Place {
    let d = instance_definition(heap, instance);
    let e = ctx.member_expr(d, l).unwrap();
    member_place(heap, instance, l, e)
}

#[test]
fn must_of_junctions_choose_projections_and_violate() {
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
    let mut w = World::new(ctx, Kind::Accepting, 2, DEEP);
    let ka = key(&mut heap, &[Seg::Label(0)]);
    let kb = key(&mut heap, &[Seg::Label(1)]);
    let ky = key(&mut heap, &[Seg::Application(0), Seg::Label(2)]);
    // and, or: the keys every operand must have
    assert_eq!(
        check_must(&mut w, &mut heap, roots[3]),
        Ks::Keys(Vec::new())
    );
    assert_eq!(
        check_must(&mut w, &mut heap, roots[4]),
        Ks::Keys(Vec::new())
    );
    // choose: read (a, b) first: a; else (b ∩ ((c ∪ (a ∩ b)))) = nothing more
    assert_eq!(check_must(&mut w, &mut heap, roots[5]), Ks::Keys(vec![ka]));
    // projection: what the member must have in the instance, x bound to a
    let got = check_must(&mut w, &mut heap, roots[7]);
    assert!(same_ks(&got, &Ks::Keys(vec![ka, ky])), "{:?}", got);
    assert_eq!(check_must(&mut w, &mut heap, roots[10]), Ks::Keys(vec![ka]));
    // violate never gives a value
    assert_eq!(check_must(&mut w, &mut heap, roots[8]), Ks::All);
    assert_eq!(check_must(&mut w, &mut heap, roots[9]), Ks::All);
    // and of a key and a violation: the key
    assert_eq!(check_must(&mut w, &mut heap, roots[11]), Ks::Keys(vec![ka]));
    // and of two keys: none; or of a key with itself: the key
    assert_eq!(check_must(&mut w, &mut heap, roots[12]), Ks::Keys(vec![kb]));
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
    let p0 = Seg::Position(0);
    {
        let request = Request::new();
        let ctx = Ctx::new(&p, &request);
        let roots = ctx.root_places(&mut heap);
        let mut w = World::new(ctx, Kind::Widening, 2, DEEP);
        let (reaches, pending) = check_closures(&mut w, &mut heap, roots[1]);
        let needed = keys_of(&mut heap, &pending, true);
        let expected = [vec![l(0)], vec![l(0), p0, l(0)], vec![l(0), p0, l(1)]];
        assert!(same_keys(&needed, &expected, &mut heap), "{:?}", needed);
        // the size of the row is a global read of `g`, entered from node 0
        assert!(pending.edges.iter().all(|e| e.from == 0));
        let all = keys_of(&mut heap, &reaches, false);
        assert!(same_keys(&all, &expected, &mut heap));
    }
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
        let mut w = World::new(ctx, Kind::Widening, 2, DEEP);
        let (reaches, pending) = check_closures(&mut w, &mut heap, roots[1]);
        let needed = keys_of(&mut heap, &pending, true);
        let p2 = Seg::Position(2);
        let expected = [vec![l(0), p2, l(0)], vec![l(0), p2, l(1)]];
        assert!(same_keys(&needed, &expected, &mut heap), "{:?}", needed);
        let all = keys_of(&mut heap, &reaches, false);
        assert!(all.contains(&k_g1) && all.contains(&k_s1) && all.contains(&k_items));
    }
    // must: the total must have items only (a row may be supplied or not)
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let roots = ctx.root_places(&mut heap);
    let mut w = World::new(ctx, Kind::Accepting, 2, DEEP);
    let k_items = key(&mut heap, &[l(0)]);
    assert_eq!(
        check_must(&mut w, &mut heap, roots[1]),
        Ks::Keys(vec![k_items])
    );
}
