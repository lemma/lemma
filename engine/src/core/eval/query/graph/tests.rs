//! Key graphs against the Lean definitions.
//!
//! `KeyGraph.Spells` of a built graph is compared with a key set computed by brute force from its
//! definition: the keys that the chains added match (`Key.Matches`), and for the site walk the keys
//! that `nameable_iff` names, from every site path below them (`Evidence.site`). `Consults` is
//! checked through the closures of the machine, with an amount whose dimension is or is not in the
//! integer span of the units it may name.

use super::{
    key_of_fallback, known_graph, nameable_units, needed_graph, reach_graph, seg_spells, site_walk,
    Ends, GraphBuilder, KeyGraph, SegPat,
};
use crate::eval::context::{Ctx, Prepared};
use crate::eval::heap::{Heap, Seg};
use crate::eval::query::canon::path_of;
use crate::eval::query::machine::{close, Closure};
use crate::eval::query::world::{Kind, World};
use crate::eval::request::{ReqFactor, ReqVal, Request};
use crate::ir::annotations::{AnnNode, Annotations, MemberAnn, UnitRank};
use crate::ir::program::{Definition, Exprs, MeasureDecl, Member, Node, Program, Table, UnitRow};
use crate::ir::syntax::{Elem, Meas, Ty};
use crate::math::rationals;

const DEEP: usize = 1000;

fn num_ty() -> Ty {
    Ty::Elem(Elem::Number)
}

fn amount_ty(dim: Vec<(usize, i64)>) -> Ty {
    Ty::Elem(Elem::Measure(Meas::Dimension(dim)))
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

/// A definition with the units `(measure, unit)` of `units`, each of the size `size`.
fn unit_def(members: Vec<Member>, units: &[(usize, usize)], size: usize) -> Definition {
    let mut tables: Vec<Table> = Vec::new();
    for &(m, u) in units {
        match tables.iter_mut().find(|t| t.measure == m) {
            Some(t) => t.rows.push(UnitRow { name: u, size }),
            None => tables.push(Table {
                measure: m,
                rows: vec![UnitRow { name: u, size }],
            }),
        }
    }
    Definition {
        members,
        key: Vec::new(),
        tables,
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

/// The member `(d, l)` ranks `member_rank`, and each unit `(definition, measure, unit)` of
/// `units` ranks `unit_rank`.
fn ranked(
    d: usize,
    l: usize,
    member_rank: usize,
    units: &[(usize, usize, usize)],
    unit_rank: usize,
) -> Annotations {
    Annotations {
        nodes: vec![AnnNode {
            rank: member_rank,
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
        unit_ranks: units
            .iter()
            .map(|&(definition, measure, unit)| UnitRank {
                definition,
                measure,
                unit,
                rank: unit_rank,
            })
            .collect(),
    }
}

fn prepared(
    exprs: Exprs,
    definitions: Vec<Definition>,
    measures: Vec<MeasureDecl>,
    annotations: Annotations,
) -> Prepared {
    Prepared::new(
        Program {
            exprs,
            definitions,
            measures,
            root: 0,
        },
        annotations,
    )
}

fn num(e: &mut Exprs, n: i64) -> usize {
    e.intern(Node::Number(rationals::from_i64(n)))
}

// ---------------------------------------------------------------------------------------------
// Keys by brute force

/// Lean `Segment.Matches` and `Key.Matches`.
fn seg_matches(k: Seg, s: Seg) -> bool {
    match (k, s) {
        (Seg::Position(0), Seg::Position(j)) => j >= 1,
        (Seg::Label(a), Seg::Label(b)) => a == b,
        (Seg::Application(a), Seg::Application(b)) => a == b,
        (Seg::Position(a), Seg::Position(b)) => a == b,
        _ => false,
    }
}

pub(crate) fn key_matches(k: &[Seg], s: &[Seg]) -> bool {
    k.len() == s.len() && k.iter().zip(s).all(|(a, b)| seg_matches(*a, *b))
}

/// Every key over an alphabet, of at most `len` parts.
pub(crate) fn all_keys(alphabet: &[Seg], len: usize) -> Vec<Vec<Seg>> {
    let mut out: Vec<Vec<Seg>> = vec![Vec::new()];
    let mut layer: Vec<Vec<Seg>> = vec![Vec::new()];
    for _ in 0..len {
        let mut next = Vec::new();
        for k in &layer {
            for &s in alphabet {
                let mut k2 = k.clone();
                k2.push(s);
                next.push(k2);
            }
        }
        out.extend(next.iter().cloned());
        layer = next;
    }
    out
}

/// Lean `Key.rows`: the positions right after a label.
pub(crate) fn rows_of(k: &[Seg]) -> usize {
    (1..k.len())
        .filter(|&i| matches!(k[i], Seg::Position(_)) && matches!(k[i - 1], Seg::Label(_)))
        .count()
}

/// A key as text.
pub(crate) fn show(k: &[Seg]) -> String {
    let parts: Vec<String> = k
        .iter()
        .map(|s| match s {
            Seg::Label(l) => format!("label {}", l),
            Seg::Application(n) => format!("application {}", n),
            Seg::Position(j) => format!("position {}", j),
        })
        .collect();
    format!("[{}]", parts.join(", "))
}

/// A little generator of numbers, so that the cases are fixed.
struct Lcg(u64);

impl Lcg {
    fn next(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((self.0 >> 33) as usize) % n
    }
}

// ---------------------------------------------------------------------------------------------
// The graph and the builder

#[test]
fn a_part_spells_as_in_lean() {
    assert!(seg_spells(SegPat::Label(3), Seg::Label(3)));
    assert!(!seg_spells(SegPat::Label(3), Seg::Label(4)));
    assert!(!seg_spells(SegPat::Label(3), Seg::Application(3)));
    assert!(seg_spells(SegPat::Application(2), Seg::Application(2)));
    assert!(seg_spells(SegPat::Positions(2, 4), Seg::Position(2)));
    assert!(seg_spells(SegPat::Positions(2, 4), Seg::Position(4)));
    assert!(!seg_spells(SegPat::Positions(2, 4), Seg::Position(5)));
    assert!(!seg_spells(SegPat::Positions(0, 4), Seg::Position(1)));
    assert!(seg_spells(SegPat::AnyPosition, Seg::Position(1)));
    assert!(!seg_spells(SegPat::AnyPosition, Seg::Position(0)));
    assert!(!seg_spells(SegPat::AnyPosition, Seg::Label(1)));
}

#[test]
fn a_chain_spells_the_keys_its_key_matches() {
    // chain_spells: Key.Matches p k ↔ (chain p).Spells k
    let alphabet = [
        Seg::Label(0),
        Seg::Label(1),
        Seg::Application(0),
        Seg::Position(0),
        Seg::Position(1),
        Seg::Position(2),
    ];
    let requests = [
        Seg::Label(0),
        Seg::Label(1),
        Seg::Application(0),
        Seg::Position(1),
        Seg::Position(2),
        Seg::Position(3),
    ];
    let keys = all_keys(&requests, 4);
    for p in all_keys(&alphabet, 3) {
        let g = KeyGraph::chain(&p);
        assert_eq!(g.nodes, p.len() + 1);
        assert_eq!(g.size(), 2 * p.len() + 1);
        for k in &keys {
            assert_eq!(g.spells(k), key_matches(&p, k), "{} {}", show(&p), show(k));
        }
    }
}

#[test]
fn the_builder_spells_the_keys_its_chains_match() {
    let alphabet = [
        Seg::Label(0),
        Seg::Label(1),
        Seg::Application(0),
        Seg::Position(0),
        Seg::Position(1),
        Seg::Position(2),
    ];
    let requests = [
        Seg::Label(0),
        Seg::Label(1),
        Seg::Application(0),
        Seg::Position(1),
        Seg::Position(2),
        Seg::Position(3),
    ];
    let keys = all_keys(&requests, 4);
    let mut rng = Lcg(7);
    for case in 0..40 {
        let mut b = GraphBuilder::new();
        let mut chains: Vec<Vec<Seg>> = Vec::new();
        let count = 1 + rng.next(6);
        for _ in 0..count {
            let len = 1 + rng.next(4);
            let k: Vec<Seg> = (0..len)
                .map(|_| alphabet[rng.next(alphabet.len())])
                .collect();
            let e = b.end_node();
            b.chain_to(0, &k, e);
            chains.push(k);
        }
        // nodes and edges that spell nothing: a node no end is reached from, a node not reached
        let dead = b.fresh();
        b.edge(0, SegPat::Label(9), dead);
        let lost = b.fresh();
        let e = b.end_node();
        b.edge(lost, SegPat::Label(8), e);
        let before = b.node_count();
        // the same chains again add nothing
        for k in &chains {
            let e = b.end_node();
            b.chain_to(0, k, e);
        }
        assert_eq!(b.node_count(), before);
        let g = b.finish();
        for k in &keys {
            let brute = chains.iter().any(|c| key_matches(c, k));
            assert_eq!(g.spells(k), brute, "case {} {}", case, show(k));
        }
        // every node kept is on a path from the start to an end
        assert!(g.nodes < before);
        assert!(!g
            .edges
            .iter()
            .any(|&(_, p, _)| matches!(p, SegPat::Label(8) | SegPat::Label(9))));
    }
}

#[test]
fn the_builder_keeps_each_node_edge_and_end_once() {
    let mut b = GraphBuilder::new();
    let x = b.node((7, 1, 2));
    assert_eq!(b.node((7, 1, 2)), x);
    assert_ne!(b.node((7, 1, 3)), x);
    assert!(b.edge(0, SegPat::Positions(1, 3), x));
    assert!(!b.edge(0, SegPat::Positions(1, 3), x));
    assert!(b.edge(0, SegPat::Positions(1, 4), x));
    assert!(b.end(x));
    assert!(!b.end(x));
    assert!(b.bind((8, 0, 0), x));
    assert!(!b.bind((8, 0, 0), 0));
    assert_eq!(b.find((8, 0, 0)), Some(x));
    let g = b.finish();
    assert_eq!(g.nodes, 2);
    assert_eq!(g.edges.len(), 2);
    assert_eq!(g.ends, vec![1]);
    assert!(g.spells(&[Seg::Position(4)]));
    assert!(!g.spells(&[Seg::Position(5)]));
    assert!(!g.spells(&[]));
}

// ---------------------------------------------------------------------------------------------
// The site walk

/// Definitions: 0 the root, with `rows` (0, rows of 1), `app` (1, the application 5 of 2),
/// `other` (2, rows of 3) and `g` (3, an amount of the measure 0, ranked above every unit); 1 a
/// row with `sub` (0, rows of 1, with a fallback) and `deep` (1, rows of 4); 2 with `items` (0,
/// rows of 4); 3 with a number; 4 with the unit 0 of the measure 0.
fn walk_program() -> Prepared {
    let mut e = Exprs::new();
    let n1 = num(&mut e, 1);
    let rows = e.intern(Node::Given(0, None));
    let app = e.intern(Node::Apply(2, 5, Vec::new()));
    let other = e.intern(Node::Given(2, None));
    let g = e.intern(Node::Given(3, None));
    let empty = e.intern(Node::List(Vec::new(), Elem::Row(1)));
    let sub = e.intern(Node::Given(0, Some(empty)));
    let deep = e.intern(Node::Given(1, None));
    let items = e.intern(Node::Given(0, None));
    prepared(
        e,
        vec![
            def(vec![
                member(0, Ty::List(Elem::Row(1)), rows),
                member(1, Ty::Elem(Elem::Inst(vec![2])), app),
                member(2, Ty::List(Elem::Row(3)), other),
                member(3, amount_ty(vec![(0, 1)]), g),
            ]),
            def(vec![
                member(0, Ty::List(Elem::Row(1)), sub),
                member(1, Ty::List(Elem::Row(4)), deep),
            ]),
            def(vec![member(0, Ty::List(Elem::Row(4)), items)]),
            def(vec![member(0, num_ty(), n1)]),
            unit_def(Vec::new(), &[(0, 0)], n1),
        ],
        vec![MeasureDecl::Own],
        ranked(0, 3, 5, &[(4, 0, 0)], 1),
    )
}

/// The keys of `nameable_iff`, second conjunct, by brute force: `κ = q ++ [label l]` with
/// `Key.rows κ ≤ limit` and a site path `κ ++ [position 1] ++ rest` (`rest` of at most two parts)
/// whose site is the definition of a unit; with `fallback`, only those whose member has one.
fn brute_walk(
    ctx: Ctx,
    heap: &mut Heap,
    k: &[Seg],
    unit_defs: &[usize],
    limit: usize,
    fallback: bool,
    rests: &[Vec<Seg>],
) -> bool {
    if !matches!(k.last(), Some(Seg::Label(_))) || rows_of(k) > limit {
        return false;
    }
    let found = rests.iter().any(|rest| {
        let mut p = k.to_vec();
        p.push(Seg::Position(1));
        p.extend(rest.iter().cloned());
        let id = path_of(heap, &p);
        matches!(ctx.site(heap, id), Some(d) if unit_defs.contains(&d))
    });
    if !fallback {
        return found;
    }
    let id = path_of(heap, k);
    found && key_of_fallback(ctx, heap, id)
}

#[test]
fn the_site_walk_spells_the_keys_of_nameable_iff() {
    let p = walk_program();
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let units = nameable_units(ctx, 0, 3);
    assert_eq!(units, vec![(4, 0, 0)]);
    let alphabet = [
        Seg::Label(0),
        Seg::Label(1),
        Seg::Label(2),
        Seg::Application(5),
        Seg::Position(1),
        Seg::Position(2),
    ];
    let keys = all_keys(&alphabet, 5);
    let rests = all_keys(&alphabet, 2);
    for limit in 0..3 {
        for ends in [Ends::All, Ends::Fallback] {
            let mut b = GraphBuilder::new();
            site_walk(ctx, &mut b, 0, &units, limit, ends);
            let g = b.finish();
            let mut spelled = 0;
            for k in &keys {
                let brute = brute_walk(
                    ctx,
                    &mut heap,
                    k,
                    &[4],
                    limit,
                    ends == Ends::Fallback,
                    &rests,
                );
                assert_eq!(g.spells(k), brute, "limit {} {}", limit, show(k));
                if brute {
                    spelled += 1;
                }
            }
            // a `sub` (the only member with a fallback) is below a row
            assert_eq!(spelled > 0, limit > 0 || ends == Ends::All);
        }
    }
    // the keys by hand, limit 1: rows, app items, and below a row of rows its sub and deep
    let mut b = GraphBuilder::new();
    site_walk(ctx, &mut b, 0, &units, 1, Ends::All);
    let g = b.finish();
    let (l, a, q) = (Seg::Label, Seg::Application, Seg::Position);
    assert!(g.spells(&[l(0)]));
    assert!(g.spells(&[a(5), l(0)]));
    assert!(g.spells(&[l(0), q(7), l(0)]));
    assert!(g.spells(&[l(0), q(7), l(1)]));
    assert!(!g.spells(&[l(2)]));
    assert!(!g.spells(&[l(0), q(7), l(0), q(1), l(1)]));
}

// ---------------------------------------------------------------------------------------------
// Consults with the Hermite normal form

/// The root: `g` (0), a `given` amount of the dimension `dim`, ranked 5, and `rows` (1), rows of 1
/// with a fallback or none; the row (1) has the units `units` of size 10, ranked 1.
fn amount_program(
    dim: Vec<(usize, i64)>,
    measures: Vec<MeasureDecl>,
    units: &[(usize, usize)],
    rows_fallback: bool,
) -> Prepared {
    let mut e = Exprs::new();
    let n10 = num(&mut e, 10);
    let g = e.intern(Node::Given(0, None));
    let empty = e.intern(Node::List(Vec::new(), Elem::Row(1)));
    let rows = e.intern(Node::Given(
        1,
        if rows_fallback { Some(empty) } else { None },
    ));
    let ranks: Vec<(usize, usize, usize)> = units.iter().map(|&(m, u)| (1, m, u)).collect();
    prepared(
        e,
        vec![
            def(vec![
                member(0, amount_ty(dim), g),
                member(1, Ty::List(Elem::Row(1)), rows),
            ]),
            unit_def(Vec::new(), units, n10),
        ],
        measures,
        ranked(0, 0, 5, &ranks, 1),
    )
}

/// The reach and `known` of the `given` `g` of the root.
fn reach_and_known(p: &Prepared, request: &Request, heap: &mut Heap) -> (KeyGraph, KeyGraph) {
    let ctx = Ctx::new(p, request);
    let roots = ctx.root_places(heap);
    let mut w = World::new(ctx, Kind::Widening, 2, DEEP);
    let cl = close(&mut w, heap, roots[0], Closure::Reaches);
    let reach = reach_graph(&mut w, heap, &cl);
    let known = known_graph(&mut w, heap, &cl);
    (reach, known)
}

#[test]
fn an_amount_in_the_integer_span_consults_the_rows_of_its_units() {
    let (l, q) = (Seg::Label, Seg::Position);
    let mut heap = Heap::new();
    let request = Request::new();
    // length of a unit of length: [g] and [rows]
    let p = amount_program(vec![(0, 1)], vec![MeasureDecl::Own], &[(0, 0)], false);
    let ctx = Ctx::new(&p, &request);
    assert_eq!(nameable_units(ctx, 0, 0), vec![(1, 0, 0)]);
    let (reach, known) = reach_and_known(&p, &request, &mut heap);
    assert!(reach.spells(&[l(0)]));
    assert!(reach.spells(&[l(1)]));
    assert!(!reach.spells(&[l(1), q(1), l(0)]));
    // nothing has a value
    assert!(!known.spells(&[l(0)]));
    assert!(!known.spells(&[l(1)]));
    // 1 = 3 * 3 - 2 * 4: the span of 4 and 3 times a length holds a length
    let p = amount_program(
        vec![(0, 1)],
        vec![
            MeasureDecl::Own,
            MeasureDecl::Derived(vec![(0, 4)]),
            MeasureDecl::Derived(vec![(0, 3)]),
        ],
        &[(1, 0), (2, 0)],
        true,
    );
    let ctx = Ctx::new(&p, &request);
    assert_eq!(nameable_units(ctx, 0, 0), vec![(1, 1, 0), (1, 2, 0)]);
    let (reach, known) = reach_and_known(&p, &request, &mut heap);
    assert!(reach.spells(&[l(0)]));
    assert!(reach.spells(&[l(1)]));
    // rows has a fallback
    assert!(known.spells(&[l(1)]));
    assert!(!known.spells(&[l(0)]));
}

#[test]
fn an_amount_outside_the_integer_span_consults_no_rows() {
    let l = Seg::Label;
    let mut heap = Heap::new();
    let request = Request::new();
    // a length from units of twice a length: in the rational span, not in the integer one
    let p = amount_program(
        vec![(0, 1)],
        vec![MeasureDecl::Own, MeasureDecl::Derived(vec![(0, 2)])],
        &[(1, 0)],
        true,
    );
    let ctx = Ctx::new(&p, &request);
    assert!(nameable_units(ctx, 0, 0).is_empty());
    let (reach, known) = reach_and_known(&p, &request, &mut heap);
    assert!(reach.spells(&[l(0)]));
    assert!(!reach.spells(&[l(1)]));
    assert!(!known.spells(&[l(1)]));
    // twice a length from it is in the span
    let p = amount_program(
        vec![(0, 2)],
        vec![MeasureDecl::Own, MeasureDecl::Derived(vec![(0, 2)])],
        &[(1, 0)],
        true,
    );
    let ctx = Ctx::new(&p, &request);
    assert_eq!(nameable_units(ctx, 0, 0), vec![(1, 1, 0)]);
    let (reach, known) = reach_and_known(&p, &request, &mut heap);
    assert!(reach.spells(&[l(1)]));
    assert!(known.spells(&[l(1)]));
    // an area from units of another measure is not spanned
    let p = amount_program(
        vec![(0, 2)],
        vec![MeasureDecl::Own, MeasureDecl::Own],
        &[(1, 0)],
        true,
    );
    let ctx = Ctx::new(&p, &request);
    assert!(nameable_units(ctx, 0, 0).is_empty());
    // a unit of a rank not lower than the member is not nameable
    let mut e = Exprs::new();
    let n10 = num(&mut e, 10);
    let g = e.intern(Node::Given(0, None));
    let rows = e.intern(Node::Given(1, None));
    let p = prepared(
        e,
        vec![
            def(vec![
                member(0, amount_ty(vec![(0, 1)]), g),
                member(1, Ty::List(Elem::Row(1)), rows),
            ]),
            unit_def(Vec::new(), &[(0, 0)], n10),
        ],
        vec![MeasureDecl::Own],
        ranked(0, 0, 5, &[(1, 0, 0)], 5),
    );
    let ctx = Ctx::new(&p, &request);
    assert!(nameable_units(ctx, 0, 0).is_empty());
    let (reach, _) = reach_and_known(&p, &request, &mut heap);
    assert!(!reach.spells(&[l(1)]));
}

#[test]
fn a_supplied_amount_consults_the_rows_it_names() {
    let (l, q) = (Seg::Label, Seg::Position);
    let mut heap = Heap::new();
    let p = amount_program(vec![(0, 1)], vec![MeasureDecl::Own], &[(0, 0)], false);
    // g names the unit of the first row of rows, which has one row
    let mut request = Request::new();
    let row = path_of(&mut heap, &[l(1), q(1)]);
    let amount = request.add(ReqVal::Amount(
        rationals::from_i64(3),
        vec![ReqFactor {
            path: row,
            measure: 0,
            unit: 0,
            exponent: 1,
        }],
    ));
    let one = request.add(ReqVal::Rows(1));
    let kg = path_of(&mut heap, &[l(0)]);
    let kr = path_of(&mut heap, &[l(1)]);
    request.supply(kg, amount);
    request.supply(kr, one);
    let (reach, known) = reach_and_known(&p, &request, &mut heap);
    assert!(reach.spells(&[l(0)]));
    assert!(reach.spells(&[l(1)]));
    assert!(known.spells(&[l(0)]));
    assert!(known.spells(&[l(1)]));
    assert!(!known.spells(&[l(1), q(1), l(0)]));
    // without rows supplied: rows is consulted, and has no value
    let mut request = Request::new();
    let amount = request.add(ReqVal::Amount(
        rationals::from_i64(3),
        vec![ReqFactor {
            path: row,
            measure: 0,
            unit: 0,
            exponent: 1,
        }],
    ));
    request.supply(kg, amount);
    let (reach, known) = reach_and_known(&p, &request, &mut heap);
    assert!(reach.spells(&[l(1)]));
    assert!(known.spells(&[l(0)]));
    assert!(!known.spells(&[l(1)]));
    // an amount of another dimension has the wrong shape and names nothing it is read for
    let p2 = amount_program(vec![(0, 2)], vec![MeasureDecl::Own], &[(0, 0)], false);
    let (reach, known) = reach_and_known(&p2, &request, &mut heap);
    assert!(reach.spells(&[l(0)]));
    assert!(!reach.spells(&[l(1)]));
    assert!(known.spells(&[l(0)]));
}

// ---------------------------------------------------------------------------------------------
// Recursive row graphs

/// One definition, the root: `rows` (0) and, with `two`, `more` (2), lists of its own rows with no
/// fallback, and `total` (1), the sum of `total` over the rows of each.
fn recursive_program(two: bool) -> Prepared {
    let mut e = Exprs::new();
    let rows = e.intern(Node::Given(0, None));
    let more = e.intern(Node::Given(2, None));
    let name0 = e.intern(Node::Name(0));
    let name2 = e.intern(Node::Name(2));
    let b0 = e.intern(Node::Binder(0));
    let pt = e.intern(Node::Project(b0, 1, vec![0], num_ty()));
    let sum0 = e.intern(Node::Sum(name0, pt, Elem::Number));
    let sum2 = e.intern(Node::Sum(name2, pt, Elem::Number));
    let both = e.intern(Node::Prim(crate::ir::syntax::Op::Add, vec![sum0, sum2]));
    let mut members = vec![member(0, Ty::List(Elem::Row(0)), rows)];
    if two {
        members.push(member(1, num_ty(), both));
        members.push(member(2, Ty::List(Elem::Row(0)), more));
    } else {
        members.push(member(1, num_ty(), sum0));
    }
    prepared(
        e,
        vec![def(members)],
        vec![MeasureDecl::Own],
        no_annotations(),
    )
}

/// The keys `[l, j1, l, j2, .., l]` through `depth` rows, each label one of `labels`, each
/// position `j`.
fn row_keys_through(labels: &[usize], depth: usize, j: usize) -> Vec<Vec<Seg>> {
    let mut out: Vec<Vec<Seg>> = Vec::new();
    let mut layer: Vec<Vec<Seg>> = vec![Vec::new()];
    for d in 0..=depth {
        let mut next = Vec::new();
        for k in &layer {
            for &l in labels {
                let mut end = k.clone();
                end.push(Seg::Label(l));
                out.push(end.clone());
                if d < depth {
                    end.push(Seg::Position(j));
                    next.push(end);
                }
            }
        }
        layer = next;
    }
    out
}

#[test]
fn one_recursive_list_has_two_n_plus_two_nodes_and_three_n_plus_one_edges() {
    let p = recursive_program(false);
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let roots = ctx.root_places(&mut heap);
    for n in 1..7 {
        let mut w = World::new(ctx, Kind::Widening, n, DEEP);
        let cl = close(&mut w, &mut heap, roots[1], Closure::Pending);
        let g = needed_graph(&heap, &cl);
        assert_eq!(g.nodes, 2 * n + 2, "N = {}", n);
        assert_eq!(g.edges.len(), 3 * n + 1, "N = {}", n);
        // exactly the keys through at most N rows, at any positions
        for j in [1, 3] {
            for k in row_keys_through(&[0], n, j) {
                assert!(g.spells(&k), "{}", show(&k));
            }
            for k in row_keys_through(&[0], n + 1, j) {
                assert_eq!(g.spells(&k), rows_of(&k) <= n, "{}", show(&k));
            }
        }
        assert!(!g.spells(&[Seg::Label(1)]));
        assert!(!g.spells(&[Seg::Label(0), Seg::Position(1)]));
    }
}

#[test]
fn two_recursive_lists_have_two_n_plus_two_nodes_and_five_n_plus_two_edges() {
    let p = recursive_program(true);
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let roots = ctx.root_places(&mut heap);
    for n in 1..6 {
        let mut w = World::new(ctx, Kind::Widening, n, DEEP);
        let cl = close(&mut w, &mut heap, roots[1], Closure::Pending);
        let g = needed_graph(&heap, &cl);
        assert_eq!(g.nodes, 2 * n + 2, "N = {}", n);
        assert_eq!(g.edges.len(), 5 * n + 2, "N = {}", n);
        let keys = row_keys_through(&[0, 2], n + 1, 2);
        assert_eq!(keys.len(), (1usize << (n + 3)) - 2);
        for k in keys {
            assert_eq!(g.spells(&k), rows_of(&k) <= n, "{}", show(&k));
        }
    }
}

// ---------------------------------------------------------------------------------------------
// `needed` and `known` against the keys of the closures

/// The root: `rows` (0), rows of 1 with no fallback, and `total` (1), the sum of `total` over them;
/// the row: `sub` (0), rows of 1 with no fallback, `v` (1) with the fallback 3, and `total` (2),
/// `v` plus the sum of `total` over `sub`.
fn fallback_program() -> Prepared {
    let mut e = Exprs::new();
    let n3 = num(&mut e, 3);
    let rows = e.intern(Node::Given(0, None));
    let v = e.intern(Node::Given(1, Some(n3)));
    let name0 = e.intern(Node::Name(0));
    let name1 = e.intern(Node::Name(1));
    let b0 = e.intern(Node::Binder(0));
    let pt = e.intern(Node::Project(b0, 2, vec![1], num_ty()));
    let sum0 = e.intern(Node::Sum(name0, pt, Elem::Number));
    let row_total = e.intern(Node::Prim(crate::ir::syntax::Op::Add, vec![name1, sum0]));
    prepared(
        e,
        vec![
            def(vec![
                member(0, Ty::List(Elem::Row(1)), rows),
                member(1, num_ty(), sum0),
            ]),
            def(vec![
                member(0, Ty::List(Elem::Row(1)), rows),
                member(1, num_ty(), v),
                member(2, num_ty(), row_total),
            ]),
        ],
        vec![MeasureDecl::Own],
        no_annotations(),
    )
}

/// The keys of the world of the `given`s of a closure: every path of edges from node 0 to the node
/// of each, then the path of its instance and its label; with `needed`, those with no fallback and
/// not supplied.
fn closure_keys(
    heap: &mut Heap,
    cl: &crate::eval::query::machine::Closed,
    needed: bool,
) -> Vec<Vec<Seg>> {
    let mut roots: Vec<Vec<Vec<Seg>>> = vec![Vec::new(); cl.contexts.len()];
    let mut work: Vec<(usize, Vec<Seg>)> = vec![(0, Vec::new())];
    while let Some((n, r)) = work.pop() {
        roots[n].push(r.clone());
        for e in &cl.edges {
            if e.from == n {
                let mut r2 = r.clone();
                r2.extend(crate::eval::cells::path_segments(heap, e.path));
                work.push((e.to, r2));
            }
        }
    }
    let mut out = Vec::new();
    for g in &cl.givens {
        if needed && (g.fallback || g.supplied.is_some()) {
            continue;
        }
        for r in &roots[g.node] {
            let mut k = r.clone();
            k.extend(crate::eval::cells::path_segments(heap, g.instance));
            k.push(Seg::Label(g.label));
            out.push(k);
        }
    }
    out
}

#[test]
fn needed_and_known_spell_the_keys_of_the_closures() {
    let (l, q) = (Seg::Label, Seg::Position);
    let p = fallback_program();
    let mut heap = Heap::new();
    let mut request = Request::new();
    let k_rows = path_of(&mut heap, &[l(0)]);
    let k_v1 = path_of(&mut heap, &[l(0), q(1), l(1)]);
    let two = request.add(ReqVal::Rows(2));
    let seven = request.add(ReqVal::Num(rationals::from_i64(7)));
    request.supply(k_rows, two);
    request.supply(k_v1, seven);
    let ctx = Ctx::new(&p, &request);
    let roots = ctx.root_places(&mut heap);
    let alphabet = [l(0), l(1), l(2), q(1), q(2), q(3)];
    let keys = all_keys(&alphabet, 6);
    for limit in 1..4 {
        let mut w = World::new(ctx, Kind::Widening, limit, DEEP);
        let pending = close(&mut w, &mut heap, roots[1], Closure::Pending);
        let reaches = close(&mut w, &mut heap, roots[1], Closure::Reaches);
        let needed = needed_graph(&heap, &pending);
        let reach = reach_graph(&mut w, &mut heap, &reaches);
        let known = known_graph(&mut w, &mut heap, &reaches);
        let kn = closure_keys(&mut heap, &pending, true);
        let kr = closure_keys(&mut heap, &reaches, false);
        let (mut n_needed, mut n_known) = (0, 0);
        for k in &keys {
            let id = path_of(&mut heap, k);
            let supplied = request.lookup(id).is_some();
            // Needed: a pending key with no fallback that matches k, and k not supplied
            let b_needed = kn.iter().any(|c| key_matches(c, k)) && !supplied;
            // Reach: no amount here, so the own keys; Known: Reach and HasValue
            let b_reach = kr.iter().any(|c| key_matches(c, k));
            let b_known = b_reach && (supplied || key_of_fallback(ctx, &mut heap, id));
            assert_eq!(
                needed.spells(k),
                b_needed,
                "needed, limit {} {}",
                limit,
                show(k)
            );
            assert_eq!(
                reach.spells(k),
                b_reach,
                "reach, limit {} {}",
                limit,
                show(k)
            );
            assert_eq!(
                known.spells(k),
                b_known,
                "known, limit {} {}",
                limit,
                show(k)
            );
            n_needed += b_needed as usize;
            n_known += b_known as usize;
        }
        assert!(n_needed > 0 && n_known > 0);
        // by hand: the rows of the rows are needed, v of the second row is known by its fallback,
        // v of the first by the request
        assert!(needed.spells(&[l(0), q(2), l(0)]));
        assert!(!needed.spells(&[l(0)]));
        assert!(known.spells(&[l(0)]));
        assert!(known.spells(&[l(0), q(1), l(1)]));
        assert!(known.spells(&[l(0), q(2), l(1)]));
        assert!(!known.spells(&[l(0), q(3), l(1)]));
        assert!(!known.spells(&[l(0), q(2), l(0)]));
        assert_eq!(known.spells(&[l(0), q(2), l(0), q(3), l(1)]), limit >= 2);
    }
}

#[test]
fn recursive_components_keep_one_row_loop_and_prune_dead_cycles() {
    let mut builder = GraphBuilder::new();
    let row = builder.fresh();
    let cost = builder.fresh();
    let dead = builder.fresh();
    let disconnected = builder.fresh();
    builder.edge(0, SegPat::Label(1), row);
    builder.edge(row, SegPat::AnyPosition, 0);
    builder.edge(0, SegPat::Label(2), cost);
    builder.end(cost);
    builder.edge(0, SegPat::Label(3), dead);
    builder.edge(dead, SegPat::AnyPosition, dead);
    builder.edge(disconnected, SegPat::AnyPosition, disconnected);
    builder.edge(disconnected, SegPat::Label(2), cost);

    let graph = builder.finish();
    assert_eq!(graph.nodes, 3);
    assert_eq!(graph.edges.len(), 3);
    assert_eq!(graph.ends.len(), 1);
    assert!(graph.spells(&[Seg::Label(2)]));
    let mut path = Vec::new();
    for position in 1..=10_000 {
        path.extend([Seg::Label(1), Seg::Position(position)]);
    }
    assert!(!graph.spells(&path));
    path.push(Seg::Label(2));
    assert!(graph.spells(&path));
    path[9_999] = Seg::Position(0);
    assert!(!graph.spells(&path));
    path[9_999] = Seg::Application(1);
    assert!(!graph.spells(&path));
}
