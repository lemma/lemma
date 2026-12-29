//! Key graphs against the Lean definitions.
//!
//! `KeyGraph.Spells` of a built graph is compared with a key set computed by brute force from its
//! definition: the keys that the chains added match (`Key.Matches`), and for the site walk the keys
//! that `nameable_iff` names, from every site path below them (`Evidence.site`). `Consults` is
//! checked through the closures of the machine, with an amount whose dimension is or is not in the
//! integer span of the units it may name.

use super::{
    key_of_fallback, known_graph, mark_units, nameable_units, open_graph, reach_graph, seg_spells,
    site_walk, Ends, GraphBuilder, KeyGraph, SegPat,
};
use crate::eval::cells::path_of_prefix;
use crate::eval::context::{Ctx, Prepared};
use crate::eval::heap::{Heap, Seg};
use crate::eval::paths::Paths;
use crate::eval::query::machine::{close, Closure};
use crate::eval::query::world::{Kind, World};
use crate::eval::request::{ReqFactor, ReqVal, Request};
use crate::ir::annotations::{AnnNode, Annotations, MemberAnn, UnitRank};
use crate::ir::program::{Definition, Exprs, MeasureDecl, Member, Node, Program, Table, UnitRow};
use crate::ir::syntax::{Elem, Meas, Op, Ty};
use crate::math::rationals;

/// The key of some parts.
fn path_of(heap: &mut Heap, segs: &[Seg]) -> usize {
    path_of_prefix(heap, segs, segs.len())
}

fn num_ty() -> Ty {
    Ty::Elem(Elem::Number)
}

fn amount_ty(dim: Vec<(usize, i64)>) -> Ty {
    Ty::Elem(Elem::Measure(Meas::Dimension(dim)))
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
    .expect("BUG: the machine has room for the program")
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
        let mut heap = Heap::new();
        let mut b = GraphBuilder::new();
        let mut chains: Vec<Vec<Seg>> = Vec::new();
        let count = 1 + rng.next(6);
        for _ in 0..count {
            let len = 1 + rng.next(4);
            let k: Vec<Seg> = (0..len)
                .map(|_| alphabet[rng.next(alphabet.len())])
                .collect();
            let path = path_of(&mut heap, &k);
            b.chain(&heap, path);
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
            let path = path_of(&mut heap, k);
            b.chain(&heap, path);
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
fn shared_graph_prefixes_pay_once_and_preserve_every_refusal() {
    use crate::eval::storage::Reservations;

    let mut heap = Heap::new();
    let paths: Vec<_> = (1..=24)
        .map(|row| {
            path_of(
                &mut heap,
                &[Seg::Label(0), Seg::Position(row), Seg::Label(1)],
            )
        })
        .collect();
    let graph = Reservations::check_prefixes(|host| {
        let mut builder = GraphBuilder::try_new(host)?;
        for path in &paths {
            builder.try_chain(&heap, *path, host)?;
        }
        let requests = host.sizes.len();
        for path in paths.iter().rev() {
            builder.try_chain(&heap, *path, host)?;
        }
        assert_eq!(host.sizes.len(), requests);
        builder.try_finish(host)
    });
    assert_eq!(graph.nodes, 27);
    assert_eq!(graph.edges.len(), 49);
    assert_eq!(graph.ends.len(), 1);
    for row in 1..=24 {
        assert!(graph.spells(&[Seg::Label(0), Seg::Position(row), Seg::Label(1)]));
    }
    assert!(!graph.spells(&[Seg::Label(0), Seg::Position(25), Seg::Label(1)]));
}

#[test]
fn spelling_preserves_every_reservation_through_converging_edges() {
    use crate::eval::storage::Reservations;

    let mut builder = GraphBuilder::new();
    let end = builder.fresh();
    builder.end(end);
    for row in 1..=24 {
        let middle = builder.fresh();
        builder.edge(0, SegPat::Positions(row, 24), middle);
        builder.edge(middle, SegPat::Label(0), end);
    }
    let graph = builder.finish();
    let reached = Reservations::check_prefixes(|host| {
        let outs = graph.try_out_edges(host)?;
        let start = graph.try_start(host)?;
        let rows = graph.try_follow(&outs, None, &start, Seg::Position(24), host)?;
        assert_eq!(rows.len(), 24);
        graph.try_follow(&outs, None, &rows, Seg::Label(0), host)
    });
    assert_eq!(reached.len(), 1);
    assert!(graph.ends_in(&reached));
    assert!(graph.spells(&[Seg::Position(24), Seg::Label(0)]));
    assert!(!graph.spells(&[Seg::Position(25), Seg::Label(0)]));
}

#[test]
fn refusal_during_pruning_preserves_the_original_graph() {
    use crate::eval::storage::Reservations;

    let mut builder = GraphBuilder::new();
    let unreachable = builder.fresh();
    let dead = builder.fresh();
    builder.edge(0, SegPat::Label(0), dead);
    builder.edge(dead, SegPat::Label(1), dead);
    builder.end(unreachable);
    for label in 2..18 {
        let target = builder.fresh();
        builder.edge(0, SegPat::Label(label), target);
        builder.edge(unreachable, SegPat::Label(label), target);
        builder.end(target);
    }
    let result = Reservations::check_prefixes(|host| builder.try_finish(host));
    assert_eq!(result.nodes, 17);
    assert_eq!(result.edges.len(), 16);
    assert_eq!(result.ends, (1..=16).collect::<Vec<_>>());
    for (i, edge) in result.edges.iter().enumerate() {
        assert!(matches!(edge, (0, SegPat::Label(label), to) if *label == i + 2 && *to == i + 1));
    }
    assert_eq!(builder.node_count(), 19);
    assert_eq!(builder.edges.len(), 34);
    assert_eq!(builder.ends.items.len(), 17);
}

#[test]
fn the_builder_keeps_each_node_edge_and_end_once() {
    let mut b = GraphBuilder::new();
    let x = b.fresh();
    assert!(b.edge(0, SegPat::Positions(1, 3), x));
    assert!(!b.edge(0, SegPat::Positions(1, 3), x));
    assert!(b.edge(0, SegPat::Positions(1, 4), x));
    assert!(b.end(x));
    assert!(!b.end(x));
    let e = b.end_node();
    assert_eq!(b.end_node(), e);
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
/// a site path `κ ++ [position 1] ++ rest` (`rest` of at most two parts)
/// whose site is the definition of a unit; with `fallback`, only those whose member has one.
fn brute_walk(
    ctx: Ctx,
    heap: &mut Heap,
    k: &[Seg],
    unit_defs: &[usize],
    fallback: bool,
    rests: &[Vec<Seg>],
) -> bool {
    if !matches!(k.last(), Some(Seg::Label(_))) {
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
    found && key_of_fallback(ctx, heap, &mut Paths::new(ctx.program.root), id)
}

/// The definitions of some units, one flag for each definition of the program.
fn unit_targets(ctx: Ctx, units: &[(usize, usize, usize)]) -> Vec<bool> {
    let mut targets = vec![false; ctx.program.definitions.len()];
    mark_units(&mut targets, units);
    targets
}

#[test]
fn the_site_walk_spells_the_keys_of_nameable_iff() {
    let p = walk_program();
    let request = Request::new();
    let ctx = Ctx::new(&p, &request);
    let mut heap = Heap::new();
    let units = nameable_units(ctx, 0, 3).expect("the integers of a test have room");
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
    for ends in [Ends::All, Ends::Fallback] {
        let mut b = GraphBuilder::new();
        site_walk(ctx, &mut b, 0, unit_targets(ctx, &units), ends).unwrap();
        let g = b.finish();
        let checked = crate::eval::storage::Reservations::check_prefixes(|host| {
            let mut builder = GraphBuilder::try_new(host)?;
            super::try_site_walk(ctx, &mut builder, 0, unit_targets(ctx, &units), ends, host)?;
            builder.try_finish(host)
        });
        let mut spelled = 0;
        for k in &keys {
            let brute = brute_walk(ctx, &mut heap, k, &[4], ends == Ends::Fallback, &rests);
            assert_eq!(g.spells(k), brute, "{}", show(k));
            assert_eq!(checked.spells(k), brute, "checked site {}", show(k));
            if brute {
                spelled += 1;
            }
        }
        assert!(spelled > 0);
    }
    // the keys by hand: rows, app items, and below a row of rows its sub and deep
    let mut b = GraphBuilder::new();
    site_walk(ctx, &mut b, 0, unit_targets(ctx, &units), Ends::All).unwrap();
    let g = b.finish();
    let (l, a, q) = (Seg::Label, Seg::Application, Seg::Position);
    assert!(g.spells(&[l(0)]));
    assert!(g.spells(&[a(5), l(0)]));
    assert!(g.spells(&[l(0), q(7), l(0)]));
    assert!(g.spells(&[l(0), q(7), l(1)]));
    assert!(!g.spells(&[l(2)]));
    assert!(g.spells(&[l(0), q(7), l(0), q(1), l(1)]));
}

// ---------------------------------------------------------------------------------------------
// Consults with the Hermite normal form

/// The root: `g` (0), a `given` amount of the dimension `dim`, ranked 5, and `rows` (1), rows of 1
/// with the empty fallback; the row (1) has the units `units` of size 10, ranked 1.
fn amount_program(
    dim: Vec<(usize, i64)>,
    measures: Vec<MeasureDecl>,
    units: &[(usize, usize)],
) -> Prepared {
    let mut e = Exprs::new();
    let n10 = num(&mut e, 10);
    let g = e.intern(Node::Given(0, None));
    let empty = e.intern(Node::List(Vec::new(), Elem::Row(1)));
    let rows = e.intern(Node::Given(1, Some(empty)));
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
    let mut w = World::new(ctx, Kind::Widening);
    let cl = close(&mut w, heap, roots[0], Closure::Reaches).unwrap();
    let reach = reach_graph(&mut w, heap, &cl).unwrap();
    let known = known_graph(&mut w, heap, &cl).unwrap();
    (reach, known)
}

#[test]
fn candidate_storage_preserves_first_occurrences_across_tables() {
    let program = amount_program(
        vec![(0, 1)],
        vec![MeasureDecl::Own, MeasureDecl::Own],
        &[(1, 7), (0, 2), (1, 7), (1, 3), (0, 2)],
    );
    let request = Request::new();
    let ctx = Ctx::new(&program, &request);
    let direct = super::unit_candidates(ctx, 0, 0);
    assert_eq!(direct, [(1, 1, 7), (1, 1, 3), (1, 0, 2)]);
    crate::eval::storage::Reservations::check_prefixes(|host| {
        let (_, flags) = super::try_sites(ctx, host)?;
        let units = super::scan_units(ctx, ctx.member_rank(0, 0), &flags, host)?;
        assert_eq!(units, direct);
        Ok(())
    });
}

#[test]
fn unit_vector_storage_keeps_sparse_columns_and_signed_exponents() {
    use crate::eval::query::hnf::{from_i128, same};

    let dim = [(0, -5), (2, 1)];
    let program = amount_program(
        dim.to_vec(),
        vec![
            MeasureDecl::Own,
            MeasureDecl::Own,
            MeasureDecl::Own,
            MeasureDecl::Derived(vec![(0, -2), (1, 3)]),
        ],
        &[(3, 5), (1, 4), (3, 5)],
    );
    let request = Request::new();
    let ctx = Ctx::new(&program, &request);
    let check = |out: super::UnitVectors| {
        assert_eq!(out.units, [(1, 3, 5), (1, 1, 4)]);
        assert_eq!(out.vectors.len(), 2);
        for (row, entries) in [
            (&out.vectors[0], [-2, 3, 0]),
            (&out.vectors[1], [0, 1, 0]),
            (&out.target, [-5, 0, 1]),
        ] {
            assert_eq!(row.len(), entries.len());
            for (value, expected) in row.iter().zip(entries) {
                assert!(same(value, &from_i128(expected)));
            }
        }
    };
    check(super::unit_vectors(ctx, 0, 0, &dim));
    crate::eval::storage::Reservations::check_prefixes(|host| {
        check(super::try_unit_vectors(ctx, 0, 0, &dim, host)?);
        Ok(())
    });
}

#[test]
fn nameable_unit_history_extends_through_the_span_decision() {
    let request = Request::new();
    for (power, expected) in [(2, vec![(1, 1, 0), (1, 2, 0)]), (1, vec![])] {
        let program = amount_program(
            vec![(0, power)],
            vec![
                MeasureDecl::Own,
                MeasureDecl::Derived(vec![(0, -4)]),
                MeasureDecl::Derived(vec![(0, 6)]),
            ],
            &[(1, 0), (2, 0)],
        );
        let ctx = Ctx::new(&program, &request);
        let units = crate::eval::storage::Reservations::check_prefixes(|host| {
            super::try_nameable_units(ctx, 0, 0, host)
        });
        assert_eq!(units, expected);
    }
}

#[test]
fn an_amount_in_the_integer_span_consults_the_rows_of_its_units() {
    let (l, q) = (Seg::Label, Seg::Position);
    let mut heap = Heap::new();
    let request = Request::new();
    // length of a unit of length: [g] and [rows]
    let p = amount_program(vec![(0, 1)], vec![MeasureDecl::Own], &[(0, 0)]);
    let ctx = Ctx::new(&p, &request);
    assert_eq!(
        nameable_units(ctx, 0, 0).expect("the integers of a test have room"),
        vec![(1, 0, 0)]
    );
    let (reach, known) = reach_and_known(&p, &request, &mut heap);
    assert!(reach.spells(&[l(0)]));
    assert!(reach.spells(&[l(1)]));
    assert!(!reach.spells(&[l(1), q(1), l(0)]));
    // g has no value, and rows its fallback
    assert!(!known.spells(&[l(0)]));
    assert!(known.spells(&[l(1)]));
    // 1 = 3 * 3 - 2 * 4: the span of 4 and 3 times a length holds a length
    let p = amount_program(
        vec![(0, 1)],
        vec![
            MeasureDecl::Own,
            MeasureDecl::Derived(vec![(0, 4)]),
            MeasureDecl::Derived(vec![(0, 3)]),
        ],
        &[(1, 0), (2, 0)],
    );
    let ctx = Ctx::new(&p, &request);
    assert_eq!(
        nameable_units(ctx, 0, 0).expect("the integers of a test have room"),
        vec![(1, 1, 0), (1, 2, 0)]
    );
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
    );
    let ctx = Ctx::new(&p, &request);
    assert!(nameable_units(ctx, 0, 0)
        .expect("the integers of a test have room")
        .is_empty());
    let (reach, known) = reach_and_known(&p, &request, &mut heap);
    assert!(reach.spells(&[l(0)]));
    assert!(!reach.spells(&[l(1)]));
    assert!(!known.spells(&[l(1)]));
    // twice a length from it is in the span
    let p = amount_program(
        vec![(0, 2)],
        vec![MeasureDecl::Own, MeasureDecl::Derived(vec![(0, 2)])],
        &[(1, 0)],
    );
    let ctx = Ctx::new(&p, &request);
    assert_eq!(
        nameable_units(ctx, 0, 0).expect("the integers of a test have room"),
        vec![(1, 1, 0)]
    );
    let (reach, known) = reach_and_known(&p, &request, &mut heap);
    assert!(reach.spells(&[l(1)]));
    assert!(known.spells(&[l(1)]));
    // an area from units of another measure is not spanned
    let p = amount_program(
        vec![(0, 2)],
        vec![MeasureDecl::Own, MeasureDecl::Own],
        &[(1, 0)],
    );
    let ctx = Ctx::new(&p, &request);
    assert!(nameable_units(ctx, 0, 0)
        .expect("the integers of a test have room")
        .is_empty());
    // a unit of a rank not lower than the member is not nameable
    let mut e = Exprs::new();
    let n10 = num(&mut e, 10);
    let g = e.intern(Node::Given(0, None));
    let empty = e.intern(Node::List(Vec::new(), Elem::Row(1)));
    let rows = e.intern(Node::Given(1, Some(empty)));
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
    assert!(nameable_units(ctx, 0, 0)
        .expect("the integers of a test have room")
        .is_empty());
    let (reach, _) = reach_and_known(&p, &request, &mut heap);
    assert!(!reach.spells(&[l(1)]));
}

#[test]
fn nested_amount_rows_preserve_order_and_each_allocation_refusal() {
    use crate::eval::storage::Reservations;

    let mut heap = Heap::new();
    let program = amount_program(vec![(0, 1)], vec![MeasureDecl::Own], &[(0, 0)]);
    let mut request = Request::new();
    let mut expected = Vec::new();
    let mut ranges = Vec::new();
    for row in 1..=24 {
        let prefix = [Seg::Label(1), Seg::Position(row), Seg::Label(2)];
        let key = path_of(&mut heap, &prefix);
        // Each distinct position visits its list. Repeating the same path visits neither list.
        expected.push(path_of(&mut heap, &[Seg::Label(1)]));
        expected.push(key);
        let path = path_of(
            &mut heap,
            &[prefix[0], prefix[1], prefix[2], Seg::Position(1)],
        );
        let amount = request.add(ReqVal::Amount(
            rationals::from_i64(3),
            vec![ReqFactor {
                path,
                measure: 0,
                unit: 0,
                exponent: 1,
            }],
        ));
        ranges.push(request.add(ReqVal::Range(amount, amount)));
    }
    let list = request.add(ReqVal::List(ranges));
    let ctx = Ctx::new(&program, &request);
    let keys = Reservations::check_prefixes(|host| {
        let mut seen = super::PathIndex::new();
        let found = super::try_row_keys(ctx, &heap, list, &mut seen, host)?;
        let repeated = super::try_row_keys(ctx, &heap, list, &mut seen, host)?;
        assert!(repeated.is_empty());
        Ok(found)
    });
    assert_eq!(keys, expected);
}

#[test]
fn a_supplied_amount_consults_the_rows_it_names() {
    let (l, q) = (Seg::Label, Seg::Position);
    let mut heap = Heap::new();
    let p = amount_program(vec![(0, 1)], vec![MeasureDecl::Own], &[(0, 0)]);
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
    // without rows supplied: rows is consulted, and has its fallback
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
    assert!(known.spells(&[l(1)]));
    // an amount of another dimension has the wrong shape and names nothing it is read for
    let p2 = amount_program(vec![(0, 2)], vec![MeasureDecl::Own], &[(0, 0)]);
    let (reach, known) = reach_and_known(&p2, &request, &mut heap);
    assert!(reach.spells(&[l(0)]));
    assert!(!reach.spells(&[l(1)]));
    assert!(known.spells(&[l(0)]));
}

// ---------------------------------------------------------------------------------------------
// `open` and `known` against the keys of the closures

/// The root: `rows` (0), rows of 1 with the empty fallback, and `total` (1), the sum of `total` over
/// them; the row: `sub` (0), rows of 1 with the empty fallback, `v` (1) with the fallback 3, `w` (3)
/// with none, and `total` (2), `v` plus `w` plus the sum of `total` over `sub`.
fn fallback_program() -> Prepared {
    let mut e = Exprs::new();
    let n3 = num(&mut e, 3);
    let empty = e.intern(Node::List(Vec::new(), Elem::Row(1)));
    let rows = e.intern(Node::Given(0, Some(empty)));
    let v = e.intern(Node::Given(1, Some(n3)));
    let w = e.intern(Node::Given(3, None));
    let name0 = e.intern(Node::Name(0));
    let name1 = e.intern(Node::Name(1));
    let name3 = e.intern(Node::Name(3));
    let b0 = e.intern(Node::Binder(0));
    let pt = e.intern(Node::Project(b0, 2, vec![1], num_ty()));
    let sum0 = e.intern(Node::Sum(name0, pt, Elem::Number));
    let own = e.intern(Node::Prim(Op::Add, vec![name1, name3]));
    let row_total = e.intern(Node::Prim(Op::Add, vec![own, sum0]));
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
                member(3, num_ty(), w),
            ]),
        ],
        vec![MeasureDecl::Own],
        no_annotations(),
    )
}

/// The keys of the `given`s of a closure: the path of the instance of each and its label; with
/// `open`, those with no fallback and not supplied.
fn closure_keys(
    heap: &Heap,
    cl: &crate::eval::query::machine::Closed,
    open: bool,
) -> Vec<Vec<Seg>> {
    let mut out = Vec::new();
    for g in &cl.givens {
        if open && (g.fallback || g.supplied.is_some()) {
            continue;
        }
        let mut k = crate::eval::cells::path_segments(heap, g.instance);
        k.push(Seg::Label(g.label));
        out.push(k);
    }
    out
}

fn fallback_request() -> (Heap, Request) {
    let (l, q) = (Seg::Label, Seg::Position);
    let mut heap = Heap::new();
    let mut request = Request::new();
    let k_rows = path_of(&mut heap, &[l(0)]);
    let k_v1 = path_of(&mut heap, &[l(0), q(1), l(1)]);
    let k_sub1 = path_of(&mut heap, &[l(0), q(1), l(0)]);
    let k_w11 = path_of(&mut heap, &[l(0), q(1), l(0), q(1), l(3)]);
    let two = request.add(ReqVal::Rows(2));
    let one = request.add(ReqVal::Rows(1));
    let seven = request.add(ReqVal::Num(rationals::from_i64(7)));
    request.supply(k_rows, two);
    request.supply(k_v1, seven);
    request.supply(k_sub1, one);
    request.supply(k_w11, seven);
    (heap, request)
}

#[test]
fn open_and_known_spell_the_keys_of_the_closures() {
    // two rows; the first has `v` and one row below it, that row has `w`
    let (l, q) = (Seg::Label, Seg::Position);
    let p = fallback_program();
    let (mut heap, request) = fallback_request();
    let ctx = Ctx::new(&p, &request);
    let roots = ctx.root_places(&mut heap);
    let alphabet = [l(0), l(1), l(2), l(3), q(1), q(2), q(3)];
    let keys = all_keys(&alphabet, 5);
    let mut w = World::new(ctx, Kind::Widening);
    let pending = close(&mut w, &mut heap, roots[1], Closure::Pending).unwrap();
    let reaches = close(&mut w, &mut heap, roots[1], Closure::Reaches).unwrap();
    let open = open_graph(&heap, &pending).unwrap();
    let checked = crate::eval::storage::Reservations::check_prefixes(|host| {
        super::try_open_graph(&heap, &pending, host)
    });
    assert_eq!(checked.nodes, open.nodes);
    assert_eq!(checked.edges.len(), open.edges.len());
    assert_eq!(checked.ends, open.ends);
    let reach = reach_graph(&mut w, &heap, &reaches).unwrap();
    let known = known_graph(&mut w, &heap, &reaches).unwrap();
    let checked_reach = crate::eval::storage::Reservations::check_prefixes(|host| {
        let (mut heap, request) = fallback_request();
        let ctx = Ctx::new(&p, &request);
        let roots = ctx.root_places(&mut heap);
        let mut world = World::new(ctx, Kind::Widening);
        close(&mut world, &mut heap, roots[1], Closure::Pending)?;
        let closed = close(&mut world, &mut heap, roots[1], Closure::Reaches)?;
        super::try_reach_graph(&mut world, &heap, &closed, host)
    });
    let checked_known = crate::eval::storage::Reservations::check_prefixes(|host| {
        let (mut heap, request) = fallback_request();
        let ctx = Ctx::new(&p, &request);
        let roots = ctx.root_places(&mut heap);
        let mut world = World::new(ctx, Kind::Widening);
        close(&mut world, &mut heap, roots[1], Closure::Pending)?;
        let closed = close(&mut world, &mut heap, roots[1], Closure::Reaches)?;
        super::try_known_graph(&mut world, &heap, &closed, host)
    });
    let (public_open, public_known) = crate::eval::storage::Reservations::check_prefixes(|host| {
        let (mut heap, request) = fallback_request();
        let ctx = Ctx::new(&p, &request);
        let roots = ctx.root_places(&mut heap);
        let memo = crate::eval::total(ctx, &mut heap)?;
        crate::eval::query::try_query(ctx, &mut heap, &memo, roots[1], host)
    });
    let supplied_keys = crate::eval::storage::Reservations::check_prefixes(|host| {
        let spelled = KeyGraph {
            nodes: reach.nodes,
            edges: reach.edges.clone(),
            ends: reach.ends.clone(),
        };
        let mut builder = GraphBuilder::try_new(host)?;
        super::try_known_entries(ctx, &heap, &mut builder, spelled, host)?;
        builder.try_finish(host)
    });
    let kn = closure_keys(&heap, &pending, true);
    let kr = closure_keys(&heap, &reaches, false);
    let mut n_known = 0;
    let mut spelled = Vec::new();
    for k in &keys {
        let id = path_of(&mut heap, k);
        let supplied = request.lookup(id).is_some();
        // Open: a pending key with no fallback that matches k, and k not supplied
        let b_open = kn.iter().any(|c| key_matches(c, k)) && !supplied;
        // Reach: no amount here, so the own keys; Known: Reach and HasValue
        let b_reach = kr.iter().any(|c| key_matches(c, k));
        let b_known = b_reach && (supplied || key_of_fallback(ctx, &heap, &mut w.paths, id));
        assert_eq!(public_open.spells(k), b_open, "public open, {}", show(k));
        assert_eq!(public_known.spells(k), b_known, "public known, {}", show(k));
        assert_eq!(open.spells(k), b_open, "open, {}", show(k));
        assert_eq!(checked.spells(k), b_open, "checked open, {}", show(k));
        assert_eq!(reach.spells(k), b_reach, "reach, {}", show(k));
        assert_eq!(
            checked_reach.spells(k),
            b_reach,
            "checked reach, {}",
            show(k)
        );
        assert_eq!(
            checked_known.spells(k),
            b_known,
            "checked known, {}",
            show(k)
        );
        assert_eq!(
            supplied_keys.spells(k),
            b_reach && supplied,
            "supplied key, {}",
            show(k)
        );
        assert_eq!(known.spells(k), b_known, "known, {}", show(k));
        if b_open {
            spelled.push(id);
        }
        n_known += b_known as usize;
    }
    // by hand: `w` of the two rows is open; the lists, `v` of every row and the `w` supplied are
    // known
    let w1 = path_of(&mut heap, &[l(0), q(1), l(3)]);
    let w2 = path_of(&mut heap, &[l(0), q(2), l(3)]);
    spelled.sort();
    let mut expected = vec![w1, w2];
    expected.sort();
    assert_eq!(spelled, expected);
    assert_eq!(n_known, 1 + 2 + 1 + 2 + 1 + 1);
    assert!(known.spells(&[l(0), q(2), l(0)]));
    assert!(known.spells(&[l(0), q(1), l(0), q(1), l(0)]));
    assert!(known.spells(&[l(0), q(1), l(0), q(1), l(3)]));
    assert!(!known.spells(&[l(0), q(3), l(1)]));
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

#[test]
fn indexed_positions_preserve_targets_and_keep_ambiguous_edges_in_order() {
    use super::Spelling;
    use crate::eval::storage::Reservations;

    let mut heap = Heap::new();
    let paths: Vec<_> = (0..=5)
        .map(|p| path_of(&mut heap, &[Seg::Position(p), Seg::Label(9)]))
        .collect();
    for extra in [
        None,
        Some(SegPat::Positions(2, 2)),
        Some(SegPat::Positions(1, 3)),
        Some(SegPat::AnyPosition),
        Some(SegPat::Label(4)),
    ] {
        let edges = || {
            let mut builder = GraphBuilder::new();
            let end = builder.fresh();
            builder.end(end);
            for p in [3, 1, 4, 2] {
                let child = builder.fresh();
                builder.edge(0, SegPat::Positions(p, p), child);
                builder.edge(child, SegPat::Label(if p == 3 { 9 } else { 8 }), end);
            }
            if let Some(pat) = extra {
                let child = builder.fresh();
                builder.edge(0, pat, child);
                builder.edge(child, SegPat::Label(9), end);
            }
            builder.finish()
        };
        let expected = edges();
        Reservations::check_prefixes(|host| {
            let mut spelling = Spelling::try_new(edges(), host)?;
            assert_eq!(spelling.dense.contains(0), extra.is_none());
            for (p, path) in paths.iter().enumerate() {
                let wanted = expected.spells(&[Seg::Position(p), Seg::Label(9)]);
                assert_eq!(spelling.try_spells(&heap, *path, host)?, wanted);
            }
            Ok(())
        });
    }
}
