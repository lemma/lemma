//! Key graphs (design G; Lean `Specification/Ir/KeyGraph.lean`): finite graphs whose paths from
//! the start spell keys of requests. `query` gives `open` and `known` as key graphs.
//!
//! - `SegPat` and `KeyGraph` are the Lean types one to one: nodes `0 .. nodes - 1`, the start `0`,
//!   edges each spelling one part of a key, and the nodes where a key may end. `KeyGraph::spells`
//!   is `KeyGraph.Spells`, run on the key; `KeyGraph::chain` is `KeyGraph.chain`.
//! - `GraphBuilder` makes a graph with every node of a key, every edge and every end once, and
//!   drops at the end the nodes that are not on a path from the start to an end, which spell no
//!   key.
//! - The site walk (`known`): the keys of the lists whose rows an amount of the shape
//!   of a member may name (`nameable_iff`, second conjunct), as a graph over the definitions.
//! - `consults_rows`: the keys that the rule of a `given` place consults besides its own key
//!   (`Ctx.Consults`, second disjunct): the row keys of the value of the shape of the member
//!   supplied at its key, and, when a request that widens the request may supply one, the
//!   definitions of the units that such an amount may name (`nameable_units`, decided with
//!   `hnf::member` as `nameable_iff` states), which one site walk for all of them spells.
//! - `open_graph`, `reach_graph`, `known_graph`: from the closures of the machine
//!   (`machine::close`), a node per context, the parts of each region entered as a chain between
//!   the nodes, and the keys of the `given`s met (and what they consult) as chains to the end node.
//!   A node of a context stands for every path of edges from node 0 to it, so a graph of the size
//!   of the closure spells the keys of every instance of every region class.

use crate::eval::context::{Ctx, DimensionBuffer, SearchBuffer};
use crate::eval::given::KnownPath;
use crate::eval::heap::{Cell, Heap, Seg};
use crate::eval::paths::{ascend_to_known, PathBuffer, PathIndex, Paths};
use crate::eval::query::hnf::{from_sign_magnitude, try_member, zero, Integer, Pivot};
use crate::eval::query::machine::{Closed, Closure, GivenAt};
use crate::eval::query::table::IdSet;
use crate::eval::query::world::{Kind, World};
use crate::eval::request::{ReqFactor, ReqVal};
use crate::eval::storage::{self, Stop};
use crate::eval::table::{IndexBuffer, KeyTable};
use crate::ir::program::{Node, Program};
use crate::ir::syntax::{Elem, Meas, RangeOf, Ty};
use crate::math::naturals;
use crate::plan::measures::{dim_wide, try_dim_wide, try_wide_of, wide_of, Wide, WideDim};
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;
use crate::plan::scope::{reset, successor_rows};
use crate::plan::types::copied;
use crate::plan::typing::Slot;

/// A part of a key that an edge of a key graph spells: a label, an application, a position in
/// `[lo, hi]` (both at least 1), or every position of at least 1 (Lean `SegPat`).
#[derive(Clone, Copy)]
pub enum SegPat {
    Label(usize),
    Application(usize),
    Positions(usize, usize),
    AnyPosition,
}

/// A part of a key graph spells a part of a key (Lean `SegPat.Spells`).
pub fn seg_spells(p: SegPat, s: Seg) -> bool {
    match (p, s) {
        (SegPat::Label(l), Seg::Label(x)) => l == x,
        (SegPat::Application(n), Seg::Application(x)) => n == x,
        (SegPat::Positions(lo, hi), Seg::Position(j)) => 1 <= lo && lo <= j && j <= hi,
        (SegPat::AnyPosition, Seg::Position(j)) => 1 <= j,
        _ => false,
    }
}

/// The part of a key graph that a part of a key of the world spells: the position `0` every
/// position of at least 1, a position of at least 1 itself (Lean `SegPat.ofSegment`).
pub fn of_segment(s: Seg) -> SegPat {
    match s {
        Seg::Label(l) => SegPat::Label(l),
        Seg::Application(n) => SegPat::Application(n),
        Seg::Position(0) => SegPat::AnyPosition,
        Seg::Position(j) => SegPat::Positions(j, j),
    }
}

/// The parts of a part of a key graph as three numbers: the kind and its payload.
fn pat_key(p: SegPat) -> (usize, usize, usize) {
    match p {
        SegPat::Label(l) => (0, l, 0),
        SegPat::Application(n) => (1, n, 0),
        SegPat::Positions(lo, hi) => (2, lo, hi),
        SegPat::AnyPosition => (3, 0, 0),
    }
}

/// A key graph (Lean `KeyGraph`): nodes `0 .. nodes - 1`, the start `0`, edges (from, part, to),
/// and the nodes where a key may end.
pub struct KeyGraph {
    pub nodes: usize,
    pub edges: Vec<(usize, SegPat, usize)>,
    pub ends: Vec<usize>,
}

impl KeyGraph {
    /// The size of a key graph: its nodes and its edges (Lean `KeyGraph.size`).
    pub fn size(&self) -> usize {
        self.nodes + self.edges.len()
    }

    /// The chain of a key of the world: nodes `0 .. len`, an edge from each node to the next that
    /// spells its part, and the end at the last node (Lean `KeyGraph.chain`).
    pub fn chain(segs: &[Seg]) -> KeyGraph {
        let mut edges = Vec::new();
        let mut i = 0;
        while i < segs.len() {
            edges.push((i, of_segment(segs[i]), i + 1));
            i += 1;
        }
        let mut ends = Vec::new();
        ends.extend_from_slice(&[segs.len()]);
        KeyGraph {
            nodes: segs.len() + 1,
            edges,
            ends,
        }
    }

    /// The indices of the edges out of each node, in the order of the edges.
    fn out_edges(&self) -> Vec<Vec<usize>> {
        copied(self.try_out_edges(&mut Direct))
    }

    fn try_out_edges<M: TableBuffer<Vec<usize>> + Slot<usize>>(
        &self,
        host: &mut M,
    ) -> Result<Vec<Vec<usize>>, Stop> {
        let mut outs: Vec<Vec<usize>> = host.fresh(self.nodes)?;
        let mut n = 0;
        while n < self.nodes {
            outs.push(Vec::new());
            n += 1;
        }
        let mut e = 0;
        while e < self.edges.len() {
            host.store(&mut outs[self.edges[e].0], e)?;
            e += 1;
        }
        Ok(outs)
    }

    /// Reorder a row only when it has exactly one edge per position.
    /// The edge count is outside the range of valid edge indices.
    fn position_row<M: Slot<usize>>(
        &self,
        row: &[usize],
        host: &mut M,
    ) -> Result<Vec<usize>, Stop> {
        let mut indexed = Vec::new();
        while indexed.len() < row.len() {
            host.store(&mut indexed, self.edges.len())?;
        }
        let mut valid = true;
        let mut i = 0;
        while valid && i < row.len() {
            let edge = row[i];
            if let SegPat::Positions(p, hi) = self.edges[edge].1 {
                if p == hi && p > 0 && p <= row.len() && indexed[p - 1] == self.edges.len() {
                    indexed[p - 1] = edge;
                } else {
                    valid = false;
                }
            } else {
                valid = false;
            }
            i += 1;
        }
        if valid {
            Ok(indexed)
        } else {
            Ok(Vec::new())
        }
    }

    /// Build the position index once for the lifetime of the request.
    /// Mixed, sparse and overlapping rows retain their encounter order.
    fn index_positions<M: IndexBuffer>(
        &self,
        outs: &mut [Vec<usize>],
        host: &mut M,
    ) -> Result<IdSet, Stop> {
        let mut dense = IdSet::try_new(host)?;
        let mut n = 0;
        while n < outs.len() {
            self.index_position_row(outs, n, &mut dense, host)?;
            n += 1;
        }
        Ok(dense)
    }

    fn index_position_row<M: IndexBuffer>(
        &self,
        outs: &mut [Vec<usize>],
        n: usize,
        dense: &mut IdSet,
        host: &mut M,
    ) -> Result<(), Stop> {
        if outs[n].len() > 1 {
            let row = self.position_row(&outs[n], host)?;
            if !row.is_empty() {
                outs[n] = row;
                dense.try_insert(n, host)?;
            }
        }
        Ok(())
    }

    fn candidates<'a>(
        edges: &'a [usize],
        dense: Option<&IdSet>,
        node: usize,
        s: Seg,
    ) -> &'a [usize] {
        if let Some(rows) = dense {
            if rows.contains(node) {
                if let Seg::Position(p) = s {
                    if p > 0 && p <= edges.len() {
                        return &edges[p - 1..p];
                    }
                }
                return &[];
            }
        }
        edges
    }

    /// The nodes that an edge spelling a part of a key leads to from some node of `from`.
    fn follow(&self, outs: &[Vec<usize>], from: &IdSet, s: Seg) -> IdSet {
        copied(self.try_follow(outs, None, from, s, &mut Direct))
    }

    fn try_follow<M: IndexBuffer>(
        &self,
        outs: &[Vec<usize>],
        dense: Option<&IdSet>,
        from: &IdSet,
        s: Seg,
        host: &mut M,
    ) -> Result<IdSet, Stop> {
        let mut next = IdSet::try_new(host)?;
        let mut i = 0;
        while i < from.items.len() {
            let node = from.items[i];
            let edges = Self::candidates(&outs[node], dense, node, s);
            self.try_follow_row(edges, s, &mut next, host)?;
            i += 1;
        }
        Ok(next)
    }

    fn try_follow_row<M: IndexBuffer>(
        &self,
        edges: &[usize],
        s: Seg,
        next: &mut IdSet,
        host: &mut M,
    ) -> Result<(), Stop> {
        let mut j = 0;
        while j < edges.len() {
            let (_, p, to) = self.edges[edges[j]];
            if seg_spells(p, s) {
                next.try_insert(to, host)?;
            }
            j += 1;
        }
        Ok(())
    }

    /// Whether a key may end at some node of a set.
    fn ends_in(&self, at: &IdSet) -> bool {
        let mut found = false;
        let mut k = 0;
        while !found && k < self.ends.len() {
            found = at.contains(self.ends[k]);
            k += 1;
        }
        found
    }

    /// The start of the graph, when it has a node.
    fn start(&self) -> IdSet {
        copied(self.try_start(&mut Direct))
    }

    fn try_start<M: IndexBuffer>(&self, host: &mut M) -> Result<IdSet, Stop> {
        let mut at = IdSet::try_new(host)?;
        if self.nodes > 0 {
            at.try_insert(0, host)?;
        }
        Ok(at)
    }

    /// The graph spells a key (Lean `KeyGraph.Spells`): the nodes reached from the start along
    /// the parts of the key, one part at a time, hold an end.
    pub fn spells(&self, segs: &[Seg]) -> bool {
        let outs = self.out_edges();
        let mut current = self.start();
        let mut i = 0;
        while i < segs.len() {
            current = self.follow(&outs, &current, segs[i]);
            i += 1;
        }
        self.ends_in(&current)
    }
}

/// The nodes of a key graph that are reached from its start along a key, per key asked about and
/// per key above it: the nodes of a key are those that its last part leads to from the nodes of
/// the key above it, so the keys of many rows share the work for the path to their list.
pub(crate) struct Spelling {
    pub(crate) graph: KeyGraph,
    outs: Vec<Vec<usize>>,
    dense: IdSet,
    /// A path to its position in `sets`.
    index: PathIndex,
    sets: Vec<IdSet>,
}

impl Spelling {
    pub(crate) fn try_new<M: IndexBuffer + PathBuffer + TableBuffer<Vec<usize>> + Slot<IdSet>>(
        graph: KeyGraph,
        host: &mut M,
    ) -> Result<Spelling, Stop> {
        let mut index = PathIndex::new();
        host.register(&mut index, 0, 0)?;
        let start = graph.try_start(host)?;
        let mut outs = graph.try_out_edges(host)?;
        let dense = graph.index_positions(&mut outs, host)?;
        let mut spelling = Spelling {
            graph,
            outs,
            dense,
            index,
            sets: Vec::new(),
        };
        host.store(&mut spelling.sets, start)?;
        Ok(spelling)
    }

    /// The position in `sets` of the nodes of a key.
    fn try_at<M: IndexBuffer + PathBuffer + Slot<IdSet>>(
        &mut self,
        heap: &Heap,
        path: usize,
        host: &mut M,
    ) -> Result<usize, Stop> {
        let (mut k, steps) = ascend_to_known(heap, &self.index, 0, path, host)?;
        let mut i = steps.len();
        while i > 0 {
            i -= 1;
            let (p, _, s) = steps[i];
            let next =
                self.graph
                    .try_follow(&self.outs, Some(&self.dense), &self.sets[k], s, host)?;
            k = self.sets.len();
            host.register(&mut self.index, p, k)?;
            host.store(&mut self.sets, next)?;
        }
        Ok(k)
    }

    /// The graph spells a key, given as a path.
    pub(crate) fn try_spells<M: IndexBuffer + PathBuffer + Slot<IdSet>>(
        &mut self,
        heap: &Heap,
        path: usize,
        host: &mut M,
    ) -> Result<bool, Stop> {
        let k = self.try_at(heap, path, host)?;
        Ok(self.graph.ends_in(&self.sets[k]))
    }
}

/// A key graph in the making: its nodes, its parts, its edges and its ends, each once. The start is
/// node `0`.
pub struct GraphBuilder {
    nodes: usize,
    /// The end node, once made (`end_node`).
    last: Option<usize>,
    /// The node after a path from the start (`after`).
    paths: PathIndex,
    /// The parts of edges, and the index of a part to its position.
    pats: Vec<SegPat>,
    pat_index: KeyTable,
    /// (from, part, to), the part by its position in `pats`.
    edges: Vec<(usize, usize, usize)>,
    edge_index: KeyTable,
    ends: IdSet,
}

pub(super) trait EdgeBuffer:
    IndexBuffer + Slot<SegPat> + Slot<(usize, usize, usize)>
{
}
impl EdgeBuffer for Direct {}
impl<M: storage::Storage> EdgeBuffer for M {}

type Edge = (usize, SegPat, usize);
type Adjacency = (Vec<Vec<usize>>, Vec<Vec<usize>>);

pub(super) trait PruneBuffer:
    TableBuffer<Vec<usize>>
    + TableBuffer<bool>
    + TableBuffer<usize>
    + TableBuffer<Option<usize>>
    + Slot<usize>
    + Slot<Edge>
{
}

impl PruneBuffer for Direct {}
impl<M: storage::Storage> PruneBuffer for M {}

fn kept_number(number: Option<usize>) -> usize {
    match number {
        Some(id) => id,
        None => panic!("BUG: a node on a path from the start to an end is kept"),
    }
}

pub(super) fn unmarked(mut marks: Vec<bool>, count: usize) -> Vec<bool> {
    while marks.len() < count {
        marks.push(false);
    }
    marks
}

impl GraphBuilder {
    /// A builder with the start only.
    pub fn new() -> GraphBuilder {
        copied(Self::try_new(&mut Direct))
    }

    fn try_new<M: IndexBuffer>(host: &mut M) -> Result<GraphBuilder, Stop> {
        Ok(GraphBuilder {
            nodes: 1,
            last: None,
            paths: PathIndex::new(),
            pats: Vec::new(),
            pat_index: host.index()?,
            edges: Vec::new(),
            edge_index: host.index()?,
            ends: IdSet::try_new(host)?,
        })
    }

    /// A new node.
    pub fn fresh(&mut self) -> usize {
        self.nodes += 1;
        self.nodes - 1
    }

    /// The position of a part in `pats`.
    fn try_pat<M: EdgeBuffer>(&mut self, p: SegPat, host: &mut M) -> Result<usize, Stop> {
        let k = pat_key(p);
        match self.pat_index.get(k) {
            Some(i) => Ok(i),
            None => {
                host.store(&mut self.pats, p)?;
                let i = self.pats.len() - 1;
                host.remember(&mut self.pat_index, k, i)?;
                Ok(i)
            }
        }
    }

    /// Add an edge. Whether it was not there.
    pub fn edge(&mut self, from: usize, p: SegPat, to: usize) -> bool {
        copied(self.try_edge(from, p, to, &mut Direct))
    }

    /// Discard the unfinished builder if a new pattern or edge is refused.
    fn try_edge<M: EdgeBuffer>(
        &mut self,
        from: usize,
        p: SegPat,
        to: usize,
        host: &mut M,
    ) -> Result<bool, Stop> {
        if from >= self.nodes || to >= self.nodes {
            panic!("BUG: an edge is between nodes of the builder");
        }
        let i = self.try_pat(p, host)?;
        let added = host.remember(&mut self.edge_index, (from, i, to), self.edges.len())?;
        if added {
            host.store(&mut self.edges, (from, i, to))?;
        }
        Ok(added)
    }

    /// Let a key end at a node. Whether it could not.
    pub fn end(&mut self, n: usize) -> bool {
        copied(self.try_end(n, &mut Direct))
    }

    fn try_end<M: IndexBuffer>(&mut self, n: usize, host: &mut M) -> Result<bool, Stop> {
        if n >= self.nodes {
            panic!("BUG: an end is a node of the builder");
        }
        self.ends.try_insert(n, host)
    }

    /// The end node: one node with no edge out, where every key that ends after a last part goes.
    pub fn end_node(&mut self) -> usize {
        copied(self.try_end_node(&mut Direct))
    }

    fn try_end_node<M: IndexBuffer>(&mut self, host: &mut M) -> Result<usize, Stop> {
        match self.last {
            Some(n) => Ok(n),
            None => {
                let n = self.fresh();
                self.last = Some(n);
                self.try_end(n, host)?;
                Ok(n)
            }
        }
    }

    /// The node after the parts of a path from the start. The paths share the nodes of the paths above
    /// them. A node made for a path has one edge in, from the node of the path above it, so the one
    /// key that leads to it is its path.
    fn try_after<M: EdgeBuffer + PathBuffer>(
        &mut self,
        heap: &Heap,
        path: usize,
        host: &mut M,
    ) -> Result<usize, Stop> {
        host.register(&mut self.paths, 0, 0)?;
        let (mut at, steps) = ascend_to_known(heap, &self.paths, 0, path, host)?;
        let mut i = steps.len();
        while i > 0 {
            i -= 1;
            let (p, _, s) = steps[i];
            let next = self.fresh();
            self.try_edge(at, of_segment(s), next, host)?;
            host.register(&mut self.paths, p, next)?;
            at = next;
        }
        Ok(at)
    }

    /// The chain of a path of the world (at least one part) from the start to the end node: an edge
    /// for each part, through the nodes of the paths above it (`after`).
    pub fn chain(&mut self, heap: &Heap, path: usize) {
        copied(self.try_chain(heap, path, &mut Direct))
    }

    fn try_chain<M: EdgeBuffer + PathBuffer>(
        &mut self,
        heap: &Heap,
        path: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        match heap.cells[path] {
            Cell::PathPush(before, s) => self.try_chain_part(heap, before, s, host),
            _ => panic!("BUG: a chain of a key has a part"),
        }
    }

    fn try_chain_part<M: EdgeBuffer + PathBuffer>(
        &mut self,
        heap: &Heap,
        before: usize,
        part: Seg,
        host: &mut M,
    ) -> Result<(), Stop> {
        let at = self.try_after(heap, before, host)?;
        let e = self.try_end_node(host)?;
        self.try_edge(at, of_segment(part), e, host)?;
        Ok(())
    }

    /// The number of nodes made so far.
    pub fn node_count(&self) -> usize {
        self.nodes
    }

    /// The graph: the start, and the nodes on some path from the start to an end, in the order
    /// they were made; the edges between them and the ends among them, in the order they were
    /// added. A node on no such path spells no key, so the graph spells the keys of the builder.
    pub fn finish(&self) -> KeyGraph {
        copied(self.try_finish(&mut Direct))
    }

    fn try_finish<M: PruneBuffer>(&self, host: &mut M) -> Result<KeyGraph, Stop> {
        let n = self.nodes;
        let mut outs: Vec<Vec<usize>> = host.fresh(n)?;
        let mut ins: Vec<Vec<usize>> = host.fresh(n)?;
        let mut i = 0;
        while i < n {
            outs.push(Vec::new());
            ins.push(Vec::new());
            i += 1;
        }
        let (outs, ins) = self.try_neighbors(outs, ins, host)?;
        // from the start
        let mut ahead = unmarked(host.fresh(n)?, n);
        ahead[0] = true;
        // A node is marked before its only push in each traversal.
        let mut stack: Vec<usize> = host.fresh(n)?;
        stack.push(0);
        while !stack.is_empty() {
            let k = stack.len();
            let x = stack[k - 1];
            stack.resize(k - 1, 0);
            let mut j = 0;
            while j < outs[x].len() {
                let y = outs[x][j];
                if !ahead[y] {
                    ahead[y] = true;
                    stack.push(y);
                }
                j += 1;
            }
        }
        // to an end
        let mut behind = unmarked(host.fresh(n)?, n);
        let mut j = 0;
        while j < self.ends.items.len() {
            let x = self.ends.items[j];
            if !behind[x] {
                behind[x] = true;
                stack.push(x);
            }
            j += 1;
        }
        while !stack.is_empty() {
            let k = stack.len();
            let x = stack[k - 1];
            stack.resize(k - 1, 0);
            let mut j = 0;
            while j < ins[x].len() {
                let y = ins[x][j];
                if !behind[y] {
                    behind[y] = true;
                    stack.push(y);
                }
                j += 1;
            }
        }
        // the nodes kept, numbered in order, the start first
        let mut number: Vec<Option<usize>> = host.fresh(n)?;
        while number.len() < n {
            number.push(None);
        }
        let mut kept = 0;
        let mut x = 0;
        while x < n {
            if x == 0 || (ahead[x] && behind[x]) {
                number[x] = Some(kept);
                kept += 1;
            }
            x += 1;
        }
        let edges = self.try_kept_edges(&ahead, &behind, &number, host)?;
        let ends = self.try_kept_ends(&ahead, &number, host)?;
        Ok(KeyGraph {
            nodes: kept,
            edges,
            ends,
        })
    }

    fn try_neighbors<M: Slot<usize>>(
        &self,
        mut outs: Vec<Vec<usize>>,
        mut ins: Vec<Vec<usize>>,
        host: &mut M,
    ) -> Result<Adjacency, Stop> {
        let mut e = 0;
        while e < self.edges.len() {
            let (from, _, to) = self.edges[e];
            host.store(&mut outs[from], to)?;
            host.store(&mut ins[to], from)?;
            e += 1;
        }
        Ok((outs, ins))
    }

    fn try_kept_edges<M: Slot<Edge>>(
        &self,
        ahead: &[bool],
        behind: &[bool],
        number: &[Option<usize>],
        host: &mut M,
    ) -> Result<Vec<Edge>, Stop> {
        let mut edges = Vec::new();
        let mut e = 0;
        while e < self.edges.len() {
            let (from, p, to) = self.edges[e];
            if ahead[from] && behind[from] && ahead[to] && behind[to] {
                let a = kept_number(number[from]);
                let b = kept_number(number[to]);
                host.store(&mut edges, (a, self.pats[p], b))?;
            }
            e += 1;
        }
        Ok(edges)
    }

    fn try_kept_ends<M: Slot<usize>>(
        &self,
        ahead: &[bool],
        number: &[Option<usize>],
        host: &mut M,
    ) -> Result<Vec<usize>, Stop> {
        let mut ends = Vec::new();
        let mut j = 0;
        while j < self.ends.items.len() {
            let x = self.ends.items[j];
            if ahead[x] {
                let a = kept_number(number[x]);
                host.store(&mut ends, a)?;
            }
            j += 1;
        }
        Ok(ends)
    }
}

impl Default for GraphBuilder {
    fn default() -> GraphBuilder {
        GraphBuilder::new()
    }
}

// ---------------------------------------------------------------------------------------------
// The site walk

/// Which keys of lists end an edge of a graph: every key (`Reach`), or the keys whose member has a
/// `given` with a fallback (`Evidence.KeyOfFallback`, for `known`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Ends {
    All,
    Fallback,
}

/// The member `l` of `d` is a `given` with a fallback.
fn has_fallback(ctx: Ctx, d: usize, l: usize) -> bool {
    match ctx.member(d, l) {
        Some(m) => matches!(&ctx.program.exprs.nodes[m.expr], Node::Given(x, Some(_)) if *x == l),
        None => false,
    }
}

/// A key is of a member whose `given` has a fallback (Lean `Evidence.KeyOfFallback`). The site
/// reads a position only as at least 1, so every key a key of the world matches is one or none
/// is.
pub fn key_of_fallback(ctx: Ctx, heap: &Heap, paths: &mut Paths, key: usize) -> bool {
    copied(try_key_of_fallback(ctx, heap, paths, key, &mut Direct))
}

fn try_key_of_fallback<M: PathBuffer>(
    ctx: Ctx,
    heap: &Heap,
    paths: &mut Paths,
    key: usize,
    host: &mut M,
) -> Result<bool, Stop> {
    Ok(match heap.cells[key] {
        Cell::PathPush(before, Seg::Label(l)) => {
            match paths.read_path(ctx, heap, before, host)?.site {
                Some(d) => has_fallback(ctx, d, l),
                None => false,
            }
        }
        _ => false,
    })
}

/// The parts one part below a site of each definition (Lean `Site`): an application of it, to the
/// definition it applies, and a label of a `given` list of rows (then a position), to the
/// definition of its rows. In the order of the applications and of the members.
pub(crate) fn site_edges(ctx: Ctx) -> Vec<Vec<(Seg, usize)>> {
    let n = ctx.program.definitions.len();
    let mut out: Vec<Vec<(Seg, usize)>> = Vec::new();
    let mut d = 0;
    while d < n {
        out.push(Vec::new());
        d += 1;
    }
    fill_site_edges(ctx, out)
}

type SiteRows = Vec<Vec<(Seg, usize)>>;

fn fill_site_edges(ctx: Ctx, mut out: SiteRows) -> SiteRows {
    let n = ctx.program.definitions.len();
    let entries = &ctx.tables.application_of.entries;
    let mut i = 0;
    while i < entries.len() {
        let (d, name) = (entries[i].key.0, entries[i].key.1);
        if d < n {
            if let Some(f) = ctx.applied_definition(d, name) {
                out[d].push((Seg::Application(name), f));
            }
        }
        i += 1;
    }
    let mut d = 0;
    while d < n {
        let mut i = 0;
        while i < ctx.program.definitions[d].members.len() {
            if let Some(e) = row_edge(ctx, d, i) {
                out[d].push(e);
            }
            i += 1;
        }
        d += 1;
    }
    out
}

/// Count the same named applications and first row declarations that
/// fill_site_edges writes. Counts are by source, including repeated targets.
fn site_counts(ctx: Ctx, mut counts: Vec<usize>) -> Vec<usize> {
    let n = ctx.program.definitions.len();
    let entries = &ctx.tables.application_of.entries;
    let mut i = 0;
    while i < entries.len() {
        let (d, name) = (entries[i].key.0, entries[i].key.1);
        if d < n && ctx.applied_definition(d, name).is_some() {
            counts[d] += 1;
        }
        i += 1;
    }
    let mut d = 0;
    while d < n {
        let mut i = 0;
        while i < ctx.program.definitions[d].members.len() {
            if row_edge(ctx, d, i).is_some() {
                counts[d] += 1;
            }
            i += 1;
        }
        d += 1;
    }
    counts
}

fn try_site_rows<M: storage::Storage>(
    ctx: Ctx,
    host: &mut M,
) -> Result<(SiteRows, Vec<usize>), Stop> {
    let n = ctx.program.definitions.len();
    let slots = host.fresh(n)?;
    let queue = site_counts(ctx, storage::clear_slots(slots, n));
    let headers = host.fresh(n)?;
    let rows = successor_rows(&queue, headers, host)?;
    let edges = fill_site_edges(ctx, rows);
    Ok((edges, queue))
}

pub(crate) fn try_sites<M: storage::Storage>(
    ctx: Ctx,
    host: &mut M,
) -> Result<(SiteRows, Vec<bool>), Stop> {
    let n = ctx.program.definitions.len();
    let (edges, mut queue) = try_site_rows(ctx, host)?;
    reset(&mut queue, 0);
    let marks = host.fresh(n)?;
    let sites = mark_sites(ctx, &edges, queue, marks);
    Ok((edges, sites))
}

/// Unit discovery traverses the same edges as list admission, starting
/// from the definitions of the selected units.
pub(super) trait UnitSites {
    fn unit_sites(&mut self, ctx: Ctx) -> Result<(SiteRows, Vec<bool>), Stop>;
}

impl UnitSites for crate::plan::occurrences::Direct {
    fn unit_sites(&mut self, ctx: Ctx) -> Result<(SiteRows, Vec<bool>), Stop> {
        Ok((site_edges(ctx), vec![false; ctx.program.definitions.len()]))
    }
}

impl<M: storage::Storage> UnitSites for M {
    fn unit_sites(&mut self, ctx: Ctx) -> Result<(SiteRows, Vec<bool>), Stop> {
        let (edges, _) = try_site_rows(ctx, self)?;
        let n = ctx.program.definitions.len();
        let mut targets = self.fresh(n)?;
        while targets.len() < n {
            targets.push(false);
        }
        Ok((edges, targets))
    }
}

/// The part below a site of `d` that its member at the index `i` makes: its label, to the
/// definition of its rows, when it is the first member of its label and a `given` list of rows.
fn row_edge(ctx: Ctx, d: usize, i: usize) -> Option<(Seg, usize)> {
    let m = &ctx.program.definitions[d].members[i];
    if ctx.is_first_member(d, m.label, i) && ctx.is_given(m) {
        match Ctx::row_definition(&m.ty) {
            Some(f) => {
                let s = Seg::Label(m.label);
                Some((s, f))
            }
            None => None,
        }
    } else {
        None
    }
}

/// Mark the definition of each unit of `units` in `targets`, one flag for each definition.
pub(crate) fn mark_units(targets: &mut [bool], units: &[(usize, usize, usize)]) {
    let mut i = 0;
    while i < units.len() {
        if units[i].0 >= targets.len() {
            panic!("BUG: a unit is of a definition of the program");
        }
        targets[units[i].0] = true;
        i += 1;
    }
}

/// The definitions from whose sites a site of a definition of `targets` is reached along the site
/// edges.
pub(crate) fn leads_to(edges: &[Vec<(Seg, usize)>], targets: Vec<bool>) -> Vec<bool> {
    let n = edges.len();
    if targets.len() != n {
        panic!("BUG: the targets of the site walk are one for each definition");
    }
    let mut leads = targets;
    let mut changed = true;
    while changed {
        changed = false;
        let mut d = 0;
        while d < n {
            if !leads[d] {
                let mut k = 0;
                while k < edges[d].len() {
                    if leads[edges[d][k].1] {
                        leads[d] = true;
                        changed = true;
                    }
                    k += 1;
                }
            }
            d += 1;
        }
    }
    leads
}

/// Whether some definition is a target of the site walk.
fn any_target(targets: &[bool]) -> bool {
    let mut found = false;
    let mut d = 0;
    while !found && d < targets.len() {
        found = targets[d];
        d += 1;
    }
    found
}

/// What `site_walk` keeps: the site edges, the definitions that lead to a target, the keys that
/// end, the node of each definition met (`(definition, 0, 0)`), the node after each label from a
/// node (`(node, label, 0)`), and the nodes of definitions not yet walked from.
struct SiteWalk {
    edges: Vec<Vec<(Seg, usize)>>,
    leads: Vec<bool>,
    ends: Ends,
    at: KeyTable,
    after: KeyTable,
    stack: Vec<(usize, usize)>,
}

impl SiteWalk {
    /// The node of the definition `f`: a new one, to be walked from, when it has none.
    fn try_node_of<M: IndexBuffer + Slot<(usize, usize)>>(
        &mut self,
        b: &mut GraphBuilder,
        f: usize,
        host: &mut M,
    ) -> Result<usize, Stop> {
        match self.at.get((f, 0, 0)) {
            Some(y) => Ok(y),
            None => {
                let y = b.fresh();
                host.remember(&mut self.at, (f, 0, 0), y)?;
                host.store(&mut self.stack, (f, y))?;
                Ok(y)
            }
        }
    }

    /// The walk from every node on the stack, until none is left; each node taken from it needs the
    /// room of `site_walk`.
    fn try_run<M: EdgeBuffer + Slot<(usize, usize)>>(
        &mut self,
        ctx: Ctx,
        b: &mut GraphBuilder,
        host: &mut M,
    ) -> Result<(), Stop> {
        while !self.stack.is_empty() {
            storage::room(b.nodes)?;
            storage::room(b.edges.len())?;
            storage::room(b.pats.len())?;
            let k = self.stack.len();
            let (d, x) = self.stack[k - 1];
            self.stack.resize(k - 1, (0, 0));
            self.try_walk(ctx, b, d, x, host)?;
        }
        Ok(())
    }

    /// The site edges of the definition `d` that lead to a target, from its node `x`.
    fn try_walk<M: EdgeBuffer + Slot<(usize, usize)>>(
        &mut self,
        ctx: Ctx,
        b: &mut GraphBuilder,
        d: usize,
        x: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        let mut j = 0;
        while j < self.edges[d].len() {
            let step = self.edges[d][j];
            if self.leads[step.1] {
                self.try_link(ctx, b, d, x, step, host)?;
            }
            j += 1;
        }
        Ok(())
    }

    /// Only labels selected for this graph terminate a key.
    fn try_site_end<M: EdgeBuffer>(
        &self,
        ctx: Ctx,
        b: &mut GraphBuilder,
        d: usize,
        x: usize,
        l: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        if self.ends == Ends::All || has_fallback(ctx, d, l) {
            let e = b.try_end_node(host)?;
            b.try_edge(x, SegPat::Label(l), e, host)?;
        }
        Ok(())
    }

    /// Keep a single intermediate node for each row label at a site.
    fn try_after_label<M: IndexBuffer>(
        after: &mut KeyTable,
        b: &mut GraphBuilder,
        x: usize,
        l: usize,
        host: &mut M,
    ) -> Result<usize, Stop> {
        match after.get((x, l, 0)) {
            Some(a) => Ok(a),
            None => {
                let a = b.fresh();
                host.remember(after, (x, l, 0), a)?;
                Ok(a)
            }
        }
    }

    fn try_link<M: EdgeBuffer + Slot<(usize, usize)>>(
        &mut self,
        ctx: Ctx,
        b: &mut GraphBuilder,
        d: usize,
        x: usize,
        step: (Seg, usize),
        host: &mut M,
    ) -> Result<(), Stop> {
        let (seg, f) = step;
        match seg {
            Seg::Application(name) => {
                let y = self.try_node_of(b, f, host)?;
                b.try_edge(x, SegPat::Application(name), y, host)?;
            }
            Seg::Label(l) => {
                self.try_site_end(ctx, b, d, x, l, host)?;
                let a = Self::try_after_label(&mut self.after, b, x, l, host)?;
                b.try_edge(x, SegPat::Label(l), a, host)?;
                let y = self.try_node_of(b, f, host)?;
                b.try_edge(a, SegPat::AnyPosition, y, host)?;
            }
            Seg::Position(_) => panic!("BUG: a site edge is an application or a row"),
        }
        Ok(())
    }
}

/// The graph already owns its target flags. It only needs the adjacency rows.
pub(super) trait SiteEdges {
    fn adjacency(&mut self, ctx: Ctx) -> Result<SiteRows, Stop>;
}

impl SiteEdges for Direct {
    fn adjacency(&mut self, ctx: Ctx) -> Result<SiteRows, Stop> {
        Ok(site_edges(ctx))
    }
}

impl<M: storage::Storage> SiteEdges for M {
    fn adjacency(&mut self, ctx: Ctx) -> Result<SiteRows, Stop> {
        let (edges, _) = try_site_rows(ctx, self)?;
        Ok(edges)
    }
}

/// The site walk: from the node `from`, which stands for the root path, the keys
/// `q ++ [label l]` such that some site path `q ++ [label l, position j] ++ rest` is a site of a
/// definition of `targets` (one flag for each definition), each ending at the end node. With
/// `Ends::Fallback`, only those whose member has a fallback. Below `from` there is one node for each
/// definition, so a definition whose rows lead back to it gives a loop, and the keys through any
/// number of rows. Other keys start at `from` too, so no edge leads back to it: rows of the root
/// definition have their own node.
///
/// The definitions and the entries of the tables of members and of applications are each at most a
/// 64th of the indices there are, so a definition has fewer site edges than a 32nd of them. Each
/// node taken from the stack adds at most three nodes, edges and parts for each site edge of its
/// definition, and before it the builder holds at most an eighth of the indices, so none of them
/// overflows.
pub fn site_walk(
    ctx: Ctx,
    b: &mut GraphBuilder,
    from: usize,
    targets: Vec<bool>,
    ends: Ends,
) -> Result<(), Stop> {
    try_site_walk(ctx, b, from, targets, ends, &mut Direct)
}

fn try_site_walk<M: EdgeBuffer + Slot<(usize, usize)> + SiteEdges>(
    ctx: Ctx,
    b: &mut GraphBuilder,
    from: usize,
    targets: Vec<bool>,
    ends: Ends,
    host: &mut M,
) -> Result<(), Stop> {
    if !any_target(&targets) {
        return Ok(());
    }
    storage::step_room(ctx.program.definitions.len())?;
    storage::step_room(ctx.tables.members.entries.len())?;
    storage::step_room(ctx.tables.application_of.entries.len())?;
    let edges = host.adjacency(ctx)?;
    let leads = leads_to(&edges, targets);
    let root = ctx.program.root;
    if !leads[root] {
        return Ok(());
    }
    let mut w = SiteWalk {
        edges,
        leads,
        ends,
        at: host.index()?,
        after: host.index()?,
        stack: Vec::new(),
    };
    host.store(&mut w.stack, (root, from))?;
    w.try_run(ctx, b, host)
}

// ---------------------------------------------------------------------------------------------
// Consults

/// The dimension of the amounts that a value of a type may hold, also in a range and in a list
/// (Lean `Shape.amount`, `Shape.range`, `Shape.list`), if any.
pub(crate) fn amount_dimension(ty: &Ty) -> Option<&Vec<(usize, i64)>> {
    let e = match ty {
        Ty::Elem(e) | Ty::List(e) => e,
        Ty::Keyed(_, _) => return None,
    };
    match e {
        Elem::Measure(Meas::Dimension(d)) => Some(d),
        Elem::Range(RangeOf::Measure(Meas::Dimension(d))) => Some(d),
        _ => None,
    }
}

/// The definitions that are the site of some key (Lean `Site`): from the root, along the site
/// edges.
pub(crate) fn site_definitions(ctx: Ctx, edges: &[Vec<(Seg, usize)>]) -> Vec<bool> {
    mark_sites(ctx, edges, Vec::new(), Vec::new())
}

/// Mark on insertion so the queue holds each definition at most once.
fn mark_sites(
    ctx: Ctx,
    edges: &[Vec<(Seg, usize)>],
    mut queue: Vec<usize>,
    mut marks: Vec<bool>,
) -> Vec<bool> {
    let n = ctx.program.definitions.len();
    while marks.len() < n {
        marks.push(false);
    }
    if ctx.program.root < n {
        marks[ctx.program.root] = true;
        queue.push(ctx.program.root);
    }
    let mut next = 0;
    while next < queue.len() {
        let d = queue[next];
        let mut i = 0;
        while i < edges[d].len() {
            let target = edges[d][i].1;
            if target < n && !marks[target] {
                marks[target] = true;
                queue.push(target);
            }
            i += 1;
        }
        next += 1;
    }
    marks
}

/// The units that an amount of the shape of the member `l` of `d`, of the dimension `dim`, may
/// name, (definition, measure, unit), each once (Lean `Hnf.nameableUnits`: the units of the tables of
/// a site, of a rank lower than the member), and the vectors that `member` decides on (Lean
/// `Hnf.unitVectors`, `Hnf.unitTarget`): the dimension of the measure of each unit (`Program.dim`,
/// exponents of any size) and the dimension of the member, at the columns of the measures that
/// occur.
pub struct UnitVectors {
    pub units: Vec<(usize, usize, usize)>,
    pub vectors: Vec<Vec<Integer>>,
    pub target: Vec<Integer>,
}

struct UnitScan {
    seen: KeyTable,
    units: Vec<(usize, usize, usize)>,
}

impl UnitScan {
    fn candidate_rows<M: IndexBuffer + Slot<(usize, usize, usize)>>(
        &mut self,
        ctx: Ctx,
        rank: usize,
        d: usize,
        t: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        let table = &ctx.program.definitions[d].tables[t];
        let mut r = 0;
        while r < table.rows.len() {
            let (me, un) = (table.measure, table.rows[r].name);
            if ctx.size_row(d, me, un).is_some()
                && ctx.unit_rank(d, me, un) < rank
                && host.remember(&mut self.seen, (d, me, un), 0)?
            {
                host.store(&mut self.units, (d, me, un))?;
            }
            r += 1;
        }
        Ok(())
    }

    fn candidate_tables<M: IndexBuffer + Slot<(usize, usize, usize)>>(
        &mut self,
        ctx: Ctx,
        rank: usize,
        d: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        let mut t = 0;
        while t < ctx.program.definitions[d].tables.len() {
            self.candidate_rows(ctx, rank, d, t, host)?;
            t += 1;
        }
        Ok(())
    }
}

/// Keep the declaration order used by the integer span test. An existing
/// index entry reuses the first row without reserving another output.
fn scan_units<M: IndexBuffer + Slot<(usize, usize, usize)>>(
    ctx: Ctx,
    rank: usize,
    is_site: &[bool],
    host: &mut M,
) -> Result<Vec<(usize, usize, usize)>, Stop> {
    let mut scan = UnitScan {
        seen: host.index()?,
        units: Vec::new(),
    };
    let mut d = 0;
    while d < ctx.program.definitions.len() {
        if is_site[d] {
            scan.candidate_tables(ctx, rank, d, host)?;
        }
        d += 1;
    }
    Ok(scan.units)
}

/// Distinct unit rows reachable from a site and ranked below the member.
pub fn unit_candidates(ctx: Ctx, d: usize, l: usize) -> Vec<(usize, usize, usize)> {
    let rank = ctx.member_rank(d, l);
    let edges = site_edges(ctx);
    let is_site = site_definitions(ctx, &edges);
    match scan_units(ctx, rank, &is_site, &mut Direct) {
        Ok(units) => units,
        Err(_) => panic!("BUG: direct unit discovery cannot refuse storage"),
    }
}

pub(super) trait UnitBuffer:
    TableBuffer<u32>
    + TableBuffer<WideDim>
    + TableBuffer<(usize, Wide)>
    + TableBuffer<Integer>
    + TableBuffer<Vec<Integer>>
    + Slot<usize>
{
    fn candidates(
        &mut self,
        ctx: Ctx,
        d: usize,
        l: usize,
    ) -> Result<Vec<(usize, usize, usize)>, Stop>;
    fn dimension(&mut self, program: &Program, measure: usize) -> Result<WideDim, Stop>;
    fn exponent(&mut self, value: i64) -> Result<Wide, Stop>;
}

impl UnitBuffer for Direct {
    fn candidates(
        &mut self,
        ctx: Ctx,
        d: usize,
        l: usize,
    ) -> Result<Vec<(usize, usize, usize)>, Stop> {
        Ok(unit_candidates(ctx, d, l))
    }

    fn dimension(&mut self, program: &Program, measure: usize) -> Result<WideDim, Stop> {
        Ok(dim_wide(program, measure))
    }

    fn exponent(&mut self, value: i64) -> Result<Wide, Stop> {
        Ok(wide_of(value))
    }
}

impl<M: storage::Storage> UnitBuffer for M {
    fn candidates(
        &mut self,
        ctx: Ctx,
        d: usize,
        l: usize,
    ) -> Result<Vec<(usize, usize, usize)>, Stop> {
        let rank = ctx.member_rank(d, l);
        let (_, flags) = try_sites(ctx, self)?;
        scan_units(ctx, rank, &flags, self)
    }

    fn dimension(&mut self, program: &Program, measure: usize) -> Result<WideDim, Stop> {
        try_dim_wide(self, program, measure)
    }

    fn exponent(&mut self, value: i64) -> Result<Wide, Stop> {
        try_wide_of(self, value)
    }
}

/// Keep each measure's first column across the unit rows and the target.
fn extend_columns<M: Slot<usize>>(
    columns: &mut Vec<usize>,
    dim: &[(usize, Wide)],
    host: &mut M,
) -> Result<(), Stop> {
    let mut j = 0;
    while j < dim.len() {
        if !columns.contains(&dim[j].0) {
            host.store(columns, dim[j].0)?;
        }
        j += 1;
    }
    Ok(())
}

fn unit_dimensions<M: UnitBuffer>(
    program: &Program,
    out: &[(usize, usize, usize)],
    host: &mut M,
) -> Result<Vec<WideDim>, Stop> {
    let mut dims: Vec<WideDim> = host.fresh(out.len())?;
    let mut i = 0;
    while i < out.len() {
        let row = host.dimension(program, out[i].1)?;
        dims.push(row);
        i += 1;
    }
    Ok(dims)
}

fn unit_target<M: UnitBuffer>(dim: &[(usize, i64)], host: &mut M) -> Result<WideDim, Stop> {
    let mut target: WideDim = host.fresh(dim.len())?;
    let mut i = 0;
    while i < dim.len() {
        let power = host.exponent(dim[i].1)?;
        target.push((dim[i].0, power));
        i += 1;
    }
    Ok(target)
}

fn unit_columns<M: Slot<usize>>(
    dims: &[WideDim],
    target: &[(usize, Wide)],
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let mut columns = Vec::new();
    let mut i = 0;
    while i < dims.len() {
        extend_columns(&mut columns, &dims[i], host)?;
        i += 1;
    }
    extend_columns(&mut columns, target, host)?;
    Ok(columns)
}

fn dense_units<M: UnitBuffer>(
    dims: &[WideDim],
    columns: &[usize],
    host: &mut M,
) -> Result<Vec<Vec<Integer>>, Stop> {
    let mut vectors: Vec<Vec<Integer>> = host.fresh(dims.len())?;
    let mut i = 0;
    while i < dims.len() {
        let row = dense(&dims[i], columns, host)?;
        vectors.push(row);
        i += 1;
    }
    Ok(vectors)
}

fn try_unit_vectors<M: UnitBuffer>(
    ctx: Ctx,
    d: usize,
    l: usize,
    dim: &[(usize, i64)],
    host: &mut M,
) -> Result<UnitVectors, Stop> {
    let out = host.candidates(ctx, d, l)?;
    let dims = unit_dimensions(ctx.program, &out, host)?;
    let target = unit_target(dim, host)?;
    let columns = unit_columns(&dims, &target, host)?;
    let vectors = dense_units(&dims, &columns, host)?;
    let x = dense(&target, &columns, host)?;
    Ok(UnitVectors {
        units: out,
        vectors,
        target: x,
    })
}

/// The units that an amount of the shape of the member `l` of `d`, of the dimension `dim`, may
/// name, and their vectors (`UnitVectors`).
pub fn unit_vectors(ctx: Ctx, d: usize, l: usize, dim: &[(usize, i64)]) -> UnitVectors {
    match try_unit_vectors(ctx, d, l, dim, &mut Direct) {
        Ok(vectors) => vectors,
        Err(_) => panic!("BUG: direct dimension construction cannot refuse storage"),
    }
}

/// The units that an amount of the shape of the member `l` of `d` may name, (definition, measure,
/// unit), each once (Lean `Hnf.Nameable`: the unit of a table of a site, of a rank lower than the
/// member), when an amount of that shape exists: the dimension of the member is in the integer span
/// of the dimensions of their measures, decided by `member` (`nameable_iff`, first conjunct). None
/// otherwise, and none when the member holds no amount. It stops when the integers of `member` have
/// no room.
pub fn nameable_units(ctx: Ctx, d: usize, l: usize) -> Result<Vec<(usize, usize, usize)>, Stop> {
    try_nameable_units(ctx, d, l, &mut Direct)
}

pub(super) fn try_nameable_units<M: UnitBuffer + TableBuffer<Pivot>>(
    ctx: Ctx,
    d: usize,
    l: usize,
    host: &mut M,
) -> Result<Vec<(usize, usize, usize)>, Stop> {
    let mut out = Vec::new();
    let m = match ctx.member(d, l) {
        Some(m) => m,
        None => panic!("BUG: the units a member may name are asked for a member of the program"),
    };
    if let Some(dim) = amount_dimension(&m.ty) {
        let u = try_unit_vectors(ctx, d, l, dim, host)?;
        if try_member(host, &u.vectors, &u.target)? {
            out = u.units;
        }
    }
    Ok(out)
}

fn column_value<M: TableBuffer<u32>>(
    dim: &[(usize, Wide)],
    column: usize,
    host: &mut M,
) -> Result<Integer, Stop> {
    let mut x = zero();
    let mut j = 0;
    while j < dim.len() {
        if dim[j].0 == column {
            let magnitude = naturals::try_copy(host, &dim[j].1.magnitude.limbs)?;
            x = from_sign_magnitude(dim[j].1.negative, magnitude);
        }
        j += 1;
    }
    Ok(x)
}

/// The entries of a dimension at columns of measures, 0 where it has none (`Hnf.dense`).
fn dense<M: TableBuffer<u32> + TableBuffer<Integer>>(
    dim: &[(usize, Wide)],
    columns: &[usize],
    host: &mut M,
) -> Result<Vec<Integer>, Stop> {
    let mut v = host.fresh(columns.len())?;
    let mut c = 0;
    while c < columns.len() {
        let x = column_value(dim, columns[c], host)?;
        v.push(x);
        c += 1;
    }
    Ok(v)
}

/// The keys of the lists that a path passes through a row of, outermost first, without those on a
/// path of `seen`, which gets the path and every path above it.
fn try_push_row_keys<M: PathBuffer + Slot<usize>>(
    heap: &Heap,
    path: usize,
    seen: &mut PathIndex,
    out: &mut Vec<usize>,
    host: &mut M,
) -> Result<(), Stop> {
    host.register(seen, 0, 0)?;
    let (_, steps) = ascend_to_known(heap, seen, 0, path, host)?;
    let mut i = steps.len();
    while i > 0 {
        i -= 1;
        let (p, before, s) = steps[i];
        host.register(seen, p, 0)?;
        if matches!(s, Seg::Position(_))
            && matches!(heap.cells[before], Cell::PathPush(_, Seg::Label(_)))
        {
            host.store(out, before)?;
        }
    }
    Ok(())
}

/// The row keys of the paths of the factors of an amount (`push_row_keys` of each).
fn try_factor_row_keys<M: PathBuffer + Slot<usize>>(
    heap: &Heap,
    fs: &[ReqFactor],
    seen: &mut PathIndex,
    out: &mut Vec<usize>,
    host: &mut M,
) -> Result<(), Stop> {
    let mut i = 0;
    while i < fs.len() {
        try_push_row_keys(heap, fs[i].path, seen, out, host)?;
        i += 1;
    }
    Ok(())
}

/// Push the items of a list, the last first, so that the first is on top. Each push needs room
/// for one more value on the stack.
fn try_push_items_back<M: Slot<usize>>(
    stack: &mut Vec<usize>,
    items: &[usize],
    host: &mut M,
) -> Result<(), Stop> {
    let mut i = items.len();
    while i > 0 {
        i -= 1;
        storage::room(stack.len())?;
        host.store(stack, items[i])?;
    }
    Ok(())
}

fn try_row_value<M: PathBuffer + Slot<usize>>(
    value: &ReqVal,
    heap: &Heap,
    seen: &mut PathIndex,
    out: &mut Vec<usize>,
    stack: &mut Vec<usize>,
    host: &mut M,
) -> Result<(), Stop> {
    match value {
        ReqVal::Amount(_, fs) => try_factor_row_keys(heap, fs, seen, out, host)?,
        ReqVal::Range(a, b) => {
            storage::room(stack.len())?;
            host.store(stack, *b)?;
            host.store(stack, *a)?;
        }
        ReqVal::List(items) => try_push_items_back(stack, items, host)?,
        _ => {}
    }
    Ok(())
}

/// The row keys of a request value (Lean `ReqVal.RowKey`): for every path of an amount, every
/// list it passes through a row of, also in a range and in a list. Each as a path id, in order,
/// except those on a path of `seen`, which gets the paths read. The stack of the values still to
/// read needs room for each value pushed on it.
fn try_row_keys<M: PathBuffer + Slot<usize>>(
    ctx: Ctx,
    heap: &Heap,
    rv: usize,
    seen: &mut PathIndex,
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let mut out = Vec::new();
    let mut stack = Vec::new();
    host.store(&mut stack, rv)?;
    while !stack.is_empty() {
        let n = stack.len();
        let x = stack[n - 1];
        stack.resize(n - 1, 0);
        try_row_value(
            &ctx.request.values[x],
            heap,
            seen,
            &mut out,
            &mut stack,
            host,
        )?;
    }
    Ok(out)
}

/// What `consults_rows` gave the builder of a graph already: the members whose units it marked, by
/// (definition, label, 0), the paths whose row keys it added, and the definitions of the units
/// marked, one flag for each definition, for the site walk.
pub struct Consulted {
    members: KeyTable,
    paths: PathIndex,
    targets: Vec<bool>,
}

impl Consulted {
    pub fn new(ctx: Ctx) -> Consulted {
        copied(Self::try_new(ctx, &mut Direct))
    }

    fn try_new<M: IndexBuffer + TableBuffer<bool>>(ctx: Ctx, host: &mut M) -> Result<Self, Stop> {
        let n = ctx.program.definitions.len();
        Ok(Consulted {
            members: host.index()?,
            paths: PathIndex::new(),
            targets: unmarked(host.fresh(n)?, n),
        })
    }
}

/// The keys that the rule of a `given` met by a closure consults besides its own key (Lean
/// `Ctx.Consults`, second disjunct), from the start of the builder to its end node:
///
/// - the row keys of the value supplied at its key, when the value has the shape of the member,
///   each a chain;
/// - when a request that widens the request may supply a key its key matches (`GivenAt::open`,
///   `World.Supplies`), the definitions of the units that an amount of the shape of the member may
///   name (`nameable_units`; `nameable_iff`), once per member, as targets of the site walk
///   (`Consulted`).
///
/// With `Ends::Fallback`, only the row keys whose member has a fallback. It stops when the
/// supplied value has no room to be walked, or the stack of `row_keys` has no room.
fn try_consults_rows<
    M: EdgeBuffer
        + PathBuffer
        + Slot<KnownPath>
        + SearchBuffer
        + DimensionBuffer
        + UnitBuffer
        + TableBuffer<Pivot>,
>(
    world: &mut World,
    heap: &Heap,
    b: &mut GraphBuilder,
    g: &GivenAt,
    met: &mut Consulted,
    ends: Ends,
    host: &mut M,
) -> Result<(), Stop> {
    if world.kind != Kind::Widening {
        panic!("BUG: Consults is read in the world of the requests that widen the request");
    }
    let ctx = world.ctx;
    if ctx.member(g.definition, g.label).is_none() {
        return Ok(());
    }
    try_supplied_rows(world, heap, b, g, &mut met.paths, ends, host)?;
    if g.open {
        try_open_units(ctx, g, met, host)?;
    }
    Ok(())
}

/// The row keys of the value `rv` that the request supplies at the key of a `given` met, each a
/// chain, when the value has the shape of the member (`chain_keys`). It stops when the value has no
/// room to be walked, or the stack of `row_keys` has no room.
fn try_supplied_rows<
    M: EdgeBuffer + PathBuffer + Slot<KnownPath> + SearchBuffer + DimensionBuffer,
>(
    world: &mut World,
    heap: &Heap,
    b: &mut GraphBuilder,
    g: &GivenAt,
    seen: &mut PathIndex,
    ends: Ends,
    host: &mut M,
) -> Result<(), Stop> {
    if let Some(rv) = g.supplied {
        let frame = world.table.place(g.place).frame;
        if world.try_shape(heap, frame, g.label, rv, host)? {
            let keys = try_row_keys(world.ctx, heap, rv, seen, host)?;
            try_chain_keys(world.ctx, heap, &mut world.paths, b, &keys, ends, host)?;
        }
    }
    Ok(())
}

/// Each key of `keys` as a chain; with `Ends::Fallback`, only the keys whose member has a
/// fallback.
fn try_chain_keys<M: EdgeBuffer + PathBuffer>(
    ctx: Ctx,
    heap: &Heap,
    paths: &mut Paths,
    b: &mut GraphBuilder,
    keys: &[usize],
    ends: Ends,
    host: &mut M,
) -> Result<(), Stop> {
    let mut j = 0;
    while j < keys.len() {
        try_chain_key(ctx, heap, paths, b, keys[j], ends, host)?;
        j += 1;
    }
    Ok(())
}

fn try_chain_key<M: EdgeBuffer + PathBuffer>(
    ctx: Ctx,
    heap: &Heap,
    paths: &mut Paths,
    b: &mut GraphBuilder,
    key: usize,
    ends: Ends,
    host: &mut M,
) -> Result<(), Stop> {
    if ends == Ends::All || try_key_of_fallback(ctx, heap, paths, key, host)? {
        b.try_chain(heap, key, host)?;
    }
    Ok(())
}

/// The definitions of the units that an amount of the shape of the member of an open `given` may
/// name, as targets of the site walk, once per member. It stops when the integers of `member` have
/// no room.
fn try_open_units<M: IndexBuffer + UnitBuffer + TableBuffer<Pivot>>(
    ctx: Ctx,
    g: &GivenAt,
    met: &mut Consulted,
    host: &mut M,
) -> Result<(), Stop> {
    if IndexBuffer::remember(host, &mut met.members, (g.definition, g.label, 0), 0)? {
        let units = try_nameable_units(ctx, g.definition, g.label, host)?;
        mark_units(&mut met.targets, &units);
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// The graphs of `open` and `known`

/// `open` of a place (Lean `Open`) from the closure `Pending` from it: the key of every
/// `given` met with no fallback that no argument binds, unless the request supplies it.
///
/// The builder has a node for each path of the heap it holds and the end node, and an edge into each
/// of those nodes and one for each `given`, so a heap and a closure that each hold at most an eighth
/// of the indices there are leave indices for all of them.
pub fn open_graph(heap: &Heap, closed: &Closed) -> Result<KeyGraph, Stop> {
    try_open_graph(heap, closed, &mut Direct)
}

pub(super) fn try_open_graph<M: EdgeBuffer + PathBuffer + PruneBuffer>(
    heap: &Heap,
    closed: &Closed,
    host: &mut M,
) -> Result<KeyGraph, Stop> {
    if closed.closure != Closure::Pending {
        panic!("BUG: `open` is read from the closure Pending");
    }
    storage::room(heap.cells.len())?;
    storage::room(closed.givens.len())?;
    let mut b = GraphBuilder::try_new(host)?;
    try_open_keys(heap, closed, &mut b, host)?;
    b.try_finish(host)
}

fn try_open_keys<M: EdgeBuffer + PathBuffer>(
    heap: &Heap,
    closed: &Closed,
    b: &mut GraphBuilder,
    host: &mut M,
) -> Result<(), Stop> {
    let mut i = 0;
    while i < closed.givens.len() {
        let g = closed.givens[i];
        if !g.fallback && g.supplied.is_none() {
            b.try_chain_part(heap, g.instance, Seg::Label(g.label), host)?;
        }
        i += 1;
    }
    Ok(())
}

/// `known` of a place (Lean `Known`) from the closure `Reaches` from it: the keys of the reach
/// (`Reach`: what every `given` met consults, `Ctx.Consults`) that have a value (`Ctx.HasValue`).
/// The reach is built with every key (`Ends::All`) and `known` with the keys whose member has a
/// fallback (`Ends::Fallback`), and then every key the request supplies that the reach spells.
///
/// Besides what the reach needs (`reach_graph`), the builder has an edge into the end node for each
/// key of the request. A key is a cell of the heap, so the room that the reach checks leaves
/// indices for them.
pub fn known_graph(world: &mut World, heap: &Heap, closed: &Closed) -> Result<KeyGraph, Stop> {
    try_known_graph(world, heap, closed, &mut Direct)
}

pub(super) fn try_known_graph<
    M: EdgeBuffer
        + PathBuffer
        + PruneBuffer
        + Slot<KnownPath>
        + Slot<(usize, usize)>
        + SearchBuffer
        + DimensionBuffer
        + UnitBuffer
        + SiteEdges
        + TableBuffer<Pivot>
        + Slot<IdSet>,
>(
    world: &mut World,
    heap: &Heap,
    closed: &Closed,
    host: &mut M,
) -> Result<KeyGraph, Stop> {
    let spelled = try_reach_graph(world, heap, closed, host)?;
    let ctx = world.ctx;
    let mut known = GraphBuilder::try_new(host)?;
    let mut met = Consulted::try_new(ctx, host)?;
    try_givens_rows(
        world,
        heap,
        &mut known,
        closed,
        &mut met,
        Ends::Fallback,
        host,
    )?;
    try_known_entries(ctx, heap, &mut known, spelled, host)?;
    try_site_walk(ctx, &mut known, 0, met.targets, Ends::Fallback, host)?;
    known.try_finish(host)
}

/// `given_rows` of every `given` met, in order.
fn try_givens_rows<
    M: EdgeBuffer
        + PathBuffer
        + Slot<KnownPath>
        + SearchBuffer
        + DimensionBuffer
        + UnitBuffer
        + TableBuffer<Pivot>,
>(
    world: &mut World,
    heap: &Heap,
    b: &mut GraphBuilder,
    closed: &Closed,
    met: &mut Consulted,
    ends: Ends,
    host: &mut M,
) -> Result<(), Stop> {
    let mut i = 0;
    while i < closed.givens.len() {
        try_given_rows(world, heap, b, &closed.givens[i], met, ends, host)?;
        i += 1;
    }
    Ok(())
}

/// The own key of a `given` met, with `Ends::Fallback` only when its member has a fallback, and
/// what it consults (`consults_rows`).
fn try_given_rows<
    M: EdgeBuffer
        + PathBuffer
        + Slot<KnownPath>
        + SearchBuffer
        + DimensionBuffer
        + UnitBuffer
        + TableBuffer<Pivot>,
>(
    world: &mut World,
    heap: &Heap,
    b: &mut GraphBuilder,
    g: &GivenAt,
    met: &mut Consulted,
    ends: Ends,
    host: &mut M,
) -> Result<(), Stop> {
    if try_own_end(world, heap, g, ends, host)? {
        b.try_chain_part(heap, g.instance, Seg::Label(g.label), host)?;
    }
    try_consults_rows(world, heap, b, g, met, ends, host)
}

/// Add every key that the request supplies and that the graph `spelled` spells to the known keys.
fn try_known_entries<M: EdgeBuffer + PathBuffer + TableBuffer<Vec<usize>> + Slot<IdSet>>(
    ctx: Ctx,
    heap: &Heap,
    known: &mut GraphBuilder,
    spelled: KeyGraph,
    host: &mut M,
) -> Result<(), Stop> {
    let mut spelling = Spelling::try_new(spelled, host)?;
    let mut i = 0;
    while i < ctx.request.entries.len() {
        try_known_entry(ctx, heap, known, &mut spelling, i, host)?;
        i += 1;
    }
    Ok(())
}

/// The own key of a `given` met ends a chain: with `Ends::All` always, with `Ends::Fallback` when
/// its member has a fallback.
fn try_own_end<M: PathBuffer>(
    world: &mut World,
    heap: &Heap,
    g: &GivenAt,
    ends: Ends,
    host: &mut M,
) -> Result<bool, Stop> {
    let fallback = match world
        .paths
        .read_path(world.ctx, heap, g.instance, host)?
        .site
    {
        Some(d) => has_fallback(world.ctx, d, g.label),
        None => false,
    };
    Ok(ends == Ends::All || fallback)
}

/// Add the key of the entry `i` of the request to the known keys, when the entry is the first of its
/// key and the graph of `spelling` spells the key.
fn try_known_entry<M: EdgeBuffer + PathBuffer + Slot<IdSet>>(
    ctx: Ctx,
    heap: &Heap,
    known: &mut GraphBuilder,
    spelling: &mut Spelling,
    i: usize,
    host: &mut M,
) -> Result<(), Stop> {
    let k = ctx.request.entries[i].0;
    if first_entry_is(ctx, k, i) && spelling.try_spells(heap, k, host)? {
        known.try_chain(heap, k, host)?;
    }
    Ok(())
}

/// The entry `i` of the request is the first of its key `k`.
fn first_entry_is(ctx: Ctx, k: usize, i: usize) -> bool {
    match ctx.request.first_entry(k) {
        Some(j) => j == i,
        None => panic!("BUG: the key of an entry has a first entry (Request::supply)"),
    }
}

/// The reach of a place (Lean `Reach`) from the closure `Reaches` from it, as a key graph: what
/// every `given` met consults.
///
/// The builder has a node for each path of the heap it holds and the end node, an edge into each of
/// those nodes, one into the end node for each `given` and one for each row key, a path of the heap,
/// and what the site walk adds (`site_walk`), so a heap and a closure that each hold at most an
/// eighth of the indices there are leave indices for all of them.
pub fn reach_graph(world: &mut World, heap: &Heap, closed: &Closed) -> Result<KeyGraph, Stop> {
    try_reach_graph(world, heap, closed, &mut Direct)
}

pub(super) fn try_reach_graph<
    M: EdgeBuffer
        + PathBuffer
        + PruneBuffer
        + Slot<KnownPath>
        + Slot<(usize, usize)>
        + SearchBuffer
        + DimensionBuffer
        + UnitBuffer
        + SiteEdges
        + TableBuffer<Pivot>,
>(
    world: &mut World,
    heap: &Heap,
    closed: &Closed,
    host: &mut M,
) -> Result<KeyGraph, Stop> {
    if closed.closure != Closure::Reaches {
        panic!("BUG: the reach is read from the closure Reaches");
    }
    storage::room(heap.cells.len())?;
    storage::room(closed.givens.len())?;
    let mut reach = GraphBuilder::try_new(host)?;
    let mut met = Consulted::try_new(world.ctx, host)?;
    try_givens_rows(world, heap, &mut reach, closed, &mut met, Ends::All, host)?;
    try_site_walk(world.ctx, &mut reach, 0, met.targets, Ends::All, host)?;
    reach.try_finish(host)
}

#[cfg(test)]
pub(super) mod tests;
