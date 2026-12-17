//! Key graphs (design G; Lean `Specification/Ir/KeyGraph.lean`): finite graphs whose paths from
//! the start spell keys of requests. `query` gives `needed` and `known` as key graphs.
//!
//! - `SegPat` and `KeyGraph` are the Lean types one to one: nodes `0 .. nodes - 1`, the start `0`,
//!   edges each spelling one part of a key, and the nodes where a key may end. `KeyGraph::spells`
//!   is `KeyGraph.Spells`, run on the key; `KeyGraph::chain` is `KeyGraph.chain`.
//! - `GraphBuilder` makes a graph with every node of a key, every edge and every end once, and
//!   drops at the end the nodes that are not on a path from the start to an end, which spell no
//!   key.
//! - The site walk (`known`): the keys of the lists whose rows an amount of the shape
//!   of a member may name (`nameable_iff`, second conjunct), as a graph over (definition, rows).
//! - `consults_rows`: the keys that the rule of a `given` place consults besides its own key
//!   (`Ctx.Consults`, second disjunct): the row keys of the value of the shape of the member
//!   supplied at its key, and, when a request that widens the request may supply one, the site walk
//!   of the units that such an amount may name (`nameable_units`, decided with `hnf::member` as
//!   `nameable_iff` states).
//! - `needed_graph`, `reach_graph`, `known_graph`: from the closures of the machine
//!   (`machine::close`), a node per context, the parts of each region entered as a chain between
//!   the nodes, and the keys of the `given`s met (and what they consult) as chains to the end node.
//!   A node of a context stands for every path of edges from node 0 to it, so a graph of the size
//!   of the closure spells the keys of every instance of every region class.

use crate::eval::cells::{path_of_prefix, path_segments};
use crate::eval::context::Ctx;
use crate::eval::given::shape_of_member;
use crate::eval::heap::{Heap, Seg};
use crate::eval::query::astep::key_rows;
use crate::eval::query::canon::zero_to_one;
use crate::eval::query::hnf::{from_sign_magnitude, member as hnf_member, zero, Integer};
use crate::eval::query::machine::{Closed, Closure, GivenAt};
use crate::eval::query::table::IdSet;
use crate::eval::query::world::{Kind, World};
use crate::eval::request::ReqVal;
use crate::eval::table::KeyTable;
use crate::ir::program::Node;
use crate::ir::syntax::{Elem, Meas, RangeOf, Ty};
use crate::plan::measures::{dim_wide, wide_of, Wide, WideDim};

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

    /// The graph spells a key (Lean `KeyGraph.Spells`): the nodes reached from the start along
    /// the parts of the key, one part at a time, hold an end.
    pub fn spells(&self, segs: &[Seg]) -> bool {
        let mut current = vec![false; self.nodes];
        if self.nodes == 0 {
            return false;
        }
        current[0] = true;
        let mut i = 0;
        while i < segs.len() {
            let mut next = vec![false; self.nodes];
            let mut e = 0;
            while e < self.edges.len() {
                let (from, p, to) = self.edges[e];
                if current[from] && seg_spells(p, segs[i]) {
                    next[to] = true;
                }
                e += 1;
            }
            current = next;
            i += 1;
        }
        let mut found = false;
        let mut k = 0;
        while !found && k < self.ends.len() {
            found = current[self.ends[k]];
            k += 1;
        }
        found
    }
}

/// The kinds of the keys of the nodes of a builder, the first number of a key: the node from which a
/// part leads to a node (`chain_to`), the end node, and the node of a context of a closure.
pub const NODE_SUFFIX: usize = 0;
pub const NODE_END: usize = 1;
pub const NODE_CONTEXT: usize = 2;

/// A key graph in the making: its nodes, the node of each key, its parts, its edges and its ends,
/// each once. The start is node `0`.
pub struct GraphBuilder {
    nodes: usize,
    /// (kind, a, b) of a node to the node.
    keys: KeyTable,
    /// The parts of edges, and the index of a part to its position.
    pats: Vec<SegPat>,
    pat_index: KeyTable,
    /// (from, part, to), the part by its position in `pats`.
    edges: Vec<(usize, usize, usize)>,
    edge_index: KeyTable,
    ends: IdSet,
}

impl GraphBuilder {
    /// A builder with the start only.
    pub fn new() -> GraphBuilder {
        GraphBuilder {
            nodes: 1,
            keys: KeyTable::new(),
            pats: Vec::new(),
            pat_index: KeyTable::new(),
            edges: Vec::new(),
            edge_index: KeyTable::new(),
            ends: IdSet::new(),
        }
    }

    /// A new node of no key.
    pub fn fresh(&mut self) -> usize {
        self.nodes += 1;
        self.nodes - 1
    }

    /// The node of a key, made when the key has none.
    pub fn node(&mut self, key: (usize, usize, usize)) -> usize {
        match self.keys.get(key) {
            Some(n) => n,
            None => {
                let n = self.fresh();
                self.keys.insert(key, n);
                n
            }
        }
    }

    /// The node of a key, if it has one.
    pub fn find(&self, key: (usize, usize, usize)) -> Option<usize> {
        self.keys.get(key)
    }

    /// Give a key a node, when it has none. Whether it had none.
    pub fn bind(&mut self, key: (usize, usize, usize), node: usize) -> bool {
        if node >= self.nodes {
            panic!("BUG: a key is bound to a node of the builder");
        }
        self.keys.insert(key, node)
    }

    /// The position of a part in `pats`.
    fn pat(&mut self, p: SegPat) -> usize {
        let k = pat_key(p);
        match self.pat_index.get(k) {
            Some(i) => i,
            None => {
                self.pats.push(p);
                self.pat_index.insert(k, self.pats.len() - 1);
                self.pats.len() - 1
            }
        }
    }

    /// Add an edge. Whether it was not there.
    pub fn edge(&mut self, from: usize, p: SegPat, to: usize) -> bool {
        if from >= self.nodes || to >= self.nodes {
            panic!("BUG: an edge is between nodes of the builder");
        }
        let i = self.pat(p);
        let added = self.edge_index.insert((from, i, to), self.edges.len());
        if added {
            self.edges.push((from, i, to));
        }
        added
    }

    /// Let a key end at a node. Whether it could not.
    pub fn end(&mut self, n: usize) -> bool {
        if n >= self.nodes {
            panic!("BUG: an end is a node of the builder");
        }
        self.ends.insert(n)
    }

    /// The end node: one node with no edge out, where every key that ends after a last part goes.
    pub fn end_node(&mut self) -> usize {
        let n = self.node((NODE_END, 0, 0));
        self.end(n);
        n
    }

    /// The chain of a key of the world (at least one part) from a node to a node: an edge for each
    /// part. The node before each part but the first is the node of (the node after the part, the
    /// part), shared with every chain that ends the same way: it has that one edge out, so it
    /// spells exactly what the chain spells from it.
    pub fn chain_to(&mut self, from: usize, segs: &[Seg], to: usize) {
        if segs.is_empty() {
            panic!("BUG: a chain of a key has a part");
        }
        let mut at = to;
        let mut i = segs.len() - 1;
        while i > 0 {
            let p = of_segment(segs[i]);
            let k = self.pat(p);
            let before = self.node((NODE_SUFFIX, at, k));
            self.edge(before, p, at);
            at = before;
            i -= 1;
        }
        self.edge(from, of_segment(segs[0]), at);
    }

    /// The number of nodes made so far.
    pub fn node_count(&self) -> usize {
        self.nodes
    }

    /// The graph: the start, and the nodes on some path from the start to an end, in the order
    /// they were made; the edges between them and the ends among them, in the order they were
    /// added. A node on no such path spells no key, so the graph spells the keys of the builder.
    pub fn finish(&self) -> KeyGraph {
        let n = self.nodes;
        let mut outs: Vec<Vec<usize>> = Vec::new();
        let mut ins: Vec<Vec<usize>> = Vec::new();
        let mut i = 0;
        while i < n {
            outs.push(Vec::new());
            ins.push(Vec::new());
            i += 1;
        }
        let mut e = 0;
        while e < self.edges.len() {
            let (from, _, to) = self.edges[e];
            outs[from].push(to);
            ins[to].push(from);
            e += 1;
        }
        // from the start
        let mut ahead = vec![false; n];
        ahead[0] = true;
        let mut stack = Vec::new();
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
        let mut behind = vec![false; n];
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
        let mut number: Vec<Option<usize>> = Vec::new();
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
        let mut edges = Vec::new();
        let mut e = 0;
        while e < self.edges.len() {
            let (from, p, to) = self.edges[e];
            if ahead[from] && behind[from] && ahead[to] && behind[to] {
                match (number[from], number[to]) {
                    (Some(a), Some(b)) => edges.push((a, self.pats[p], b)),
                    _ => panic!("BUG: a node on a path from the start to an end is kept"),
                }
            }
            e += 1;
        }
        let mut ends = Vec::new();
        let mut j = 0;
        while j < self.ends.items.len() {
            let x = self.ends.items[j];
            if ahead[x] {
                match number[x] {
                    Some(a) => ends.push(a),
                    None => panic!("BUG: an end reached from the start is kept"),
                }
            }
            j += 1;
        }
        KeyGraph {
            nodes: kept,
            edges,
            ends,
        }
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
pub fn key_of_fallback(ctx: Ctx, heap: &mut Heap, key: usize) -> bool {
    let one = zero_to_one(heap, key);
    let segs = path_segments(heap, one);
    if segs.is_empty() {
        return false;
    }
    let last = segs.len() - 1;
    match segs[last] {
        Seg::Label(l) => {
            let before = path_of_prefix(heap, &segs, last);
            match ctx.site(heap, before) {
                Some(d) => has_fallback(ctx, d, l),
                None => false,
            }
        }
        _ => false,
    }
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

/// The definitions from whose sites a site of the definition of a unit of `units` is reached
/// along the site edges.
pub(crate) fn leads_to_units(
    edges: &[Vec<(Seg, usize)>],
    units: &[(usize, usize, usize)],
) -> Vec<bool> {
    let n = edges.len();
    let mut leads = vec![false; n];
    let mut i = 0;
    while i < units.len() {
        if units[i].0 >= n {
            panic!("BUG: a unit is of a definition of the program");
        }
        leads[units[i].0] = true;
        i += 1;
    }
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

/// The site walk: from the node `from`, which stands for the root path, the keys
/// `q ++ [label l]` such that some site path `q ++ [label l, position j] ++ rest` is a site of the
/// definition of a unit of `units`, through at most `rows_limit` rows (`Key.rows`), each ending at
/// the end node. With `Ends::Fallback`, only those whose member has a fallback. Nodes are
/// (definition, rows); an application keeps the rows and a row adds one.
pub fn site_walk(
    ctx: Ctx,
    b: &mut GraphBuilder,
    from: usize,
    units: &[(usize, usize, usize)],
    rows_limit: usize,
    ends: Ends,
) {
    if units.is_empty() {
        return;
    }
    let edges = site_edges(ctx);
    let leads = leads_to_units(&edges, units);
    let root = ctx.program.root;
    if !leads[root] {
        return;
    }
    // (definition, rows, 0) to the node; (node, label, 0) to the node after the label
    let mut at = KeyTable::new();
    let mut after = KeyTable::new();
    at.insert((root, 0, 0), from);
    let mut stack = Vec::new();
    stack.push((root, 0, from));
    while !stack.is_empty() {
        let k = stack.len();
        let (d, rows, x) = stack[k - 1];
        stack.resize(k - 1, (0, 0, 0));
        let mut j = 0;
        while j < edges[d].len() {
            let (seg, f) = edges[d][j];
            if leads[f] {
                match seg {
                    Seg::Application(name) => {
                        let y = match at.get((f, rows, 0)) {
                            Some(y) => y,
                            None => {
                                let y = b.fresh();
                                at.insert((f, rows, 0), y);
                                stack.push((f, rows, y));
                                y
                            }
                        };
                        b.edge(x, SegPat::Application(name), y);
                    }
                    Seg::Label(l) => {
                        if ends == Ends::All || has_fallback(ctx, d, l) {
                            let e = b.end_node();
                            b.edge(x, SegPat::Label(l), e);
                        }
                        if rows < rows_limit {
                            let a = match after.get((x, l, 0)) {
                                Some(a) => a,
                                None => {
                                    let a = b.fresh();
                                    after.insert((x, l, 0), a);
                                    a
                                }
                            };
                            b.edge(x, SegPat::Label(l), a);
                            let y = match at.get((f, rows + 1, 0)) {
                                Some(y) => y,
                                None => {
                                    let y = b.fresh();
                                    at.insert((f, rows + 1, 0), y);
                                    stack.push((f, rows + 1, y));
                                    y
                                }
                            };
                            b.edge(a, SegPat::AnyPosition, y);
                        }
                    }
                    Seg::Position(_) => panic!("BUG: a site edge is an application or a row"),
                }
            }
            j += 1;
        }
    }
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
    let n = ctx.program.definitions.len();
    let mut is_site = vec![false; n];
    let mut stack = Vec::new();
    stack.push(ctx.program.root);
    while !stack.is_empty() {
        let k = stack.len();
        let d = stack[k - 1];
        stack.resize(k - 1, 0);
        if d < n && !is_site[d] {
            is_site[d] = true;
            let mut i = 0;
            while i < edges[d].len() {
                stack.push(edges[d][i].1);
                i += 1;
            }
        }
    }
    is_site
}

/// The units that an amount of the shape of the member `l` of `d`, of the dimension `dim`, may
/// name, (definition, measure, unit), each once (Lean `Hnf.nameableUnits`: the units of the tables of
/// a site, of a rank lower than the member), and the vectors that `member` decides on (Lean
/// `Hnf.unitVectors`, `Hnf.unitTarget`): the dimension of the measure of each unit (`Program.dim`,
/// exponents of any size) and the dimension of the member, at the columns of the measures that
/// occur. The planner bounds the room of `member` on these vectors (`plan::room`).
pub struct UnitVectors {
    pub units: Vec<(usize, usize, usize)>,
    pub vectors: Vec<Vec<Integer>>,
    pub target: Vec<Integer>,
}

/// Distinct unit rows reachable from a site and ranked below the member.
/// Keep the declaration order used by the integer span test.
pub fn unit_candidates(ctx: Ctx, d: usize, l: usize) -> Vec<(usize, usize, usize)> {
    let mut out = Vec::new();
    let rank = ctx.member_rank(d, l);
    let edges = site_edges(ctx);
    let is_site = site_definitions(ctx, &edges);
    let mut seen = KeyTable::new();
    let mut dd = 0;
    while dd < ctx.program.definitions.len() {
        let tables = &ctx.program.definitions[dd].tables;
        let mut t = 0;
        while is_site[dd] && t < tables.len() {
            let mut r = 0;
            while r < tables[t].rows.len() {
                let (me, un) = (tables[t].measure, tables[t].rows[r].name);
                if ctx.size_row(dd, me, un).is_some()
                    && ctx.unit_rank(dd, me, un) < rank
                    && seen.insert((dd, me, un), 0)
                {
                    out.push((dd, me, un));
                }
                r += 1;
            }
            t += 1;
        }
        dd += 1;
    }
    out
}

/// The units that an amount of the shape of the member `l` of `d`, of the dimension `dim`, may
/// name, and their vectors (`UnitVectors`).
pub fn unit_vectors(ctx: Ctx, d: usize, l: usize, dim: &[(usize, i64)]) -> UnitVectors {
    let out = unit_candidates(ctx, d, l);
    // the measures that occur, as the columns of the vectors
    let mut dims: Vec<WideDim> = Vec::with_capacity(out.len());
    let mut i = 0;
    while i < out.len() {
        dims.push(dim_wide(ctx.program, out[i].1));
        i += 1;
    }
    let mut target: WideDim = Vec::new();
    let mut i = 0;
    while i < dim.len() {
        target.push((dim[i].0, wide_of(dim[i].1)));
        i += 1;
    }
    let mut columns: Vec<usize> = Vec::new();
    let mut i = 0;
    while i <= dims.len() {
        let v = if i < dims.len() { &dims[i] } else { &target };
        let mut j = 0;
        while j < v.len() {
            if !columns.contains(&v[j].0) {
                columns.push(v[j].0);
            }
            j += 1;
        }
        i += 1;
    }
    let mut vectors: Vec<Vec<Integer>> = Vec::with_capacity(dims.len());
    let mut i = 0;
    while i < dims.len() {
        vectors.push(dense(&dims[i], &columns));
        i += 1;
    }
    UnitVectors {
        units: out,
        vectors,
        target: dense(&target, &columns),
    }
}

/// The units that an amount of the shape of the member `l` of `d` may name, (definition, measure,
/// unit), each once (Lean `Hnf.Nameable`: the unit of a table of a site, of a rank lower than the
/// member), when an amount of that shape exists: the dimension of the member is in the integer span
/// of the dimensions of their measures, decided by `member` (`nameable_iff`, first conjunct). None
/// otherwise, and none when the member holds no amount.
pub fn nameable_units(ctx: Ctx, d: usize, l: usize) -> Vec<(usize, usize, usize)> {
    let mut out = Vec::new();
    let m = match ctx.member(d, l) {
        Some(m) => m,
        None => panic!("BUG: the units a member may name are asked for a member of the program"),
    };
    if let Some(dim) = amount_dimension(&m.ty) {
        let u = unit_vectors(ctx, d, l, dim);
        if hnf_member(&u.vectors, &u.target) {
            out = u.units;
        }
    }
    out
}

/// The entries of a dimension at columns of measures, 0 where it has none (`Hnf.dense`).
fn dense(dim: &[(usize, Wide)], columns: &[usize]) -> Vec<Integer> {
    let mut v = Vec::with_capacity(columns.len());
    let mut c = 0;
    while c < columns.len() {
        let mut x = zero();
        let mut j = 0;
        while j < dim.len() {
            if dim[j].0 == columns[c] {
                x = from_sign_magnitude(dim[j].1.negative, dim[j].1.magnitude.clone());
            }
            j += 1;
        }
        v.push(x);
        c += 1;
    }
    v
}

/// The row keys of a request value (Lean `ReqVal.RowKey`): for every path of an amount, every
/// list it passes through a row of, also in a range and in a list. Each as a path id, in order.
fn row_keys(ctx: Ctx, heap: &mut Heap, rv: usize) -> Vec<usize> {
    let mut out = Vec::new();
    let mut stack = Vec::new();
    stack.push(rv);
    while !stack.is_empty() {
        let n = stack.len();
        let x = stack[n - 1];
        stack.resize(n - 1, 0);
        match &ctx.request.values[x] {
            ReqVal::Amount(_, fs) => {
                let mut i = 0;
                while i < fs.len() {
                    let segs = path_segments(heap, fs[i].path);
                    let mut j = 0;
                    while j + 1 < segs.len() {
                        if matches!(segs[j], Seg::Label(_))
                            && matches!(segs[j + 1], Seg::Position(_))
                        {
                            out.push(path_of_prefix(heap, &segs, j + 1));
                        }
                        j += 1;
                    }
                    i += 1;
                }
            }
            ReqVal::Range(a, b) => {
                stack.push(*b);
                stack.push(*a);
            }
            ReqVal::List(items) => {
                let mut i = items.len();
                while i > 0 {
                    i -= 1;
                    stack.push(items[i]);
                }
            }
            _ => {}
        }
    }
    out
}

/// The keys that the rule of a `given` met by a closure consults besides its own key (Lean
/// `Ctx.Consults`, second disjunct), from the start of the builder to its end node:
///
/// - the row keys of the value supplied at its key, when the value has the shape of the member,
///   through at most `rows_limit` rows, each a chain (a key below a root is never supplied);
/// - when a request that widens the request may supply a key its key matches (`GivenAt::open`,
///   `World.Supplies`), the site walk of the units that an amount of the shape of the member may
///   name (`nameable_units`; `nameable_iff`), once per member (`walked`).
///
/// With `Ends::Fallback`, only the keys whose member has a fallback.
pub fn consults_rows(
    world: &mut World,
    heap: &mut Heap,
    b: &mut GraphBuilder,
    g: &GivenAt,
    walked: &mut KeyTable,
    ends: Ends,
) {
    if world.kind != Kind::Widening {
        panic!("BUG: Consults is read in the world of the requests that widen the request");
    }
    let ctx = world.ctx;
    let rows_limit = world.rows_limit;
    let m = match ctx.member(g.definition, g.label) {
        Some(m) => m,
        None => return,
    };
    if let Some(rv) = g.supplied {
        let frame = world.table.place(g.place).frame;
        if shape_of_member(ctx, heap, frame, g.label, &m.ty, rv) {
            let keys = row_keys(ctx, heap, rv);
            let mut j = 0;
            while j < keys.len() {
                if key_rows(heap, keys[j]) <= rows_limit
                    && (ends == Ends::All || key_of_fallback(ctx, heap, keys[j]))
                {
                    let segs = path_segments(heap, keys[j]);
                    let e = b.end_node();
                    b.chain_to(0, &segs, e);
                }
                j += 1;
            }
        }
    }
    if g.open && walked.insert((g.definition, g.label, 0), 0) {
        let units = nameable_units(ctx, g.definition, g.label);
        site_walk(ctx, b, 0, &units, rows_limit, ends);
    }
}

// ---------------------------------------------------------------------------------------------
// The graphs of `needed` and `known`

/// The node of each context of a closure, the start for node 0, and an edge chain for each region
/// entered: its parts from the node it is entered from to its node.
fn contexts(heap: &Heap, b: &mut GraphBuilder, closed: &Closed) -> Vec<usize> {
    let mut at = Vec::new();
    let mut k = 0;
    while k < closed.contexts.len() {
        if k == 0 {
            b.bind((NODE_CONTEXT, 0, 0), 0);
            at.push(0);
        } else {
            at.push(b.node((NODE_CONTEXT, k, 0)));
        }
        k += 1;
    }
    let mut i = 0;
    while i < closed.edges.len() {
        let e = closed.edges[i];
        let segs = path_segments(heap, e.path);
        b.chain_to(at[e.from], &segs, at[e.to]);
        i += 1;
    }
    at
}

/// The parts of the key of a `given` below the root of its node: the path of its instance, then
/// its label.
fn own_parts(heap: &Heap, g: &GivenAt) -> Vec<Seg> {
    let mut segs = path_segments(heap, g.instance);
    segs.push(Seg::Label(g.label));
    segs
}

/// `needed` of a place (Lean `Needed`) from the closure `Pending` from it: the key of every
/// `given` with no fallback that no argument binds, met in a node, along every path of edges from
/// node 0 to it, unless the request supplies it (only a key of node 0 can be supplied).
pub fn needed_graph(heap: &Heap, closed: &Closed) -> KeyGraph {
    if closed.closure != Closure::Pending {
        panic!("BUG: needed is read from the closure Pending");
    }
    let mut b = GraphBuilder::new();
    let at = contexts(heap, &mut b, closed);
    let mut i = 0;
    while i < closed.givens.len() {
        let g = closed.givens[i];
        if !g.fallback && g.supplied.is_none() {
            let e = b.end_node();
            b.chain_to(at[g.node], &own_parts(heap, &g), e);
        }
        i += 1;
    }
    b.finish()
}

/// `known` of a place (Lean `Known`) from the closure `Reaches` from it: the keys of the reach
/// (`Reach`: what every `given` met consults, `Ctx.Consults`) that have a value (`Ctx.HasValue`).
/// The reach is built with every key (`Ends::All`) and `known` with the keys whose member has a
/// fallback (`Ends::Fallback`), and then every key the request supplies that the reach spells.
pub fn known_graph(world: &mut World, heap: &mut Heap, closed: &Closed) -> KeyGraph {
    let spelled = reach_graph(world, heap, closed);
    let ctx = world.ctx;
    let mut known = GraphBuilder::new();
    let at = contexts(heap, &mut known, closed);
    let mut walked = KeyTable::new();
    let mut i = 0;
    while i < closed.givens.len() {
        let g = &closed.givens[i];
        // the member of the own key has a fallback: the site of the instance is that of the root
        // of the node followed by the path of the instance
        let own = own_parts(heap, g);
        let mut whole = path_segments(heap, closed.contexts[g.node].base);
        let mut j = 0;
        while j < own.len() {
            whole.push(own[j]);
            j += 1;
        }
        let key = path_of_prefix(heap, &whole, whole.len());
        if key_of_fallback(ctx, heap, key) {
            let e = known.end_node();
            known.chain_to(at[g.node], &own, e);
        }
        consults_rows(world, heap, &mut known, g, &mut walked, Ends::Fallback);
        i += 1;
    }
    let entries = &ctx.request.entries;
    let mut i = 0;
    while i < entries.len() {
        let k = entries[i].0;
        if first_entry_is(ctx, k, i) {
            let segs = path_segments(heap, k);
            if spelled.spells(&segs) {
                let e = known.end_node();
                known.chain_to(0, &segs, e);
            }
        }
        i += 1;
    }
    known.finish()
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
pub fn reach_graph(world: &mut World, heap: &mut Heap, closed: &Closed) -> KeyGraph {
    if closed.closure != Closure::Reaches {
        panic!("BUG: the reach is read from the closure Reaches");
    }
    let mut reach = GraphBuilder::new();
    let at = contexts(heap, &mut reach, closed);
    let mut walked = KeyTable::new();
    let mut i = 0;
    while i < closed.givens.len() {
        let g = &closed.givens[i];
        let e = reach.end_node();
        reach.chain_to(at[g.node], &own_parts(heap, g), e);
        consults_rows(world, heap, &mut reach, g, &mut walked, Ends::All);
        i += 1;
    }
    reach.finish()
}

#[cfg(test)]
pub(super) mod tests;
