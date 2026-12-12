//! The demand machine of the query (design B.3, G.4; Lean `Specification/Ir/QueryWorld.lean`
//! `Reaches`, `Pending`, and `Specification/Ir/Query.lean` `Must`).
//!
//! `close` follows `Reaches` or `Pending` from an entry place over canonical places (design A.7).
//! The places are grouped in contexts: node 0 holds the places with no root on the path of their
//! instance, whose keys are absolute; every other node is a region of one class entered at one
//! canonical place, and holds the places reached from it in the region, whose keys are relative to
//! the root (`world_rename`: what is reached from an entry of a region depends only on the entry,
//! not on the root of the class it is at). A read into a deeper region is an edge to the node of
//! its canonical place, labelled with the parts from the root of the node to the root of the
//! region. The global reads of `openReads` (`Globals`) are canonical places with edges that spell
//! the roots of their classes: each is met in node 0 when it has no root, else in a node of the
//! first root of its class, whose roots those edges spell from node 0. The keys of a `given` met in a node are the labels of every path of edges from node 0 to
//! the node, then the path of its instance below the root, then its label.
//!
//! `must` computes `Must` bottom up in the accepting world, over canonical places (`must_iff`:
//! a place of the regions must have what its renamed place must have), with an explicit stack.

use crate::eval::cells::{
    frame_binder, frame_instance, frame_positions, instance_argument, instance_definition,
    instance_of_value, instance_path, member_place, path_push, path_segments,
};
use crate::eval::context::Ctx;
use crate::eval::heap::{Cell, Heap, Seg};
use crate::eval::outcome::Place;
use crate::eval::query::astep::key_rows;
use crate::eval::query::canon::{has_zero, innermost_root, path_of, starts_with, zero_to_one};
use crate::eval::query::table::{IdSet, Rep};
use crate::eval::query::world::{body_op, Globals, Kind, World};
use crate::eval::table::KeyTable;
use crate::ir::program::{Branch, Node};

/// Which closure from an entry place: `Reaches` (every read, `MayRead'`, and the global reads of
/// `openReads`) or `Pending` (the entry and every place read only if it may be `present`,
/// `MayBePresent`: its record is `Top`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Closure {
    Reaches,
    Pending,
}

/// A context of places. Node 0: the places with no root on the path of their instance. Every other
/// node: the places of a region of one class, entered at one canonical place (design G.4).
pub struct Context {
    /// The canonical entry place (a world place id); `None` for node 0 and for the node of the
    /// first root of a class met in the global reads (`Globals`), whose roots its edges spell.
    pub entry: Option<usize>,
    /// The canonical root of the region (a path id); the empty path for node 0.
    pub base: usize,
    /// The number of parts of `base`.
    pub base_len: usize,
    /// The class of the root: the definition of its row and its rows. Node 0: the root definition
    /// and 0.
    pub definition: usize,
    pub rows: usize,
}

/// A region entered from a node: its root is the root of `from` (empty for node 0) followed by the
/// parts of `path`, which ends in a label and the position `0`.
#[derive(Clone, Copy)]
pub struct Edge {
    pub from: usize,
    pub path: usize,
    pub to: usize,
}

/// A `given` that no argument binds, met in a node.
#[derive(Clone, Copy)]
pub struct GivenAt {
    pub node: usize,
    /// The world place id (canonical) of the `given`.
    pub place: usize,
    /// The path of the instance of its frame below the root of its node (absolute in node 0).
    pub instance: usize,
    pub definition: usize,
    pub label: usize,
    /// The `given` has a fallback.
    pub fallback: bool,
    /// The request value supplied at its key (node 0 only: no key below a root is supplied).
    pub supplied: Option<usize>,
    /// A request of the world may yet supply it (`World.Supplies`).
    pub open: bool,
}

/// The closure from an entry place over canonical places.
pub struct Closed {
    pub closure: Closure,
    pub contexts: Vec<Context>,
    pub edges: Vec<Edge>,
    pub givens: Vec<GivenAt>,
    /// Per node, the canonical place ids met in it, in the order first met.
    pub places: Vec<IdSet>,
}

/// The parts of the path of the instance of the frame of a place.
fn place_segments(heap: &Heap, p: Place) -> Vec<Seg> {
    path_segments(heap, instance_path(heap, frame_instance(heap, p.frame)))
}

#[cfg(test)]
thread_local! {
    static ROUTE_SEEN: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

#[cfg(test)]
thread_local! {
    static GIVEN_REL_SEEN: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

/// The cells that the key below the root of the node of a `given` added to the heap in
/// `visit_given` on the thread, and the visits of a `given` that no argument binds (tests), and
/// reset.
#[cfg(test)]
pub(crate) fn take_given_rel_seen() -> (usize, usize) {
    GIVEN_REL_SEEN.with(|r| r.replace((0, 0)))
}

/// The cells that the paths of the edges of `route` added to the heap on the thread, and the most
/// roots such a path held (tests), and reset.
#[cfg(test)]
pub(crate) fn take_route_seen() -> (usize, usize) {
    ROUTE_SEEN.with(|r| r.replace((0, 0)))
}

/// The roots of a key that end after `from` parts and at most `to` parts (tests).
#[cfg(test)]
fn roots_between(segs: &[Seg], from: usize, to: usize) -> usize {
    let mut n = 0;
    let mut i = from;
    while i + 1 < to {
        if matches!(segs[i], Seg::Label(_)) && matches!(segs[i + 1], Seg::Position(0)) {
            n += 1;
        }
        i += 1;
    }
    n
}

/// The canonical id of a place, once its record is computed.
fn canonical_of(world: &mut World, heap: &mut Heap, p: Place) -> usize {
    world.ensure(heap, p);
    let id = world.id(p);
    match world.canonical(id) {
        Some(c) => c,
        None => panic!("BUG: a place ensured has its canonical place"),
    }
}

/// The work of `close`: the closure being built, the index of the nodes by entry, of the edges, and
/// the places to visit.
struct Machine {
    out: Closed,
    /// (canonical entry, 0, 0) to its node.
    nodes: KeyTable,
    /// (from, path, to) of the edges made.
    edge_index: KeyTable,
    /// (first root, 0, 0) of a class met in the global reads to its node.
    classes: KeyTable,
    /// (node, canonical place) to visit.
    work: Vec<(usize, usize)>,
}

impl Machine {
    /// A place met in a node: kept, and visited once.
    fn meet(&mut self, node: usize, c: usize) {
        if self.out.places[node].insert(c) {
            self.work.push((node, c));
        }
    }

    /// The node of a region entered at a canonical place.
    fn node_of(&mut self, world: &mut World, heap: &mut Heap, c: usize) -> usize {
        if let Some(n) = self.nodes.get((c, 0, 0)) {
            return n;
        }
        let p = world.table.place(c);
        let segs = place_segments(heap, p);
        let len = innermost_root(&segs);
        if len == 0 {
            panic!("BUG: the entry of a region is below a root");
        }
        let base = path_of(heap, &segs[..len]);
        let one = zero_to_one(heap, base);
        let definition = match world.ctx.site(heap, one) {
            Some(d) => d,
            None => panic!("BUG: a root is the row of a list at a site (IsRoot)"),
        };
        let n = self.out.contexts.len();
        self.out.contexts.push(Context {
            entry: Some(c),
            base,
            base_len: len,
            definition,
            rows: key_rows(heap, base),
        });
        self.out.places.push(IdSet::new());
        self.nodes.insert((c, 0, 0), n);
        n
    }

    /// A place read from a place of a node (or, for a global read, from node 0): in the node when
    /// the innermost root of its path is the root of the node, else in the region it enters.
    fn route(&mut self, world: &mut World, heap: &mut Heap, node: usize, q: Place) {
        let base_len = self.out.contexts[node].base_len;
        let segs = place_segments(heap, q);
        if node != 0 {
            let base = path_segments(heap, self.out.contexts[node].base);
            if !starts_with(&base, &segs) {
                panic!("BUG: a place of a region reads only below its root, besides global reads");
            }
        }
        let len = innermost_root(&segs);
        let c = canonical_of(world, heap, q);
        if len < base_len {
            panic!("BUG: a place read below the root of a node has that root");
        }
        if len == base_len {
            if c != world.id(q) {
                panic!("BUG: a place below the canonical root of its node is canonical");
            }
            self.meet(node, c);
        } else {
            #[cfg(test)]
            let before = heap.cells.len();
            let path = path_of(heap, &segs[base_len..len]);
            #[cfg(test)]
            ROUTE_SEEN.with(|r| {
                let (cells, deep) = r.get();
                let roots = roots_between(&segs, base_len, len);
                r.set((cells + heap.cells.len() - before, deep.max(roots)));
            });
            let to = self.node_of(world, heap, c);
            if self
                .edge_index
                .insert((node, path, to), self.out.edges.len())
            {
                self.out.edges.push(Edge {
                    from: node,
                    path,
                    to,
                });
            }
            self.meet(to, c);
        }
    }

    /// Whether the closure follows a read of a place.
    fn follows(&self, world: &mut World, heap: &mut Heap, q: Place) -> bool {
        match self.out.closure {
            Closure::Reaches => true,
            Closure::Pending => world.record(heap, q).rep.is_top(),
        }
    }

    /// The node of the first root of a class met in the global reads (node 0 for the empty path).
    fn class_node(&mut self, world: &mut World, heap: &mut Heap, root: usize) -> usize {
        if root == 0 {
            return 0;
        }
        if let Some(n) = self.classes.get((root, 0, 0)) {
            return n;
        }
        let base_len = path_segments(heap, root).len();
        let one = zero_to_one(heap, root);
        let definition = match world.ctx.site(heap, one) {
            Some(d) => d,
            None => panic!("BUG: a root is the row of a list at a site (IsRoot)"),
        };
        let n = self.out.contexts.len();
        self.out.contexts.push(Context {
            entry: None,
            base: root,
            base_len,
            definition,
            rows: key_rows(heap, root),
        });
        self.out.places.push(IdSet::new());
        self.classes.insert((root, 0, 0), n);
        n
    }

    /// The global reads of a member (`Globals`): each place followed, in the node of the first
    /// root of its region (node 0 when it has none), and the edges that spell the roots of those
    /// nodes.
    fn globals(&mut self, world: &mut World, heap: &mut Heap, g: &Globals) {
        let mut met: Vec<(usize, usize)> = Vec::new();
        let mut needed: Vec<usize> = Vec::new();
        let mut i = 0;
        while i < g.places.items.len() {
            let c = g.places.items[i];
            let q = world.table.place(c);
            if self.follows(world, heap, q) {
                let segs = place_segments(heap, q);
                let root = path_of(heap, &segs[..innermost_root(&segs)]);
                met.push((root, c));
                if root != 0 && !needed.contains(&root) {
                    needed.push(root);
                }
            }
            i += 1;
        }
        // the first roots that the roots of those nodes are spelled from
        let mut k = 0;
        while k < needed.len() {
            let mut e = 0;
            while e < g.edges.len() {
                let (from, _, to) = g.edges[e];
                if to == needed[k] && from != 0 && !needed.contains(&from) {
                    needed.push(from);
                }
                e += 1;
            }
            k += 1;
        }
        let mut e = 0;
        while e < g.edges.len() {
            let (from, path, to) = g.edges[e];
            if needed.contains(&to) {
                self.class_edge(world, heap, from, path, to);
            }
            e += 1;
        }
        let mut i = 0;
        while i < met.len() {
            let n = self.class_node(world, heap, met[i].0);
            self.meet(n, met[i].1);
            i += 1;
        }
    }

    /// The edge of the first roots `from` and `to` of two classes, between their nodes, once.
    fn class_edge(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        from: usize,
        path: usize,
        to: usize,
    ) {
        let f = self.class_node(world, heap, from);
        let t = self.class_node(world, heap, to);
        if self.edge_index.insert((f, path, t), self.out.edges.len()) {
            self.out.edges.push(Edge {
                from: f,
                path,
                to: t,
            });
        }
    }

    /// The `given` of a canonical place of a node, when no argument binds it.
    fn visit_given(&mut self, world: &mut World, heap: &mut Heap, node: usize, c: usize, p: Place) {
        let ctx = world.ctx;
        if let Node::Given(l, fb) = &ctx.program.exprs.nodes[p.expr] {
            let instance = frame_instance(heap, p.frame);
            if instance_argument(heap, instance, *l).is_none() {
                let segs = place_segments(heap, p);
                let base_len = self.out.contexts[node].base_len;
                #[cfg(test)]
                let before = heap.cells.len();
                let rel = path_of(heap, &segs[base_len..]);
                #[cfg(test)]
                GIVEN_REL_SEEN.with(|r| {
                    let (cells, visits) = r.get();
                    r.set((cells + heap.cells.len() - before, visits + 1));
                });
                if has_zero(heap, rel) {
                    panic!("BUG: below the root of its node a place has no root");
                }
                let supplied = if node == 0 {
                    let key = path_push(heap, rel, Seg::Label(*l));
                    ctx.request.lookup(key)
                } else {
                    None
                };
                let open = world.supplies(heap, p.frame, *l);
                self.out.givens.push(GivenAt {
                    node,
                    place: c,
                    instance: rel,
                    definition: instance_definition(heap, instance),
                    label: *l,
                    fallback: fb.is_some(),
                    supplied,
                    open,
                });
            }
        }
    }

    /// Visit a canonical place of a node: its `given`, its reads and its global reads.
    fn visit(&mut self, world: &mut World, heap: &mut Heap, node: usize, c: usize) {
        let p = world.table.place(c);
        let r = world.record(heap, p);
        let ctx = world.ctx;
        self.visit_given(world, heap, node, c, p);
        let mut i = 0;
        while i < r.reads.items.len() {
            let q = world.table.place(r.reads.items[i]);
            if self.follows(world, heap, q) {
                self.route(world, heap, node, q);
            }
            i += 1;
        }
        if r.global {
            let (d, l) = match &ctx.program.exprs.nodes[p.expr] {
                Node::Given(l, _) => (instance_definition(heap, frame_instance(heap, p.frame)), *l),
                _ => panic!("BUG: a place with global reads is a given"),
            };
            let g = world.global_reads(heap, d, l);
            self.globals(world, heap, &g);
        }
    }
}

/// The closure from an entry has the entry: every entry for `Reaches`, an entry that may be
/// `present` for `Pending`.
fn starts(world: &mut World, heap: &mut Heap, entry: Place, closure: Closure) -> bool {
    match closure {
        Closure::Reaches => true,
        Closure::Pending => world.record(heap, entry).rep.is_top(),
    }
}

/// `Pending` or `Reaches` of the world from an entry place, over canonical places. For `Pending`,
/// an entry that may not be `present` gives no place.
pub fn close(world: &mut World, heap: &mut Heap, entry: Place, closure: Closure) -> Closed {
    let root = world.ctx.program.root;
    let mut contexts = Vec::new();
    let mut places = Vec::new();
    contexts.push(Context {
        entry: None,
        base: 0,
        base_len: 0,
        definition: root,
        rows: 0,
    });
    places.push(IdSet::new());
    let mut m = Machine {
        out: Closed {
            closure,
            contexts,
            edges: Vec::new(),
            givens: Vec::new(),
            places,
        },
        nodes: KeyTable::new(),
        edge_index: KeyTable::new(),
        classes: KeyTable::new(),
        work: Vec::new(),
    };
    if starts(world, heap, entry, closure) {
        m.route(world, heap, 0, entry);
    }
    while !m.work.is_empty() {
        let n = m.work.len();
        let (node, c) = m.work[n - 1];
        m.work.resize(n - 1, (0, 0));
        m.visit(world, heap, node, c);
    }
    m.out
}

// -------------------------------------------------------------------------------------------
// Must

/// The ids of `x` that `y` holds, in the order of `x`.
fn meet(x: &IdSet, y: &IdSet) -> IdSet {
    let mut s = IdSet::new();
    let mut i = 0;
    while i < x.items.len() {
        if y.contains(x.items[i]) {
            s.insert(x.items[i]);
        }
        i += 1;
    }
    s
}

/// What `must` gives: every key, or a finite list of keys (path ids with no position 0), in the
/// order first met.
pub enum MustKeys {
    All,
    Keys(Vec<usize>),
}

/// A set of keys: every key, or finitely many.
enum KeySet {
    All,
    Keys(IdSet),
}

impl KeySet {
    fn none() -> KeySet {
        KeySet::Keys(IdSet::new())
    }

    fn copy(&self) -> KeySet {
        match self {
            KeySet::All => KeySet::All,
            KeySet::Keys(s) => KeySet::Keys(s.copy()),
        }
    }

    fn union(a: &KeySet, b: &KeySet) -> KeySet {
        match (a, b) {
            (KeySet::Keys(x), KeySet::Keys(y)) => KeySet::Keys(IdSet::union(x, y)),
            _ => KeySet::All,
        }
    }

    fn inter(a: &KeySet, b: &KeySet) -> KeySet {
        match (a, b) {
            (KeySet::All, _) => b.copy(),
            (_, KeySet::All) => a.copy(),
            (KeySet::Keys(x), KeySet::Keys(y)) => KeySet::Keys(meet(x, y)),
        }
    }
}

/// The parts of an expression that its outcome needs a value of (Lean `Expr.strictParts`).
pub fn strict_parts(node: &Node) -> Vec<usize> {
    match node {
        Node::Prim(_, es) => es.to_vec(),
        Node::Range(a, b) | Node::Member(a, b) | Node::Append(a, b) | Node::Top(a, b) => {
            let mut out = Vec::new();
            out.extend_from_slice(&[*a, *b]);
            out
        }
        Node::Lower(x)
        | Node::Upper(x)
        | Node::First(x)
        | Node::Last(x)
        | Node::Unique(x)
        | Node::Index(x) => {
            let mut out = Vec::new();
            out.extend_from_slice(&[*x]);
            out
        }
        Node::Lookup(t, ks) => {
            let mut out = Vec::new();
            out.extend_from_slice(&[*t]);
            out.extend_from_slice(ks);
            out
        }
        Node::Unit(fs) => {
            let mut out = Vec::new();
            let mut i = 0;
            while i < fs.len() {
                out.push(fs[i].instance);
                i += 1;
            }
            out
        }
        _ => match body_op(node) {
            Some((l, _)) => {
                let mut out = Vec::new();
                out.extend_from_slice(&[l]);
                out
            }
            None => Vec::new(),
        },
    }
}

/// The instances a place may be (`Ctx.MayInst`): the instance values of its record.
fn insts_of(heap: &Heap, rep: &Rep) -> Vec<usize> {
    let mut out = Vec::new();
    if let Rep::Top(p) | Rep::Plain(_, p) = rep {
        let mut i = 0;
        while i < p.insts.items.len() {
            match instance_of_value(heap, p.insts.items[i]) {
                Some(j) => out.push(j),
                None => panic!("BUG: the instances of a set are instance values"),
            }
            i += 1;
        }
    }
    out
}

/// The place of a pending thunk.
fn pending_place(heap: &Heap, t: usize) -> Option<Place> {
    match heap.cells[t] {
        Cell::Pending(e, f) => Some(Place { frame: f, expr: e }),
        Cell::Ready(_) => None,
        _ => panic!("BUG: a thunk id is a ready or a pending thunk"),
    }
}

/// The keys each canonical place must have, once computed.
struct Musts {
    /// (canonical place, 0, 0) to its set in `sets`.
    index: KeyTable,
    sets: Vec<KeySet>,
    /// Per canonical place id: its set is under way (it is on the stack of `must` and was
    /// computed at least once).
    waiting: Vec<bool>,
}

impl Musts {
    /// The set of the member `l` of an instance, which `member_lacks` made sure of; every key when
    /// the instance has no such member, which leaves an intersection as it is.
    fn member_set(&self, world: &mut World, heap: &mut Heap, j: usize, l: usize) -> KeySet {
        let ctx: Ctx = world.ctx;
        let e = match ctx.member(instance_definition(heap, j), l) {
            Some(m) => m.expr,
            None => return KeySet::All,
        };
        let q = member_place(heap, j, l, e);
        match self.get(world, heap, q) {
            Ok(s) => s,
            Err(_) => panic!("BUG: every member place has its set once none lacks one"),
        }
    }

    /// The canonical place of the member `l` of an instance, when it has one whose set is not
    /// computed yet.
    fn member_lacks(
        &self,
        world: &mut World,
        heap: &mut Heap,
        j: usize,
        l: usize,
    ) -> Option<Place> {
        let ctx: Ctx = world.ctx;
        let e = match ctx.member(instance_definition(heap, j), l) {
            Some(m) => m.expr,
            None => return None,
        };
        let q = member_place(heap, j, l, e);
        let c = canonical_of(world, heap, q);
        if self.index.get((c, 0, 0)).is_some() {
            None
        } else {
            Some(world.table.place(c))
        }
    }

    /// Mark the set of a canonical place id as under way.
    fn wait(&mut self, id: usize) {
        while self.waiting.len() <= id {
            self.waiting.push(false);
        }
        self.waiting[id] = true;
    }

    /// The set of a place, when computed; else its canonical place, to compute first.
    fn get(&self, world: &mut World, heap: &mut Heap, q: Place) -> Result<KeySet, Place> {
        let c = canonical_of(world, heap, q);
        match self.index.get((c, 0, 0)) {
            Some(k) => Ok(self.sets[k].copy()),
            None => Err(world.table.place(c)),
        }
    }

    /// `Must` of a canonical place from the sets of the places its rules need (every rule of
    /// `Must`, joined): the rule of its form, and `strict`.
    /// `Err(q)` when the set of a place `q` is not computed yet; then `wanted` gets the other
    /// places without a set that the rule needs whatever their sets are, in order.
    fn compute(
        &self,
        world: &mut World,
        heap: &mut Heap,
        p: Place,
        wanted: &mut Vec<Place>,
    ) -> Result<KeySet, Place> {
        let ctx: Ctx = world.ctx;
        let own = self.form_set(world, heap, p, wanted)?;
        let parts = strict_parts(&ctx.program.exprs.nodes[p.expr]);
        let strict = self.union_of(world, heap, p.frame, &parts)?;
        Ok(KeySet::union(&own, &strict))
    }

    /// The set by the rule of the form of a place: `given`, `bound`, `name`, `binder`, `and`, `or`,
    /// `choose`, `operand` and `member`, `violate`.
    fn form_set(
        &self,
        world: &mut World,
        heap: &mut Heap,
        p: Place,
        wanted: &mut Vec<Place>,
    ) -> Result<KeySet, Place> {
        let ctx: Ctx = world.ctx;
        let instance = frame_instance(heap, p.frame);
        match &ctx.program.exprs.nodes[p.expr] {
            Node::Given(l, fb) => match instance_argument(heap, instance, *l) {
                // bound
                Some(t) => match pending_place(heap, t) {
                    Some(q) => self.get(world, heap, q),
                    None => Ok(KeySet::none()),
                },
                // given
                None => {
                    let path = instance_path(heap, instance);
                    if fb.is_none() && !has_zero(heap, path) {
                        let mut s = IdSet::new();
                        s.insert(path_push(heap, path, Seg::Label(*l)));
                        Ok(KeySet::Keys(s))
                    } else {
                        Ok(KeySet::none())
                    }
                }
            },
            Node::Name(l) => match ctx.member(instance_definition(heap, instance), *l) {
                Some(m) => {
                    let q = member_place(heap, instance, *l, m.expr);
                    self.get(world, heap, q)
                }
                None => Ok(KeySet::none()),
            },
            Node::Binder(i) => {
                let positions = frame_positions(heap, p.frame);
                match frame_binder(heap, p.frame, *i) {
                    Some(t) if *i < positions.len() && positions[*i] != 0 => {
                        match pending_place(heap, t) {
                            Some(q) => self.get(world, heap, q),
                            None => Ok(KeySet::none()),
                        }
                    }
                    _ => Ok(KeySet::none()),
                }
            }
            Node::And(es) | Node::Or(es) => {
                if es.is_empty() {
                    Ok(KeySet::none())
                } else {
                    self.inter_of(world, heap, p.frame, es)
                }
            }
            Node::Choose(d, bs, _) => self.choose_set(world, heap, p.frame, *d, bs),
            Node::Project(e, l, _, _) => self.project_set(world, heap, p.frame, *e, *l, wanted),
            Node::Violate(_, _, _) => Ok(KeySet::All),
            _ => Ok(KeySet::none()),
        }
    }

    /// The union of the sets of the places of some expressions in a frame.
    fn union_of(
        &self,
        world: &mut World,
        heap: &mut Heap,
        frame: usize,
        es: &[usize],
    ) -> Result<KeySet, Place> {
        let mut acc = KeySet::none();
        let mut need = None;
        let mut i = 0;
        while need.is_none() && i < es.len() {
            let q = Place { frame, expr: es[i] };
            match self.get(world, heap, q) {
                Ok(s) => acc = KeySet::union(&acc, &s),
                Err(x) => need = Some(x),
            }
            i += 1;
        }
        match need {
            Some(x) => Err(x),
            None => Ok(acc),
        }
    }

    /// The intersection of the sets of the places of some expressions in a frame (every key for
    /// none).
    fn inter_of(
        &self,
        world: &mut World,
        heap: &mut Heap,
        frame: usize,
        es: &[usize],
    ) -> Result<KeySet, Place> {
        let mut all = KeySet::All;
        let mut need = None;
        let mut i = 0;
        while need.is_none() && i < es.len() {
            let q = Place { frame, expr: es[i] };
            match self.get(world, heap, q) {
                Ok(s) => all = KeySet::inter(&all, &s),
                Err(x) => need = Some(x),
            }
            i += 1;
        }
        match need {
            Some(x) => Err(x),
            None => Ok(all),
        }
    }

    /// `MustChoose` over the branches as read, the last first: from the default, each branch adds
    /// what its condition must have, or what its body and the rest must have.
    fn choose_set(
        &self,
        world: &mut World,
        heap: &mut Heap,
        frame: usize,
        d: usize,
        bs: &[Branch],
    ) -> Result<KeySet, Place> {
        let mut v = self.get(world, heap, Place { frame, expr: d })?;
        let mut need = None;
        let mut i = 0;
        while need.is_none() && i < bs.len() {
            match self.branch_set(world, heap, frame, &bs[i], &v) {
                Ok(s) => v = s,
                Err(x) => need = Some(x),
            }
            i += 1;
        }
        match need {
            Some(x) => Err(x),
            None => Ok(v),
        }
    }

    /// One branch of `MustChoose` on the set `rest` of the branches after it: its condition, or
    /// both its body and the rest.
    fn branch_set(
        &self,
        world: &mut World,
        heap: &mut Heap,
        frame: usize,
        b: &Branch,
        rest: &KeySet,
    ) -> Result<KeySet, Place> {
        let cond = self.get(
            world,
            heap,
            Place {
                frame,
                expr: b.condition,
            },
        )?;
        let body = self.get(
            world,
            heap,
            Place {
                frame,
                expr: b.value,
            },
        )?;
        Ok(KeySet::union(&cond, &KeySet::inter(&body, rest)))
    }

    /// `operand` and `member` of a projection: what the operand must have, and what the member
    /// must have in every instance the operand may be. Every member place is needed whatever the
    /// sets of the others are, so when some have no set yet, the first is the error and the others
    /// go to `wanted`.
    fn project_set(
        &self,
        world: &mut World,
        heap: &mut Heap,
        frame: usize,
        e: usize,
        l: usize,
        wanted: &mut Vec<Place>,
    ) -> Result<KeySet, Place> {
        let op = Place { frame, expr: e };
        let operand = self.get(world, heap, op)?;
        let orec = world.record(heap, op);
        let js = insts_of(heap, &orec.rep);
        let mut missing: Vec<Place> = Vec::new();
        let mut k = 0;
        while k < js.len() {
            let lacking = self.member_lacks(world, heap, js[k], l);
            if let Some(c) = lacking {
                missing.push(c);
            }
            k += 1;
        }
        if !missing.is_empty() {
            let mut j = 1;
            while j < missing.len() {
                wanted.push(missing[j]);
                j += 1;
            }
            return Err(missing[0]);
        }
        let mut all = KeySet::All;
        let mut k = 0;
        while k < js.len() {
            let s = self.member_set(world, heap, js[k], l);
            all = KeySet::inter(&all, &s);
            k += 1;
        }
        Ok(KeySet::union(&operand, &all))
    }
}

/// Put the places that a place under way needs on the stack of `must`: `q` on top, then the others
/// in order. A place on the stack whose set is not under way is put on top again, to be computed
/// first.
fn push_needs(
    waiting: &[bool],
    world: &mut World,
    q: Place,
    more: &[Place],
    stack: &mut Vec<usize>,
) {
    let mut k = more.len() + 1;
    while k > 0 {
        k -= 1;
        let x = if k == 0 { q } else { more[k - 1] };
        let xc = world.id(x);
        if xc < waiting.len() && waiting[xc] {
            panic!(
                "BUG: the places of must are decided in the order μ, but ({}, {}) needs itself",
                x.frame, x.expr
            );
        }
        stack.push(xc);
    }
}

/// `Must c A L π` (`Specification/Ir/Query.lean`) in the accepting world: every key, or the keys
/// without which the place never has a value. Bottom up: a place's set is computed after the sets
/// of the places its rules need, which are lower in `μ`; meeting a place on the stack is a bug.
pub fn must(world: &mut World, heap: &mut Heap, place: Place) -> MustKeys {
    if world.kind != Kind::Accepting {
        panic!("BUG: must is computed in the accepting world");
    }
    let mut ms = Musts {
        index: KeyTable::new(),
        sets: Vec::new(),
        waiting: Vec::new(),
    };
    let c0 = canonical_of(world, heap, place);
    let mut stack = Vec::new();
    stack.push(c0);
    while !stack.is_empty() {
        let n = stack.len();
        let top = stack[n - 1];
        if ms.index.get((top, 0, 0)).is_some() {
            // put on the stack twice: computed already
            stack.resize(n - 1, 0);
        } else {
            ms.wait(top);
            let p = world.table.place(top);
            let mut more = Vec::new();
            let r = ms.compute(world, heap, p, &mut more);
            match r {
                Ok(s) => {
                    ms.index.insert((top, 0, 0), ms.sets.len());
                    ms.sets.push(s);
                    ms.waiting[top] = false;
                    stack.resize(n - 1, 0);
                }
                Err(q) => {
                    push_needs(&ms.waiting, world, q, &more, &mut stack);
                }
            }
        }
    }
    match ms.get(world, heap, place) {
        Ok(KeySet::All) => MustKeys::All,
        Ok(KeySet::Keys(s)) => MustKeys::Keys(s.items),
        Err(_) => panic!("BUG: the set of the place is computed"),
    }
}

#[cfg(test)]
pub(super) mod tests;
