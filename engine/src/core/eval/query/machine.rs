//! What an answer may still read (Lean `Specification/Ir/QueryWorld.lean` `Reaches`, `Pending`), and
//! the keys it must have (`Specification/Ir/Query.lean` `RequiredByForm`).
//!
//! `close` follows `Reaches` or `Pending` from an entry place.
//!
//! `required` computes `RequiredByForm` bottom up in the accepting world, with an explicit stack. Below a possible
//! row (`astep::row_path`) no key is one that every request must give, so there a place must have every
//! key, when nothing gives it a value (`CanValue` does not hold), or none. A place there may need
//! itself, as a row of its own definition is the same instance. Every request has finitely many rows,
//! so a place that only ever reads itself one row deeper has no value: each place there is first taken
//! to have none, and the sets are computed again until that stands (`required`). The other places are
//! decided in the order `μ`.

use crate::eval::cells::{
    frame_binder, frame_instance, instance_argument, instance_definition, instance_path,
    try_positions,
};
use crate::eval::context::Ctx;
use crate::eval::heap::{Cell, Heap, Seg};
use crate::eval::outcome::Place;
use crate::eval::paths::PathBuffer;
use crate::eval::query::astep::allocated;
use crate::eval::query::graph::{UnitBuffer, UnitSites};
use crate::eval::query::hnf::Pivot;
use crate::eval::query::table::{room, Halt, IdSet};
use crate::eval::query::world::{body_op, try_insts_of, Kind, RoundBuffer, World};
use crate::eval::reads::fill_places;
use crate::eval::steps::ApplicationBuffer;
use crate::eval::storage::{self, Stop};
use crate::eval::table::{IndexBuffer, KeyTable};
use crate::ir::program::{Branch, Node};
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;
use crate::plan::types::copied;
use crate::plan::typing::Slot;

/// Which closure from an entry place: `Reaches` (every read, `MayRead'`, and the global reads of
/// `openReads`) or `Pending` (the entry and every place read only if it may be `present`,
/// `MayBePresent`: its record is `Top`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Closure {
    Reaches,
    Pending,
}

/// A `given` met that no argument binds.
#[derive(Clone, Copy)]
pub struct GivenAt {
    /// The world place id of the `given`.
    pub place: usize,
    /// The path of the instance of its frame.
    pub instance: usize,
    pub definition: usize,
    pub label: usize,
    /// The `given` has a fallback.
    pub fallback: bool,
    /// The request value supplied at its key.
    pub supplied: Option<usize>,
    /// A request of the world may yet supply it (`World.Supplies`).
    pub open: bool,
}

/// The closure from an entry place.
pub struct Closed {
    pub closure: Closure,
    pub givens: Vec<GivenAt>,
    /// The ids of the places met, in the order first met.
    pub places: IdSet,
}

/// The work of `close`: the closure being built, the ways followed, and the places to visit.
struct Machine {
    out: Closed,
    /// (way, 0, 0) of the ways followed.
    followed: KeyTable,
    work: Vec<usize>,
}

/// One host handles ordinary reads, shared ways, and global unit discovery.
pub(super) trait ClosureBuffer:
    RoundBuffer
    + UnitSites
    + UnitBuffer
    + TableBuffer<Pivot>
    + Slot<IdSet>
    + Slot<(usize, usize, IdSet)>
    + Slot<GivenAt>
{
}

impl ClosureBuffer for Direct {}
impl<M: storage::Storage> ClosureBuffer for M {}

impl Machine {
    #[cfg(test)]
    fn new(closure: Closure) -> Machine {
        copied(Self::try_new(closure, &mut Direct))
    }

    fn try_new<M: IndexBuffer>(closure: Closure, host: &mut M) -> Result<Machine, Stop> {
        let places = IdSet::try_new(host)?;
        let followed = host.index()?;
        Ok(Machine {
            out: Closed {
                closure,
                givens: Vec::new(),
                places,
            },
            followed,
            work: Vec::new(),
        })
    }

    fn finish<M: ClosureBuffer>(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        host: &mut M,
    ) -> Result<(), Stop> {
        while !self.work.is_empty() {
            let n = self.work.len();
            let id = self.work[n - 1];
            self.work.resize(n - 1, 0);
            self.visit(world, heap, id, host)?;
        }
        Ok(())
    }

    /// Use the same receivers for viability and the subsequent traversal.
    /// A singleton choice admits only the reads of viable arms. No key sets
    /// are collected during this pass.
    fn try_select<M: RequiredBuffer>(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        id: usize,
        host: &mut M,
    ) -> Result<Requireds, Stop> {
        let entry = world.table.place(id);
        let ctx = world.ctx;
        let (sets, root) = try_solve(world, heap, entry, false, host)?;
        if sets.viable(root) {
            match &ctx.program.exprs.nodes[entry.expr] {
                Node::Choose(_, branches, _) if branches.len() == 1 => {
                    let reads = world.try_reads_of(id, host)?;
                    let mut i = 0;
                    while i < reads.items.len() {
                        if sets.viable(reads.items[i]) {
                            self.try_meet(world, heap, reads.items[i], host)?;
                        }
                        i += 1;
                    }
                }
                _ => {
                    self.out.places.try_insert(id, host)?;
                    host.store(&mut self.work, id)?;
                }
            }
        }
        Ok(sets)
    }

    /// A place met that the closure follows: kept, and visited once.
    fn try_meet<M: RoundBuffer>(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        id: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        if self.try_follows(world, heap, id, host)? && self.out.places.try_insert(id, host)? {
            host.store(&mut self.work, id)?;
        }
        Ok(())
    }

    /// Whether the closure follows a read of a place.
    fn try_follows<M: RoundBuffer>(
        &self,
        world: &mut World,
        heap: &mut Heap,
        id: usize,
        host: &mut M,
    ) -> Result<bool, Stop> {
        match self.out.closure {
            Closure::Reaches => Ok(true),
            Closure::Pending => {
                let q = world.table.place(id);
                world.changes(heap, q, host)
            }
        }
    }

    /// The `given` of a place, when no argument binds it.
    fn try_visit_given<M: PathBuffer + ApplicationBuffer + Slot<GivenAt>>(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        id: usize,
        p: Place,
        host: &mut M,
    ) -> Result<(), Stop> {
        let ctx = world.ctx;
        if let Node::Given(l, fb) = &ctx.program.exprs.nodes[p.expr] {
            let instance = frame_instance(heap, p.frame);
            if instance_argument(heap, instance, *l).is_none() {
                let path = instance_path(heap, instance);
                let key = host.extend(heap, path, Seg::Label(*l))?;
                let open = world.try_supplies(heap, p.frame, *l, host)?;
                host.store(
                    &mut self.out.givens,
                    GivenAt {
                        place: id,
                        instance: path,
                        definition: instance_definition(heap, instance),
                        label: *l,
                        fallback: fb.is_some(),
                        supplied: ctx.request.lookup(key),
                        open,
                    },
                )?;
            }
        }
        Ok(())
    }

    /// The places read from a place, those that the closure follows.
    fn try_visit_reads<M: RoundBuffer>(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        reads: &IdSet,
        host: &mut M,
    ) -> Result<(), Stop> {
        let mut i = 0;
        while i < reads.items.len() {
            self.try_meet(world, heap, reads.items[i], host)?;
            i += 1;
        }
        Ok(())
    }

    /// The places read on the ways from a place. Each way is followed once: what it reads does not
    /// depend on the place that has it.
    fn try_visit_ways<M: RoundBuffer>(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        ways: &IdSet,
        host: &mut M,
    ) -> Result<(), Stop> {
        let mut stack = Vec::new();
        self.try_push_ways(ways, &mut stack, host)?;
        while !stack.is_empty() {
            self.way_step(world, heap, &mut stack, host)?;
        }
        Ok(())
    }

    /// Follow the way on top of the stack: its own places met, the ways before it on the stack.
    fn way_step<M: RoundBuffer>(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        stack: &mut Vec<usize>,
        host: &mut M,
    ) -> Result<(), Stop> {
        let n = stack.len();
        let k = stack[n - 1];
        stack.resize(n - 1, 0);
        let own = world.ways.way(k).own.try_copy(host)?;
        self.try_visit_reads(world, heap, &own, host)?;
        self.try_push_ways(&world.ways.way(k).before, stack, host)
    }

    /// The ways of a set that are not followed yet, on a stack.
    fn try_push_ways<M: IndexBuffer>(
        &mut self,
        ways: &IdSet,
        stack: &mut Vec<usize>,
        host: &mut M,
    ) -> Result<(), Stop> {
        let mut i = 0;
        while i < ways.items.len() {
            let k = ways.items[i];
            if host.remember(&mut self.followed, (k, 0, 0), 0)? {
                host.store(stack, k)?;
            }
            i += 1;
        }
        Ok(())
    }

    /// Visit a place: its `given`, its reads and its global reads.
    fn visit<M: ClosureBuffer>(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        id: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        let p = world.table.place(id);
        let (reads, ways, global) = world.try_dependencies(heap, p, host)?;
        storage::room(heap.cells.len())?;
        let ctx = world.ctx;
        self.try_visit_given(world, heap, id, p, host)?;
        self.try_visit_reads(world, heap, &reads, host)?;
        self.try_visit_ways(world, heap, &ways, host)?;
        if global {
            let (d, l) = match &ctx.program.exprs.nodes[p.expr] {
                Node::Given(l, _) => (instance_definition(heap, frame_instance(heap, p.frame)), *l),
                _ => panic!("BUG: a place with global reads is a given"),
            };
            let g = world.try_global_reads(heap, d, l, host)?;
            self.try_visit_reads(world, heap, &g, host)?;
        }
        Ok(())
    }
}

/// `Pending` or `Reaches` of the world of the requests that widen the request, from an entry place.
/// For `Pending`, an entry that may not be `present` gives no place.
pub fn close(
    world: &mut World,
    heap: &mut Heap,
    entry: Place,
    closure: Closure,
) -> Result<Closed, Stop> {
    try_close(world, heap, entry, closure, &mut Direct)
}

pub(super) fn try_close<M: ClosureBuffer>(
    world: &mut World,
    heap: &mut Heap,
    entry: Place,
    closure: Closure,
    host: &mut M,
) -> Result<Closed, Stop> {
    if world.kind != Kind::Widening {
        panic!("BUG: a closure is of the world of the requests that widen the request");
    }
    let mut m = Machine::try_new(closure, host)?;
    let first = world.try_id(entry, host)?;
    m.try_meet(world, heap, first, host)?;
    m.finish(world, heap, host)?;
    Ok(m.out)
}

/// Select pending sources before traversing the closure. A probe still
/// needs the full pending closure of its operand, even when that operand
/// can only establish a failure (Specification/Ir/ViableDemand).
pub(in super::super) fn viable_pending(
    world: &mut World,
    heap: &mut Heap,
    entry: Place,
) -> Result<(Closed, Option<Requireds>), Stop> {
    try_viable_pending(world, heap, entry, &mut Direct)
}

pub(super) fn try_viable_pending<M: ClosureBuffer + RequiredBuffer>(
    world: &mut World,
    heap: &mut Heap,
    entry: Place,
    host: &mut M,
) -> Result<(Closed, Option<Requireds>), Stop> {
    let mut m = Machine::try_new(Closure::Pending, host)?;
    let id = world.try_id(entry, host)?;
    if m.try_follows(world, heap, id, host)? {
        let sets = m.try_select(world, heap, id, host)?;
        m.finish(world, heap, host)?;
        Ok((m.out, Some(sets)))
    } else {
        Ok((m.out, None))
    }
}

// -------------------------------------------------------------------------------------------
// The required keys

/// The ids of `x` that `y` holds, in the order of `x`.
fn try_meet<M: IndexBuffer>(x: &IdSet, y: &IdSet, host: &mut M) -> Result<IdSet, Stop> {
    let mut s = IdSet::try_new(host)?;
    let mut i = 0;
    loop {
        if i >= x.items.len() {
            return Ok(s);
        }
        let id = x.items[i];
        if y.contains(id) {
            s.try_insert(id, host)?;
        }
        i += 1;
    }
}

/// What `required` gives: every key, or a finite list of keys (path ids with no position 0). The
/// solver lists them in the order first met; `eval::required` and `query::try_required` give them in
/// ascending order (`order::in_order`).
pub enum RequiredKeys {
    All,
    Keys(Vec<usize>),
}

/// A set of keys: every key, or finitely many.
pub(super) enum KeySet {
    All,
    Keys(IdSet),
}

pub(super) trait RequiredBuffer: RoundBuffer + Slot<KeySet> {}
impl RequiredBuffer for Direct {}
impl<M: storage::Storage> RequiredBuffer for M {}

impl KeySet {
    fn try_none<M: IndexBuffer>(host: &mut M) -> Result<KeySet, Stop> {
        Ok(KeySet::Keys(IdSet::try_new(host)?))
    }

    pub(super) fn is_all(&self) -> bool {
        matches!(self, KeySet::All)
    }

    fn try_copy<M: IndexBuffer>(&self, host: &mut M) -> Result<KeySet, Stop> {
        match self {
            KeySet::All => Ok(KeySet::All),
            KeySet::Keys(s) => Ok(KeySet::Keys(s.try_copy(host)?)),
        }
    }

    fn try_union<M: IndexBuffer>(a: KeySet, b: KeySet, host: &mut M) -> Result<KeySet, Stop> {
        match (a, b) {
            (KeySet::Keys(mut x), KeySet::Keys(y)) => {
                // Both inputs are temporary. Keep the first nonempty prefix in place.
                if x.is_empty() {
                    return Ok(KeySet::Keys(y));
                }
                x.try_insert_all(&y, host)?;
                Ok(KeySet::Keys(x))
            }
            _ => Ok(KeySet::All),
        }
    }

    fn try_inter<M: IndexBuffer>(a: &KeySet, b: &KeySet, host: &mut M) -> Result<KeySet, Stop> {
        match (a, b) {
            (KeySet::All, _) => b.try_copy(host),
            (_, KeySet::All) => a.try_copy(host),
            (KeySet::Keys(x), KeySet::Keys(y)) => Ok(KeySet::Keys(try_meet(x, y, host)?)),
        }
    }
}

/// The parts of an expression that its outcome needs a value of (Lean `Expr.strictParts`).
pub fn strict_parts(node: &Node) -> Vec<usize> {
    copied(try_strict_parts(node, &mut Direct))
}

pub(super) fn try_strict_parts<M: Slot<usize>>(
    node: &Node,
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let mut out = Vec::new();
    match node {
        Node::Prim(_, es) => append_parts(&mut out, es, host)?,
        Node::Range(a, b) | Node::Member(a, b) | Node::Append(a, b) | Node::Top(a, b) => {
            host.store(&mut out, *a)?;
            host.store(&mut out, *b)?;
        }
        Node::Lower(x)
        | Node::Upper(x)
        | Node::First(x)
        | Node::Last(x)
        | Node::Unique(x)
        | Node::Index(x) => host.store(&mut out, *x)?,
        Node::Lookup(t, ks) => {
            host.store(&mut out, *t)?;
            append_parts(&mut out, ks, host)?;
        }
        Node::Unit(fs) => {
            let mut i = 0;
            while i < fs.len() {
                host.store(&mut out, fs[i].instance)?;
                i += 1;
            }
        }
        _ => {
            if let Some((l, _)) = body_op(node) {
                host.store(&mut out, l)?;
            }
        }
    }
    Ok(out)
}

fn append_parts<M: Slot<usize>>(
    out: &mut Vec<usize>,
    parts: &[usize],
    host: &mut M,
) -> Result<(), Stop> {
    let mut i = 0;
    while i < parts.len() {
        host.store(out, parts[i])?;
        i += 1;
    }
    Ok(())
}

/// Add the place of the member `l` of an instance to `out`, when its definition has one.
fn add_member<M: RequiredBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    out: &mut Vec<Place>,
    j: usize,
    l: usize,
    host: &mut M,
) -> Result<(), Stop> {
    if let Some(m) = ctx.member(instance_definition(heap, j), l) {
        let frame = host.frame(heap, j, Some(l))?;
        host.store(
            out,
            Place {
                frame,
                expr: m.expr,
            },
        )?;
    }
    Ok(())
}

/// The places of the member `l` of some instances, of those that have one.
fn member_places<M: RequiredBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    js: &[usize],
    l: usize,
    host: &mut M,
) -> Result<Vec<Place>, Halt> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < js.len() {
        room(heap.cells.len())?;
        allocated(add_member(ctx, heap, &mut out, js[i], l, host))?;
        i += 1;
    }
    Ok(out)
}

/// The place of a pending thunk.
pub(super) fn pending_place(heap: &Heap, t: usize) -> Option<Place> {
    match heap.cells[t] {
        Cell::Pending(e, f) => Some(Place { frame: f, expr: e }),
        Cell::Ready(_) => None,
        _ => panic!("BUG: a thunk id is a ready or a pending thunk"),
    }
}

/// The keys each place must have.
pub(in super::super) struct Requireds {
    /// Viability retains only the distinction between All and a finite
    /// set. Union and intersection preserve this distinction exactly.
    collect_keys: bool,
    /// Per place id: its set, every key before it is computed.
    sets: Vec<KeySet>,
    /// Per place id: its set is computed in this round.
    finished: Vec<bool>,
    /// Per place id: its set is under way (it is on the stack of `required` and was computed at least
    /// once).
    waiting: Vec<bool>,
    /// Per place id: it is below a possible row, so it may need itself.
    possible: Vec<bool>,
    /// Per place id: a rule read its set while it was under way, and whether such a set changed in this
    /// round.
    relied: Vec<bool>,
    changed: bool,
    /// The places whose sets this round computed.
    made: Vec<usize>,
}

/// A possible row need not exist in every accepting request.
fn try_possible<M: IndexBuffer>(
    possible: bool,
    rules: KeySet,
    host: &mut M,
) -> Result<KeySet, Stop> {
    if possible && !rules.is_all() {
        KeySet::try_none(host)
    } else {
        Ok(rules)
    }
}

impl Requireds {
    fn viable(&self, id: usize) -> bool {
        if !self.finished[id] {
            panic!("BUG: viability requires a settled accepting result");
        }
        !self.sets[id].is_all()
    }

    fn new(collect_keys: bool) -> Requireds {
        Requireds {
            collect_keys,
            sets: Vec::new(),
            finished: Vec::new(),
            waiting: Vec::new(),
            possible: Vec::new(),
            relied: Vec::new(),
            changed: false,
            made: Vec::new(),
        }
    }

    /// Hold an entry for a place id.
    fn try_hold<M: Slot<KeySet> + Slot<bool>>(
        &mut self,
        id: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        while self.sets.len() <= id {
            host.store(&mut self.sets, KeySet::All)?;
            host.store(&mut self.finished, false)?;
            host.store(&mut self.waiting, false)?;
            host.store(&mut self.possible, false)?;
            host.store(&mut self.relied, false)?;
        }
        Ok(())
    }

    /// The set of a place: that of this round, or, below a possible row, the one it has so far when it
    /// is under way; else the place, to compute first.
    fn try_get<M: IndexBuffer + Slot<KeySet> + Slot<bool>>(
        &mut self,
        world: &World,
        q: Place,
        host: &mut M,
    ) -> Result<KeySet, Halt> {
        let id = match world.table.id_of(q) {
            Some(id) => id,
            None => return Err(Halt::Need(q)),
        };
        match self.try_hold(id, host) {
            Ok(()) => (),
            Err(reason) => return Err(Halt::Stop(reason)),
        }
        if !self.finished[id] {
            if !self.waiting[id] {
                return Err(Halt::Need(q));
            }
            if !self.possible[id] {
                panic!(
                    "BUG: the places of `required` are decided in the order μ, but ({}, {}) needs itself",
                    q.frame, q.expr
                );
            }
            self.relied[id] = true;
        }
        match self.sets[id].try_copy(host) {
            Ok(set) => Ok(set),
            Err(reason) => Err(Halt::Stop(reason)),
        }
    }

    /// Compute the set of a place id, under way from now on. `Halt::Need(q)` when the set of a place `q` is
    /// not computed yet; then `wanted` gets the places without a set that a projection needs, when it
    /// is one that lacks them.
    fn try_advance<M: RequiredBuffer>(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        id: usize,
        wanted: &mut Vec<Place>,
        host: &mut M,
    ) -> Result<(), Halt> {
        let p = world.table.place(id);
        let path = instance_path(heap, frame_instance(heap, p.frame));
        let possible = allocated(world.paths.read_path(world.ctx, heap, path, host))?.possible;
        allocated(self.try_hold(id, host))?;
        self.waiting[id] = true;
        self.possible[id] = possible;
        let rules = self.try_compute(world, heap, p, wanted, host)?;
        let set = allocated(try_possible(possible, rules, host))?;
        if self.relied[id] && !set.is_all() && self.sets[id].is_all() {
            self.changed = true;
        }
        self.sets[id] = set;
        self.finished[id] = true;
        self.waiting[id] = false;
        allocated(host.store(&mut self.made, id))?;
        Ok(())
    }

    /// The sets of the last round are to be computed again.
    fn open_round(&mut self) {
        let mut i = 0;
        while i < self.made.len() {
            let id = self.made[i];
            self.finished[id] = false;
            self.relied[id] = false;
            i += 1;
        }
        self.made = Vec::new();
        self.changed = false;
    }

    /// `RequiredByForm` of a place from the sets of the places its rules need (every rule of `RequiredByForm`, joined): the
    /// rule of its form, and `strict`.
    /// `Halt::Need(q)` when the set of a place `q` is not computed yet (`advance`).
    fn try_compute<M: RequiredBuffer>(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        p: Place,
        wanted: &mut Vec<Place>,
        host: &mut M,
    ) -> Result<KeySet, Halt> {
        let ctx: Ctx = world.ctx;
        let own = self.try_form_set(world, heap, p, wanted, host)?;
        let parts = allocated(try_strict_parts(&ctx.program.exprs.nodes[p.expr], host))?;
        let space = allocated(host.fresh(parts.len()))?;
        let places = fill_places(p.frame, &parts, space);
        let strict = self.try_union_of(world, &places, host)?;
        allocated(KeySet::try_union(own, strict, host))
    }

    /// The set by the rule of the form of a place: `given`, `bound`, `name`, `binder`, `and`, `or`,
    /// `choose`, `operand` and `member`, `violate`.
    fn try_form_set<M: RequiredBuffer>(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        p: Place,
        wanted: &mut Vec<Place>,
        host: &mut M,
    ) -> Result<KeySet, Halt> {
        let ctx: Ctx = world.ctx;
        let instance = frame_instance(heap, p.frame);
        match &ctx.program.exprs.nodes[p.expr] {
            Node::Given(l, fb) => match instance_argument(heap, instance, *l) {
                // bound
                Some(t) => match pending_place(heap, t) {
                    Some(q) => self.try_get(world, q, host),
                    None => Ok(allocated(KeySet::try_none(host))?),
                },
                // given
                None => {
                    let path = instance_path(heap, instance);
                    if self.collect_keys
                        && fb.is_none()
                        && !allocated(world.paths.read_path(ctx, heap, path, host))?.zero
                    {
                        let mut s = allocated(IdSet::try_new(host))?;
                        let key = allocated(host.extend(heap, path, Seg::Label(*l)))?;
                        allocated(s.try_insert(key, host))?;
                        Ok(KeySet::Keys(s))
                    } else {
                        Ok(allocated(KeySet::try_none(host))?)
                    }
                }
            },
            Node::Name(l) => match ctx.member(instance_definition(heap, instance), *l) {
                Some(m) => {
                    let frame = allocated(host.frame(heap, instance, Some(*l)))?;
                    let q = Place {
                        frame,
                        expr: m.expr,
                    };
                    self.try_get(world, q, host)
                }
                None => Ok(allocated(KeySet::try_none(host))?),
            },
            Node::Binder(i) => {
                let positions = allocated(try_positions(heap, p.frame, host))?;
                match frame_binder(heap, p.frame, *i) {
                    Some(t) if *i < positions.len() && positions[*i] != 0 => {
                        match pending_place(heap, t) {
                            Some(q) => self.try_get(world, q, host),
                            None => Ok(allocated(KeySet::try_none(host))?),
                        }
                    }
                    _ => Ok(allocated(KeySet::try_none(host))?),
                }
            }
            Node::And(es) | Node::Or(es) => {
                if es.is_empty() {
                    Ok(allocated(KeySet::try_none(host))?)
                } else {
                    let space = allocated(host.fresh(es.len()))?;
                    self.try_inter_of(world, &fill_places(p.frame, es, space), host)
                }
            }
            Node::Choose(d, bs, _) => self.try_choose_set(world, p.frame, *d, bs, host),
            Node::Project(e, l, _, _) => self.try_project_set(
                world,
                heap,
                Place {
                    frame: p.frame,
                    expr: *e,
                },
                *l,
                wanted,
                host,
            ),
            Node::Violate(_, _, _) => Ok(KeySet::All),
            _ => Ok(allocated(KeySet::try_none(host))?),
        }
    }

    /// The union of the sets of some places.
    fn try_union_of<M: RequiredBuffer>(
        &mut self,
        world: &mut World,
        ps: &[Place],
        host: &mut M,
    ) -> Result<KeySet, Halt> {
        let mut acc = allocated(KeySet::try_none(host))?;
        let mut need = None;
        let mut i = 0;
        while need.is_none() && i < ps.len() {
            match self.try_get(world, ps[i], host) {
                Ok(s) => acc = allocated(KeySet::try_union(acc, s, host))?,
                Err(x) => need = Some(x),
            }
            i += 1;
        }
        match need {
            Some(x) => Err(x),
            None => Ok(acc),
        }
    }

    /// The intersection of the sets of some places (every key for none).
    fn try_inter_of<M: RequiredBuffer>(
        &mut self,
        world: &mut World,
        ps: &[Place],
        host: &mut M,
    ) -> Result<KeySet, Halt> {
        let mut all = KeySet::All;
        let mut need = None;
        let mut i = 0;
        while need.is_none() && i < ps.len() {
            match self.try_get(world, ps[i], host) {
                Ok(s) => all = allocated(KeySet::try_inter(&all, &s, host))?,
                Err(x) => need = Some(x),
            }
            i += 1;
        }
        match need {
            Some(x) => Err(x),
            None => Ok(all),
        }
    }

    /// `RequiredChoose` over the branches as read, the last first: from the default, each branch adds
    /// what its condition must have, or what its body and the rest must have.
    fn try_choose_set<M: RequiredBuffer>(
        &mut self,
        world: &mut World,
        frame: usize,
        d: usize,
        bs: &[Branch],
        host: &mut M,
    ) -> Result<KeySet, Halt> {
        let mut v = self.try_get(world, Place { frame, expr: d }, host)?;
        let mut need = None;
        let mut i = 0;
        while need.is_none() && i < bs.len() {
            match self.try_branch_set(world, frame, &bs[i], &v, host) {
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

    /// One branch of `RequiredChoose` on the set `rest` of the branches after it: its condition, or
    /// both its body and the rest.
    fn try_branch_set<M: RequiredBuffer>(
        &mut self,
        world: &mut World,
        frame: usize,
        b: &Branch,
        rest: &KeySet,
        host: &mut M,
    ) -> Result<KeySet, Halt> {
        let cond = self.try_get(
            world,
            Place {
                frame,
                expr: b.condition,
            },
            host,
        )?;
        let body = self.try_get(
            world,
            Place {
                frame,
                expr: b.value,
            },
            host,
        )?;
        let common = allocated(KeySet::try_inter(&body, rest, host))?;
        allocated(KeySet::try_union(cond, common, host))
    }

    /// The places of some whose set is not computed yet.
    fn try_lacking<M: RequiredBuffer>(
        &mut self,
        world: &mut World,
        ps: &[Place],
        host: &mut M,
    ) -> Result<Vec<Place>, Halt> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < ps.len() {
            match self.try_get(world, ps[i], host) {
                Ok(_) => {}
                Err(Halt::Need(q)) => allocated(host.store(&mut out, q))?,
                Err(Halt::Stop(s)) => return Err(Halt::Stop(s)),
            }
            i += 1;
        }
        Ok(out)
    }

    /// `operand` and `member` of a projection: what the operand must have, and what the member
    /// must have in every instance the operand may be. Every member place is needed whatever the
    /// sets of the others are, so when some have no set yet, the first is the error and all of them
    /// go to `wanted`.
    fn try_project_set<M: RequiredBuffer>(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        op: Place,
        l: usize,
        wanted: &mut Vec<Place>,
        host: &mut M,
    ) -> Result<KeySet, Halt> {
        let operand = self.try_get(world, op, host)?;
        let orec = match world.try_record(heap, op, host) {
            Ok(r) => r,
            Err(s) => return Err(Halt::Stop(s)),
        };
        let js = allocated(try_insts_of(heap, &orec.rep, host))?;
        let ps = member_places(world.ctx, heap, &js, l, host)?;
        room(heap.cells.len())?;
        let missing = self.try_lacking(world, &ps, host)?;
        if !missing.is_empty() {
            let first = missing[0];
            *wanted = missing;
            return Err(Halt::Need(first));
        }
        let all = self.try_inter_of(world, &ps, host)?;
        allocated(KeySet::try_union(operand, all, host))
    }
}

/// Put the places that a place under way needs on the stack of `required`: `q` on top, then the others
/// in order. A place on the stack that is not under way is put on top again, to be computed first.
fn try_push_needs<M: RequiredBuffer>(
    world: &mut World,
    q: Place,
    more: &[Place],
    stack: &mut Vec<usize>,
    host: &mut M,
) -> Result<(), Stop> {
    let mut k = more.len();
    while k > 0 {
        k -= 1;
        let id = world.try_id(more[k], host)?;
        host.store(stack, id)?;
    }
    let id = world.try_id(q, host)?;
    host.store(stack, id)?;
    Ok(())
}

/// Compute the set of the place on top of the stack and take it off, or put the places it needs on
/// top.
fn try_required_step<M: RequiredBuffer>(
    ms: &mut Requireds,
    world: &mut World,
    heap: &mut Heap,
    stack: &mut Vec<usize>,
    host: &mut M,
) -> Result<(), Stop> {
    storage::room(heap.cells.len())?;
    storage::room(world.table.len())?;
    storage::room(stack.len())?;
    let n = stack.len();
    let top = stack[n - 1];
    ms.try_hold(top, host)?;
    if ms.finished[top] {
        // put on the stack twice: computed already
        stack.resize(n - 1, 0);
    } else {
        let mut more = Vec::new();
        match ms.try_advance(world, heap, top, &mut more, host) {
            Ok(()) => stack.resize(n - 1, 0),
            Err(Halt::Need(q)) => {
                storage::room(more.len())?;
                try_push_needs(world, q, &more, stack, host)?;
            }
            Err(Halt::Stop(s)) => return Err(s),
        }
    }
    Ok(())
}

/// Compute the set of a place id and of every place it needs that has none in this round, the places
/// needed first.
fn try_required_round<M: RequiredBuffer>(
    ms: &mut Requireds,
    world: &mut World,
    heap: &mut Heap,
    id0: usize,
    host: &mut M,
) -> Result<(), Stop> {
    let mut stack = Vec::new();
    host.store(&mut stack, id0)?;
    while !stack.is_empty() {
        try_required_step(ms, world, heap, &mut stack, host)?;
    }
    Ok(())
}

/// A place requiring every key would require even the empty path,
/// which no accepted request supplies. In viability mode omit all
/// finite keys and use only this result after the final round.
fn try_solve<M: RequiredBuffer>(
    world: &mut World,
    heap: &mut Heap,
    place: Place,
    collect_keys: bool,
    host: &mut M,
) -> Result<(Requireds, usize), Stop> {
    if collect_keys && world.kind != Kind::Accepting {
        panic!("BUG: `required` is computed in the accepting world");
    }
    let id0 = world.try_id(place, host)?;
    let mut ms = Requireds::new(collect_keys);
    try_required_round(&mut ms, world, heap, id0, host)?;
    while ms.changed {
        ms.open_round();
        try_required_round(&mut ms, world, heap, id0, host)?;
    }
    Ok((ms, id0))
}

fn has_choice(ctx: Ctx, ps: &[Place], made: &[usize]) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < made.len() && !found {
        let expr = ps[made[i]].expr;
        if let Node::Choose(_, bs, _) = &ctx.program.exprs.nodes[expr] {
            found = bs.len() == 1;
        }
        i += 1;
    }
    found
}

pub(super) fn refine<
    M: RequiredBuffer + TableBuffer<Vec<usize>> + TableBuffer<bool> + TableBuffer<usize>,
>(
    world: &World,
    heap: &mut Heap,
    memo: &crate::eval::outcome::Memo,
    target: usize,
    pending: (Closed, Option<Requireds>),
    host: &mut M,
) -> Result<Closed, Stop> {
    let (mut out, solution) = pending;
    if let Some(ms) = solution {
        if !out.givens.is_empty() && has_choice(world.ctx, &world.table.places, &ms.made) {
            let (answers, blocked) = super::conditions::Answers::widening(
                &world.table,
                &ms.finished,
                memo,
                ms.sets,
                host,
            )?;
            let guards = answers.guards(world.ctx, heap, memo, host)?;
            let selection = super::conditions::Selection {
                memo,
                target,
                guards: &guards,
            };
            out.givens =
                super::conditions::filter(world.ctx, heap, selection, &blocked, out.givens, host)?;
        }
    }
    Ok(out)
}

/// Only an inspection or a pair of singleton choices can refine the
/// ordinary answer. The accepting solver visits each active place once
/// in its final round, even when several members share it.
fn can_split(ctx: Ctx, ps: &[Place], made: &[usize]) -> bool {
    let mut choice = false;
    let mut split = false;
    let mut i = 0;
    while i < made.len() && !split {
        let expr = ps[made[i]].expr;
        if super::inspection::is_probe(ctx, expr) {
            split = true;
        } else if let Node::Choose(_, bs, _) = &ctx.program.exprs.nodes[expr] {
            if bs.len() == 1 {
                split = choice;
                choice = true;
            }
        }
        i += 1;
    }
    split
}

pub(super) fn dependencies<
    M: RequiredBuffer
        + crate::plan::premises::TableBuffer<Vec<usize>>
        + crate::plan::premises::TableBuffer<usize>
        + crate::plan::premises::TableBuffer<bool>
        + crate::eval::steps::ApplicationBuffer,
>(
    ctx: Ctx,
    world: &mut World,
    heap: &mut Heap,
    memo: &crate::eval::outcome::Memo,
    root: usize,
    host: &mut M,
) -> Result<RequiredKeys, Stop> {
    let place = memo.entries[root].place;
    let (ms, id) = try_solve(world, heap, place, true, host)?;
    if !can_split(ctx, &world.table.places, &ms.made) {
        return output(&ms.sets[id], host);
    }
    let answers = super::conditions::Answers::columns(
        &world.table,
        &ms.finished,
        ctx,
        heap,
        memo,
        ms.sets,
        host,
    )?;
    let guards = answers.guards(ctx, heap, memo, host)?;
    answers.collect(ctx, heap, memo, root, &guards, host)
}

/// `RequiredByForm c A π` (`Specification/Ir/Query.lean`) in the accepting world: every key, or the keys
/// without which the place never has a value. Bottom up: a place's set is computed after the sets
/// of the places its rules need, which are lower in `μ`. Only a place below a possible row may need
/// itself; its set is then taken to be every key, and when it turns out to be none, every set is
/// computed again with that. No set grows from one round to the next and the places are finitely many,
/// so a round comes in which none changes.
pub fn required(world: &mut World, heap: &mut Heap, place: Place) -> Result<RequiredKeys, Stop> {
    try_required(world, heap, place, &mut Direct)
}

pub(super) fn try_required<M: RequiredBuffer>(
    world: &mut World,
    heap: &mut Heap,
    place: Place,
    host: &mut M,
) -> Result<RequiredKeys, Stop> {
    let (ms, id0) = try_solve(world, heap, place, true, host)?;
    output(&ms.sets[id0], host)
}

fn output<M: RequiredBuffer>(set: &KeySet, host: &mut M) -> Result<RequiredKeys, Stop> {
    match set {
        KeySet::All => Ok(RequiredKeys::All),
        KeySet::Keys(s) => {
            let mut out = Vec::new();
            append_parts(&mut out, &s.items, host)?;
            Ok(RequiredKeys::Keys(out))
        }
    }
}

#[cfg(test)]
pub(super) mod tests;
