//! What an answer may still read (Lean `Specification/Ir/QueryWorld.lean` `Reaches`, `Pending`), and
//! the keys it must have (`Specification/Ir/Query.lean` `Must`).
//!
//! `close` follows `Reaches` or `Pending` from an entry place.
//!
//! `must` computes `Must` bottom up in the accepting world, with an explicit stack. Below a possible
//! row (`astep::row_path`) no key is one that every request must give, so there a place must have every
//! key, when nothing gives it a value (`CanValue` does not hold), or none. A place there may need
//! itself, as a row of its own definition is the same instance. Every request has finitely many rows,
//! so a place that only ever reads itself one row deeper has no value: each place there is first taken
//! to have none, and the sets are computed again until that stands (`must`). The other places are
//! decided in the order `μ`.

use crate::eval::cells::{
    frame_binder, frame_instance, frame_positions, instance_argument, instance_definition,
    instance_path, member_place, path_push,
};
use crate::eval::context::Ctx;
use crate::eval::heap::{Cell, Heap, Seg};
use crate::eval::outcome::Place;
use crate::eval::query::table::{room, Halt, IdSet};
use crate::eval::query::world::{body_op, insts_of, Kind, World};
use crate::eval::reads::places_of;
use crate::eval::storage::{self, Stop};
use crate::eval::table::{IndexBuffer, KeyTable};
use crate::ir::program::{Branch, Node};
use crate::plan::occurrences::Direct;
use crate::plan::types::copied;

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

impl Machine {
    fn new(closure: Closure) -> Machine {
        Machine {
            out: Closed {
                closure,
                givens: Vec::new(),
                places: IdSet::new(),
            },
            followed: KeyTable::new(),
            work: Vec::new(),
        }
    }

    fn finish(&mut self, world: &mut World, heap: &mut Heap) -> Result<(), Stop> {
        while !self.work.is_empty() {
            let n = self.work.len();
            let id = self.work[n - 1];
            self.work.resize(n - 1, 0);
            self.visit(world, heap, id)?;
        }
        Ok(())
    }

    /// Use the same receivers for viability and the subsequent traversal.
    /// A singleton choice admits only the reads of viable arms. No key sets
    /// are collected during this pass.
    fn select(&mut self, world: &mut World, heap: &mut Heap, id: usize) -> Result<(), Stop> {
        let entry = world.table.place(id);
        let ctx = world.ctx;
        let (sets, root) = solve(world, heap, entry, false)?;
        if sets.viable(root) {
            match &ctx.program.exprs.nodes[entry.expr] {
                Node::Choose(_, branches, _) if branches.len() == 1 => {
                    let reads = world.reads_of(id);
                    let mut i = 0;
                    while i < reads.items.len() {
                        if sets.viable(reads.items[i]) {
                            self.meet(world, heap, reads.items[i])?;
                        }
                        i += 1;
                    }
                }
                _ => {
                    self.out.places.insert(id);
                    self.work.push(id);
                }
            }
        }
        Ok(())
    }

    /// A place met that the closure follows: kept, and visited once.
    fn meet(&mut self, world: &mut World, heap: &mut Heap, id: usize) -> Result<(), Stop> {
        if self.follows(world, heap, id)? && self.out.places.insert(id) {
            self.work.push(id);
        }
        Ok(())
    }

    /// Whether the closure follows a read of a place.
    fn follows(&self, world: &mut World, heap: &mut Heap, id: usize) -> Result<bool, Stop> {
        match self.out.closure {
            Closure::Reaches => Ok(true),
            Closure::Pending => {
                let q = world.table.place(id);
                world.changes(heap, q)
            }
        }
    }

    /// The `given` of a place, when no argument binds it.
    fn visit_given(&mut self, world: &mut World, heap: &mut Heap, id: usize, p: Place) {
        let ctx = world.ctx;
        if let Node::Given(l, fb) = &ctx.program.exprs.nodes[p.expr] {
            let instance = frame_instance(heap, p.frame);
            if instance_argument(heap, instance, *l).is_none() {
                let path = instance_path(heap, instance);
                let key = path_push(heap, path, Seg::Label(*l));
                let open = world.supplies(heap, p.frame, *l);
                self.out.givens.push(GivenAt {
                    place: id,
                    instance: path,
                    definition: instance_definition(heap, instance),
                    label: *l,
                    fallback: fb.is_some(),
                    supplied: ctx.request.lookup(key),
                    open,
                });
            }
        }
    }

    /// The places read from a place, those that the closure follows.
    fn visit_reads(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        reads: &IdSet,
    ) -> Result<(), Stop> {
        let mut i = 0;
        while i < reads.items.len() {
            self.meet(world, heap, reads.items[i])?;
            i += 1;
        }
        Ok(())
    }

    /// The places read on the ways from a place. Each way is followed once: what it reads does not
    /// depend on the place that has it.
    fn visit_ways(&mut self, world: &mut World, heap: &mut Heap, ways: &IdSet) -> Result<(), Stop> {
        let mut stack = Vec::new();
        self.push_ways(ways, &mut stack);
        while !stack.is_empty() {
            self.way_step(world, heap, &mut stack)?;
        }
        Ok(())
    }

    /// Follow the way on top of the stack: its own places met, the ways before it on the stack.
    fn way_step(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        stack: &mut Vec<usize>,
    ) -> Result<(), Stop> {
        let n = stack.len();
        let k = stack[n - 1];
        stack.resize(n - 1, 0);
        let own = world.ways.way(k).own.copy();
        self.visit_reads(world, heap, &own)?;
        self.push_ways(&world.ways.way(k).before, stack);
        Ok(())
    }

    /// The ways of a set that are not followed yet, on a stack.
    fn push_ways(&mut self, ways: &IdSet, stack: &mut Vec<usize>) {
        let mut i = 0;
        while i < ways.items.len() {
            if self.followed.insert((ways.items[i], 0, 0), 0) {
                stack.push(ways.items[i]);
            }
            i += 1;
        }
    }

    /// Visit a place: its `given`, its reads and its global reads.
    fn visit(&mut self, world: &mut World, heap: &mut Heap, id: usize) -> Result<(), Stop> {
        let p = world.table.place(id);
        let r = world.record(heap, p)?;
        storage::room(heap.cells.len())?;
        let ctx = world.ctx;
        self.visit_given(world, heap, id, p);
        self.visit_reads(world, heap, &r.reads)?;
        self.visit_ways(world, heap, &r.ways)?;
        if r.global {
            let (d, l) = match &ctx.program.exprs.nodes[p.expr] {
                Node::Given(l, _) => (instance_definition(heap, frame_instance(heap, p.frame)), *l),
                _ => panic!("BUG: a place with global reads is a given"),
            };
            let g = world.global_reads(heap, d, l)?;
            self.visit_reads(world, heap, &g)?;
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
    if world.kind != Kind::Widening {
        panic!("BUG: a closure is of the world of the requests that widen the request");
    }
    let mut m = Machine::new(closure);
    let first = world.id(entry)?;
    m.meet(world, heap, first)?;
    m.finish(world, heap)?;
    Ok(m.out)
}

/// Select pending sources before traversing the closure. A probe still
/// needs the full pending closure of its operand, even when that operand
/// can only establish a failure (Specification/Ir/ViableDemand).
pub fn viable_pending(world: &mut World, heap: &mut Heap, entry: Place) -> Result<Closed, Stop> {
    let mut m = Machine::new(Closure::Pending);
    let id = world.id(entry)?;
    if m.follows(world, heap, id)? {
        m.select(world, heap, id)?;
        m.finish(world, heap)?;
    }
    Ok(m.out)
}

// -------------------------------------------------------------------------------------------
// Must

/// The ids of `x` that `y` holds, in the order of `x`.
fn meet(x: &IdSet, y: &IdSet) -> IdSet {
    copied(try_meet(x, y, &mut Direct))
}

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

    fn is_all(&self) -> bool {
        matches!(self, KeySet::All)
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

/// Add the place of the member `l` of an instance to `out`, when its definition has one.
fn add_member(ctx: Ctx, heap: &mut Heap, out: &mut Vec<Place>, j: usize, l: usize) {
    if let Some(m) = ctx.member(instance_definition(heap, j), l) {
        out.push(member_place(heap, j, l, m.expr));
    }
}

/// The places of the member `l` of some instances, of those that have one.
fn member_places(ctx: Ctx, heap: &mut Heap, js: &[usize], l: usize) -> Result<Vec<Place>, Halt> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < js.len() {
        room(heap.cells.len())?;
        add_member(ctx, heap, &mut out, js[i], l);
        i += 1;
    }
    Ok(out)
}

/// The place of a pending thunk.
fn pending_place(heap: &Heap, t: usize) -> Option<Place> {
    match heap.cells[t] {
        Cell::Pending(e, f) => Some(Place { frame: f, expr: e }),
        Cell::Ready(_) => None,
        _ => panic!("BUG: a thunk id is a ready or a pending thunk"),
    }
}

/// The keys each place must have.
struct Musts {
    /// Viability retains only the distinction between All and a finite
    /// set. Union and intersection preserve this distinction exactly.
    collect_keys: bool,
    /// Per place id: its set, every key before it is computed.
    sets: Vec<KeySet>,
    /// Per place id: its set is computed in this round.
    finished: Vec<bool>,
    /// Per place id: its set is under way (it is on the stack of `must` and was computed at least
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

impl Musts {
    fn viable(&self, id: usize) -> bool {
        if !self.finished[id] {
            panic!("BUG: viability requires a settled accepting result");
        }
        !self.sets[id].is_all()
    }

    fn new(collect_keys: bool) -> Musts {
        Musts {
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
    fn hold(&mut self, id: usize) {
        while self.sets.len() <= id {
            self.sets.push(KeySet::All);
            self.finished.push(false);
            self.waiting.push(false);
            self.possible.push(false);
            self.relied.push(false);
        }
    }

    /// The set of a place: that of this round, or, below a possible row, the one it has so far when it
    /// is under way; else the place, to compute first.
    fn get(&mut self, world: &mut World, q: Place) -> Result<KeySet, Halt> {
        let id = match world.table.id_of(q) {
            Some(id) => id,
            None => return Err(Halt::Need(q)),
        };
        self.hold(id);
        if !self.finished[id] {
            if !self.waiting[id] {
                return Err(Halt::Need(q));
            }
            if !self.possible[id] {
                panic!(
                    "BUG: the places of must are decided in the order μ, but ({}, {}) needs itself",
                    q.frame, q.expr
                );
            }
            self.relied[id] = true;
        }
        Ok(self.sets[id].copy())
    }

    /// Compute the set of a place id, under way from now on. `Halt::Need(q)` when the set of a place `q` is
    /// not computed yet; then `wanted` gets the places without a set that a projection needs, when it
    /// is one that lacks them.
    fn advance(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        id: usize,
        wanted: &mut Vec<Place>,
    ) -> Result<(), Halt> {
        let p = world.table.place(id);
        let path = instance_path(heap, frame_instance(heap, p.frame));
        let possible = world.facts(heap, path).possible;
        self.hold(id);
        self.waiting[id] = true;
        self.possible[id] = possible;
        let rules = self.compute(world, heap, p, wanted)?;
        let set = if possible && !rules.is_all() {
            KeySet::none()
        } else {
            rules
        };
        if self.relied[id] && !set.is_all() && self.sets[id].is_all() {
            self.changed = true;
        }
        self.sets[id] = set;
        self.finished[id] = true;
        self.waiting[id] = false;
        self.made.push(id);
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

    /// `Must` of a place from the sets of the places its rules need (every rule of `Must`, joined): the
    /// rule of its form, and `strict`.
    /// `Halt::Need(q)` when the set of a place `q` is not computed yet (`advance`).
    fn compute(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        p: Place,
        wanted: &mut Vec<Place>,
    ) -> Result<KeySet, Halt> {
        let ctx: Ctx = world.ctx;
        let own = self.form_set(world, heap, p, wanted)?;
        let parts = strict_parts(&ctx.program.exprs.nodes[p.expr]);
        let strict = self.union_of(world, &places_of(p.frame, &parts))?;
        Ok(KeySet::union(&own, &strict))
    }

    /// The set by the rule of the form of a place: `given`, `bound`, `name`, `binder`, `and`, `or`,
    /// `choose`, `operand` and `member`, `violate`.
    fn form_set(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        p: Place,
        wanted: &mut Vec<Place>,
    ) -> Result<KeySet, Halt> {
        let ctx: Ctx = world.ctx;
        let instance = frame_instance(heap, p.frame);
        match &ctx.program.exprs.nodes[p.expr] {
            Node::Given(l, fb) => match instance_argument(heap, instance, *l) {
                // bound
                Some(t) => match pending_place(heap, t) {
                    Some(q) => self.get(world, q),
                    None => Ok(KeySet::none()),
                },
                // given
                None => {
                    let path = instance_path(heap, instance);
                    if self.collect_keys && fb.is_none() && !world.facts(heap, path).zero {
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
                    self.get(world, q)
                }
                None => Ok(KeySet::none()),
            },
            Node::Binder(i) => {
                let positions = frame_positions(heap, p.frame);
                match frame_binder(heap, p.frame, *i) {
                    Some(t) if *i < positions.len() && positions[*i] != 0 => {
                        match pending_place(heap, t) {
                            Some(q) => self.get(world, q),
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
                    self.inter_of(world, &places_of(p.frame, es))
                }
            }
            Node::Choose(d, bs, _) => self.choose_set(world, p.frame, *d, bs),
            Node::Project(e, l, _, _) => self.project_set(world, heap, p.frame, *e, *l, wanted),
            Node::Violate(_, _, _) => Ok(KeySet::All),
            _ => Ok(KeySet::none()),
        }
    }

    /// The union of the sets of some places.
    fn union_of(&mut self, world: &mut World, ps: &[Place]) -> Result<KeySet, Halt> {
        let mut acc = KeySet::none();
        let mut need = None;
        let mut i = 0;
        while need.is_none() && i < ps.len() {
            match self.get(world, ps[i]) {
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

    /// The intersection of the sets of some places (every key for none).
    fn inter_of(&mut self, world: &mut World, ps: &[Place]) -> Result<KeySet, Halt> {
        let mut all = KeySet::All;
        let mut need = None;
        let mut i = 0;
        while need.is_none() && i < ps.len() {
            match self.get(world, ps[i]) {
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
        &mut self,
        world: &mut World,
        frame: usize,
        d: usize,
        bs: &[Branch],
    ) -> Result<KeySet, Halt> {
        let mut v = self.get(world, Place { frame, expr: d })?;
        let mut need = None;
        let mut i = 0;
        while need.is_none() && i < bs.len() {
            match self.branch_set(world, frame, &bs[i], &v) {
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
        &mut self,
        world: &mut World,
        frame: usize,
        b: &Branch,
        rest: &KeySet,
    ) -> Result<KeySet, Halt> {
        let cond = self.get(
            world,
            Place {
                frame,
                expr: b.condition,
            },
        )?;
        let body = self.get(
            world,
            Place {
                frame,
                expr: b.value,
            },
        )?;
        Ok(KeySet::union(&cond, &KeySet::inter(&body, rest)))
    }

    /// The places of some whose set is not computed yet.
    fn lacking(&mut self, world: &mut World, ps: &[Place]) -> Result<Vec<Place>, Halt> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < ps.len() {
            match self.get(world, ps[i]) {
                Ok(_) => {}
                Err(Halt::Need(q)) => out.push(q),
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
    fn project_set(
        &mut self,
        world: &mut World,
        heap: &mut Heap,
        frame: usize,
        e: usize,
        l: usize,
        wanted: &mut Vec<Place>,
    ) -> Result<KeySet, Halt> {
        let op = Place { frame, expr: e };
        let operand = self.get(world, op)?;
        let orec = match world.record(heap, op) {
            Ok(r) => r,
            Err(s) => return Err(Halt::Stop(s)),
        };
        let js = insts_of(heap, &orec.rep);
        let ps = member_places(world.ctx, heap, &js, l)?;
        room(heap.cells.len())?;
        let missing = self.lacking(world, &ps)?;
        if !missing.is_empty() {
            let first = missing[0];
            *wanted = missing;
            return Err(Halt::Need(first));
        }
        let all = self.inter_of(world, &ps)?;
        Ok(KeySet::union(&operand, &all))
    }
}

/// Put the places that a place under way needs on the stack of `must`: `q` on top, then the others
/// in order. A place on the stack that is not under way is put on top again, to be computed first.
fn push_needs(
    world: &mut World,
    q: Place,
    more: &[Place],
    stack: &mut Vec<usize>,
) -> Result<(), Stop> {
    let mut k = more.len();
    while k > 0 {
        k -= 1;
        stack.push(world.id(more[k])?);
    }
    stack.push(world.id(q)?);
    Ok(())
}

/// Compute the set of the place on top of the stack and take it off, or put the places it needs on
/// top.
fn must_step(
    ms: &mut Musts,
    world: &mut World,
    heap: &mut Heap,
    stack: &mut Vec<usize>,
) -> Result<(), Stop> {
    storage::room(heap.cells.len())?;
    storage::room(world.table.len())?;
    storage::room(stack.len())?;
    let n = stack.len();
    let top = stack[n - 1];
    ms.hold(top);
    if ms.finished[top] {
        // put on the stack twice: computed already
        stack.resize(n - 1, 0);
    } else {
        let mut more = Vec::new();
        match ms.advance(world, heap, top, &mut more) {
            Ok(()) => stack.resize(n - 1, 0),
            Err(Halt::Need(q)) => {
                storage::room(more.len())?;
                push_needs(world, q, &more, stack)?;
            }
            Err(Halt::Stop(s)) => return Err(s),
        }
    }
    Ok(())
}

/// Compute the set of a place id and of every place it needs that has none in this round, the places
/// needed first.
fn must_round(ms: &mut Musts, world: &mut World, heap: &mut Heap, id0: usize) -> Result<(), Stop> {
    let mut stack = Vec::new();
    stack.push(id0);
    while !stack.is_empty() {
        must_step(ms, world, heap, &mut stack)?;
    }
    Ok(())
}

/// A place requiring every key would require even the empty path,
/// which no accepted request supplies. In viability mode omit all
/// finite keys and use only this result after the final round.
fn solve(
    world: &mut World,
    heap: &mut Heap,
    place: Place,
    collect_keys: bool,
) -> Result<(Musts, usize), Stop> {
    if collect_keys && world.kind != Kind::Accepting {
        panic!("BUG: must is computed in the accepting world");
    }
    let id0 = world.id(place)?;
    let mut ms = Musts::new(collect_keys);
    must_round(&mut ms, world, heap, id0)?;
    while ms.changed {
        ms.open_round();
        must_round(&mut ms, world, heap, id0)?;
    }
    Ok((ms, id0))
}

/// `Must c A π` (`Specification/Ir/Query.lean`) in the accepting world: every key, or the keys
/// without which the place never has a value. Bottom up: a place's set is computed after the sets
/// of the places its rules need, which are lower in `μ`. Only a place below a possible row may need
/// itself; its set is then taken to be every key, and when it turns out to be none, every set is
/// computed again with that. No set grows from one round to the next and the places are finitely many,
/// so a round comes in which none changes.
pub fn must(world: &mut World, heap: &mut Heap, place: Place) -> Result<MustKeys, Stop> {
    let (ms, id0) = solve(world, heap, place, true)?;
    match &ms.sets[id0] {
        KeySet::All => Ok(MustKeys::All),
        KeySet::Keys(s) => Ok(MustKeys::Keys(s.items.to_vec())),
    }
}

#[cfg(test)]
pub(super) mod tests;
