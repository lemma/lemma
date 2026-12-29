//! The world of a query (design A, L.3; Lean `Specification/Ir/QueryWorld.lean`): the record of
//! every place that a query computes, for the world of the requests that widen the request
//! (`Ctx.widening`, for `query`) or of those that a plan may accept (`Ctx.accepting`, for `required`).
//!
//! A row that a request may yet give is one instance for each definition (`row_path`), whatever list
//! it is of and however deep that list nests: the instance of the rows of its definition at the path
//! that is the position `0` alone. It has no arguments, and what is below it holds only keys below
//! it, so the rows of one definition differ in their paths only. Only the accepting world has such
//! rows: a list that a request may supply has a fallback (`ListsNeverMissing`), so the world of the
//! requests that widen a request has the rows of the request and those of the program alone.
//!
//! Records are computed on demand, with an explicit stack: a rule that needs the record of a place
//! that has none yet gives that place (`Halt::Need`), which is computed first, together with the other
//! places the abstract step reads whatever their records are (`abstract_step`, `more`). When the
//! step of a place runs again, the places that its earlier runs needed are given at once (`asked`),
//! so each run reads every set once.
//!
//! In the world of the requests that widen the request, every place that a rule of a good place
//! reads or takes as a premise is lower in `μ` (`RankedWorld`), so the demand never comes back to a
//! place whose computation is under way; if it does, that is a bug, and it panics. In the accepting
//! world a row may have rows of its own definition, which are the same instance, so a place may depend
//! on itself. Every such circle passes through a member of the instance at `row_path` that a
//! projection of a `Top` operand reads, or through an element of a `Top` list. Those are read late
//! (`late`): from the records of the round before, none at first. Everything else is of the round
//! itself, where the demand never comes back, as in the other world (`Late.World` of
//! `Proofs/QueryLate.lean`). The rounds are repeated until no record changes (`ensure`): the least
//! records that every rule holds for.
//!
//! The record of a place is the union of what each rule of the world gives, from the records of the
//! places it needs:
//!
//! - outcomes (`MayOut`): `step`, `member`, `head`, `tail`, `found`, `keys` by the abstract step
//!   (`astep.rs`); `supplied` and `opened` at a `given` whose value may still change
//!   (`World.Unsettled`); `unknown` and `element` at the unknown element of a list; `pick` and
//!   `pickFree` at a pick from a `Top` list; `product` and `changing` at a list operator whose list
//!   changes. A place changes exactly when it is `Top` (`FamilyUnobserved.changes`). `free` and
//!   `split` are the closure of `Rep`.
//! - reads (`MayRead'`): those of the abstract step; `listOf`, `body`, `element`, `pick`,
//!   `keyElem`, `keyPlace`; `supplied` (`UnitReads` of each unit that the supplied value names);
//!   and, kept apart, the global reads of `openReads` (`global`, `OpenGiven`; `global_reads`).
//! - elements (`ElemFrom`, as `ElemFromE` and `FamOf` of `Proofs/QueryFamilyElems.lean`): the
//!   elements of the one list of a place that is not `Top`, the rows a `given` makes
//!   (`GivenRows`), `map` of a `Top` list, `pass`, `member`, `picked`, `head`, `tail`, `found`,
//!   `fallback`; and the place itself as a family when it is `Top` and no `RowsGiven`.

use crate::eval::cells::{
    frame_binder, frame_instance, instance_argument, instance_definition, instance_of_value,
    instance_path, list_len, try_element, FrameBuffer, RowBuffer,
};
use crate::eval::context::{Ctx, DimensionBuffer, SearchBuffer};
use crate::eval::given::{supplied_member, try_shape_top, KnownPath, KnownPaths, PathClass};
use crate::eval::heap::{Cell, Heap, Seg};
use crate::eval::intake::may_supply;
use crate::eval::keyed::{key_len, try_key_place};
use crate::eval::outcome::{Memo, Outcome, Place};
use crate::eval::paths::{
    ascend_to_known, try_follow_alone, Followed, Found, NamedPaths, PathBuffer, PathFacts,
    PathIndex, Paths,
};
use crate::eval::query::astep::{
    allocated, is_element, row_path, supplied_outcomes, AResult, DispatchBuffer, ReadReps,
    SupplyBuffer,
};
use crate::eval::query::decide::{find_reads, found_at, may_bool};
use crate::eval::query::graph::{leads_to, mark_units, try_nameable_units, UnitBuffer, UnitSites};
use crate::eval::query::hnf::Pivot;
use crate::eval::query::table::{room, Halt, IdSet, Parts, PlaceTable, Record, Rep};
use crate::eval::query::ways::{Link, NeedStack, Way, Ways};
use crate::eval::request::ReqVal;
use crate::eval::stacks::VisitBuffer;
use crate::eval::steps::ApplicationBuffer;
use crate::eval::steps_lists::MapBuffer;
use crate::eval::storage::{self, Stop, Storage};
use crate::eval::table::{IndexBuffer, KeyTable};
use crate::ir::program::{Member, Node};
use crate::ir::syntax::Ty;
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;
use crate::plan::types::copied;
use crate::plan::typing::Slot;

/// The place index, parallel state vectors and record copies use one allocation history.
pub(super) trait RecordBuffer: Slot<bool> + Slot<Record> + Slot<Vec<Place>> {
    fn intern_place(&mut self, table: &mut PlaceTable, p: Place) -> Result<usize, Stop>;
    fn blank(&mut self) -> Result<Record, Stop>;
    fn duplicate(&mut self, record: &Record) -> Result<Record, Stop>;
    fn materialize(&mut self, record: &Record, source: &Record) -> Result<Record, Stop>;
    fn schedule(&mut self, later: &mut IdSet, id: usize) -> Result<bool, Stop>;
}

impl RecordBuffer for Direct {
    fn intern_place(&mut self, table: &mut PlaceTable, p: Place) -> Result<usize, Stop> {
        Ok(table.add(p))
    }

    fn blank(&mut self) -> Result<Record, Stop> {
        Ok(Record::empty())
    }

    fn duplicate(&mut self, record: &Record) -> Result<Record, Stop> {
        Ok(record.copy())
    }

    fn materialize(&mut self, record: &Record, source: &Record) -> Result<Record, Stop> {
        Ok(copied(record.try_copy_from(source, self)))
    }

    fn schedule(&mut self, later: &mut IdSet, id: usize) -> Result<bool, Stop> {
        Ok(later.insert(id))
    }
}

impl<M: Storage> RecordBuffer for M {
    fn intern_place(&mut self, table: &mut PlaceTable, p: Place) -> Result<usize, Stop> {
        table.try_add(p, self)
    }

    fn blank(&mut self) -> Result<Record, Stop> {
        Record::try_empty(self)
    }

    fn duplicate(&mut self, record: &Record) -> Result<Record, Stop> {
        record.try_copy(self)
    }

    fn materialize(&mut self, record: &Record, source: &Record) -> Result<Record, Stop> {
        record.try_copy_from(source, self)
    }

    fn schedule(&mut self, later: &mut IdSet, id: usize) -> Result<bool, Stop> {
        later.try_insert(id, self)
    }
}

/// The outcome table and missing operands belong to the same run as the records they read.
pub(super) trait ReadBuffer: RecordBuffer + Slot<Place> {
    fn operand(&mut self, world: &mut World, p: Place) -> Result<Rep, Halt>;
    fn provide(&mut self, reps: &mut ReadReps, p: Place, rep: Rep) -> Result<(), Stop>;
}

impl ReadBuffer for Direct {
    fn operand(&mut self, world: &mut World, p: Place) -> Result<Rep, Halt> {
        world.rep(p, self)
    }

    fn provide(&mut self, reps: &mut ReadReps, p: Place, rep: Rep) -> Result<(), Stop> {
        reps.give(p, rep);
        Ok(())
    }
}

impl<M: Storage> ReadBuffer for M {
    fn operand(&mut self, world: &mut World, p: Place) -> Result<Rep, Halt> {
        let id = world.try_rule_id(p, self)?;
        if !world.finished[id] {
            return Err(Halt::Need(p));
        }
        allocated(world.table.record(id).rep.try_copy(self))
    }

    fn provide(&mut self, reps: &mut ReadReps, p: Place, rep: Rep) -> Result<(), Stop> {
        reps.try_give(p, rep, self)
    }
}

/// A run replays the operands of earlier attempts before it asks for more.
pub(super) trait RunBuffer: ReadBuffer + DispatchBuffer {
    fn start_reads(&mut self, followed: Followed) -> Result<ReadReps, Stop>;
    fn snapshot(&mut self, places: &[Place]) -> Result<Vec<Place>, Stop>;
    fn extend_places(&mut self, into: &mut Vec<Place>, more: &[Place]) -> Result<(), Stop>;
}

impl RunBuffer for Direct {
    fn start_reads(&mut self, followed: Followed) -> Result<ReadReps, Stop> {
        Ok(ReadReps::with_followed(followed))
    }

    fn snapshot(&mut self, places: &[Place]) -> Result<Vec<Place>, Stop> {
        Ok(places.to_vec())
    }

    fn extend_places(&mut self, into: &mut Vec<Place>, more: &[Place]) -> Result<(), Stop> {
        into.extend_from_slice(more);
        Ok(())
    }
}

impl<M: Storage> RunBuffer for M {
    fn start_reads(&mut self, followed: Followed) -> Result<ReadReps, Stop> {
        ReadReps::try_with_followed(followed, self)
    }

    fn snapshot(&mut self, places: &[Place]) -> Result<Vec<Place>, Stop> {
        crate::plan::types::copy_slice(places, self)
    }

    fn extend_places(&mut self, into: &mut Vec<Place>, more: &[Place]) -> Result<(), Stop> {
        let count = match into.len().checked_add(more.len()) {
            Some(n) => n,
            None => return Err(Stop::Layout),
        };
        storage::reserve(self, into, count)?;
        into.extend_from_slice(more);
        Ok(())
    }
}

/// A projection of an unknown instance reads both this round and the preceding round.
pub(super) trait ProjectionBuffer: RunBuffer + IndexBuffer + FrameBuffer {
    fn possible_row(&mut self, heap: &mut Heap) -> Result<usize, Stop>;
}

impl ProjectionBuffer for Direct {
    fn possible_row(&mut self, heap: &mut Heap) -> Result<usize, Stop> {
        Ok(row_path(heap))
    }
}

impl<M: Storage> ProjectionBuffer for M {
    fn possible_row(&mut self, heap: &mut Heap) -> Result<usize, Stop> {
        heap.try_path_push(0, Seg::Position(0), self)
    }
}

/// All operands, saved records, and links of a round share the caller's storage.
pub(super) trait RoundBuffer:
    ProjectionBuffer
    + SupplyBuffer
    + MapBuffer
    + Slot<Reached>
    + Slot<(usize, Option<Place>)>
    + Slot<Way>
    + Slot<Walk>
    + PathBuffer
    + VisitBuffer
    + Slot<KnownPath>
    + Slot<Found>
    + TableBuffer<Place>
    + DimensionBuffer
    + Slot<usize>
    + SearchBuffer
    + Slot<NamedUnit>
    + Slot<Rep>
    + Slot<Option<Link>>
{
}
impl RoundBuffer for Direct {}
impl<M: Storage> RoundBuffer for M {}

/// Collect step reads in first-use order, including places already interned by other rules.
fn try_insert_ids<M: RecordBuffer>(
    world: &mut World,
    ps: &[Place],
    into: &mut IdSet,
    host: &mut M,
) -> Result<(), Halt> {
    let mut i = 0;
    while i < ps.len() {
        world.try_insert_id(ps[i], into, host)?;
        i += 1;
    }
    Ok(())
}

fn try_rule_inputs<M: RecordBuffer + IndexBuffer>(
    world: &mut World,
    a: &AResult,
    host: &mut M,
) -> Result<(Rep, IdSet, Elems), Halt> {
    let rep = allocated(a.rep.try_copy(host))?;
    let mut reads = allocated(IdSet::try_new(host))?;
    try_insert_ids(world, &a.reads, &mut reads, host)?;
    let el = Elems {
        elems: allocated(IdSet::try_new(host))?,
        families: allocated(IdSet::try_new(host))?,
    };
    Ok((rep, reads, el))
}

/// Follow a cached path from the root or the nearest known prefix.
fn try_walk<
    M: RecordBuffer
        + IndexBuffer
        + ApplicationBuffer
        + FrameBuffer
        + Slot<Reached>
        + Slot<(usize, Option<Place>)>
        + Slot<Way>
        + Slot<Walk>
        + PathBuffer,
>(
    world: &mut World,
    heap: &mut Heap,
    path: usize,
    host: &mut M,
) -> Result<usize, Halt> {
    world.room(heap)?;
    if world.walk_index.get(0, 0).is_none() {
        let root = allocated(host.instance(heap, world.ctx.program.root, 0, Vec::new()))?;
        let first = Walk {
            state: Some((root, 0)),
            lists: 0,
        };
        allocated(host.register(&mut world.walk_index, 0, world.walks.len()))?;
        allocated(host.store(&mut world.walks, first))?;
    }
    let (mut k, steps) = allocated(ascend_to_known(heap, &world.walk_index, 0, path, host))?;
    let mut i = steps.len();
    while i > 0 {
        i -= 1;
        world.room(heap)?;
        let (p, before, s) = steps[i];
        let next = world.walk_step(heap, k, before, s, host)?;
        k = world.walks.len();
        allocated(host.register(&mut world.walk_index, p, k))?;
        allocated(host.store(&mut world.walks, next))?;
    }
    Ok(k)
}

fn try_row_children<
    M: RecordBuffer
        + IndexBuffer
        + ApplicationBuffer
        + FrameBuffer
        + Slot<Reached>
        + Slot<(usize, Option<Place>)>,
>(
    world: &mut World,
    heap: &mut Heap,
    s: &Reached,
    l: usize,
    k: Option<usize>,
    host: &mut M,
) -> Result<Vec<Reached>, Halt> {
    let mut out = Vec::new();
    let lp = match allocated(world.try_rows_place(heap, s.instance, l, host))? {
        Some(p) => p,
        None => return Ok(out),
    };
    let r = world.try_recall(lp, host)?;
    let lid = world.try_rule_id(lp, host)?;
    let base = instance_path(heap, s.instance);
    let key = allocated(host.extend(heap, base, Seg::Label(l)))?;
    let mut need = None;
    let mut i = 0;
    while need.is_none() && i < r.elems.items.len() {
        room(out.len())?;
        match world.try_forced_insts(heap, r.elems.items[i], host) {
            Ok(fs) => {
                world.rows_of_element(heap, s, RowsAt { lid, key, k }, &fs, &mut out, host)?
            }
            Err(q) => need = Some(q),
        }
        i += 1;
    }
    match need {
        Some(q) => Err(q),
        None => Ok(out),
    }
}

fn try_app_children<
    M: RecordBuffer + IndexBuffer + ApplicationBuffer + FrameBuffer + Slot<Reached>,
>(
    world: &mut World,
    heap: &mut Heap,
    s: &Reached,
    n: usize,
    host: &mut M,
) -> Result<Vec<Reached>, Halt> {
    let mut out = Vec::new();
    let d = instance_definition(heap, s.instance);
    let (owner, e) = match world.ctx.application(d, n) {
        Some(x) => x,
        None => return Ok(out),
    };
    let frame = allocated(host.frame(heap, s.instance, owner))?;
    let p = Place { frame, expr: e };
    let r = world.try_recall(p, host)?.rep;
    let base = instance_path(heap, s.instance);
    let path = allocated(host.extend(heap, base, Seg::Application(n)))?;
    let js = allocated(try_insts_of(heap, &r, host))?;
    let pid = world.try_rule_id(p, host)?;
    matching_applications(heap, s, path, &js, pid, &mut out, host)?;
    Ok(out)
}

fn matching_applications<M: IndexBuffer + Slot<Reached>>(
    heap: &Heap,
    s: &Reached,
    path: usize,
    js: &[usize],
    pid: usize,
    out: &mut Vec<Reached>,
    host: &mut M,
) -> Result<(), Halt> {
    let mut i = 0;
    while i < js.len() {
        if instance_path(heap, js[i]) == path {
            let mut reads = allocated(s.reads.try_copy(host))?;
            allocated(reads.try_insert(pid, host))?;
            allocated(host.store(
                out,
                Reached {
                    instance: js[i],
                    reads,
                },
            ))?;
        }
        i += 1;
    }
    Ok(())
}

fn try_step_of<M: ProjectionBuffer>(
    world: &mut World,
    heap: &mut Heap,
    id: usize,
    pi: Place,
    followed: Followed,
    host: &mut M,
) -> Result<AResult, Halt> {
    match world.try_late_operand(pi, host)? {
        Some((op, l, rep)) => world.late_project(heap, op, l, &rep, host),
        None => try_astep(world, heap, id, pi, followed, host),
    }
}

fn try_astep<M: RunBuffer>(
    world: &mut World,
    heap: &mut Heap,
    id: usize,
    pi: Place,
    followed: Followed,
    host: &mut M,
) -> Result<AResult, Halt> {
    let mut reps = allocated(host.start_reads(followed))?;
    // what the earlier runs needed: `ensure` computed every one of them before this run
    let asked = allocated(host.snapshot(&world.asked[id]))?;
    let missing = try_give_reps(world, &asked, &mut reps, host)?;
    if !missing.is_empty() {
        panic!(
            "BUG: a place that an earlier run of an abstract step needed has its record \
             when the step runs again, not ({}, {})",
            missing[0].frame, missing[0].expr
        );
    }
    run_astep(world, heap, id, pi, reps, host)
}

/// Runs the abstract step until it has the sets of outcomes of every place it reads: after each
/// run the sets of the places it needed are given, or those without a record are needed first.
fn run_astep<M: RunBuffer>(
    world: &mut World,
    heap: &mut Heap,
    id: usize,
    pi: Place,
    first: ReadReps,
    host: &mut M,
) -> Result<AResult, Halt> {
    let mut reps = first;
    let mut out = None;
    while out.is_none() {
        let mut more = Vec::new();
        world.runs = world.runs.saturating_add(1);
        #[cfg(test)]
        {
            world.runs_now[id] += 1;
            world.runs_at[id] = world.runs_at[id].max(world.runs_now[id]);
        }
        let run = host.dispatch(world.ctx, heap, &reps, pi, &mut more);
        match run {
            Ok(r) => {
                room(heap.cells.len())?;
                out = Some(r);
            }
            Err(Halt::Stop(s)) => return Err(Halt::Stop(s)),
            Err(Halt::Need(q)) => {
                room(heap.cells.len())?;
                room(more.len())?;
                let mut needed = Vec::new();
                allocated(host.store(&mut needed, q))?;
                allocated(host.extend_places(&mut needed, &more))?;
                #[cfg(test)]
                world.note_asked(id, &needed);
                allocated(host.extend_places(&mut world.asked[id], &needed))?;
                let missing = try_give_reps(world, &needed, &mut reps, host)?;
                if !missing.is_empty() {
                    world.wanted = allocated(host.snapshot(&missing[1..]))?;
                    return Err(Halt::Need(missing[0]));
                }
            }
        }
    }
    match out {
        Some(r) => Ok(r),
        None => panic!("BUG: the abstract step ends"),
    }
}

/// Give the finished operands in order and retain the other places for the next run.
fn try_give_reps<M: ReadBuffer>(
    world: &mut World,
    places: &[Place],
    reps: &mut ReadReps,
    host: &mut M,
) -> Result<Vec<Place>, Halt> {
    let mut missing = Vec::new();
    let mut i = 0;
    while i < places.len() {
        if !world.try_give_rep(places[i], reps, host)? {
            allocated(host.store(&mut missing, places[i]))?;
        }
        i += 1;
    }
    Ok(missing)
}

/// Which world: that of the requests that widen the request of the context (`query`), or that of
/// the requests a plan may accept, of a context whose request supplies nothing (`required`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Widening,
    Accepting,
}

/// An instance that `AInstanceAt` may reach, with the places that its last step reads.
pub struct Reached {
    pub instance: usize,
    pub reads: IdSet,
}

/// A walk along a path (`AInstanceAt`): the instance at it, with the way to it (an id of `Ways`),
/// and the way of the reads of `UnitReads.list` on it (the lists of rows read before each row of
/// the path). There is at most one instance at a path, by one way.
pub(super) struct Walk {
    state: Option<(usize, usize)>,
    lists: usize,
}

/// The world: the context, which world, and the records.
pub struct World<'c> {
    pub ctx: Ctx<'c>,
    pub kind: Kind,
    pub table: PlaceTable,
    /// Per place id: its record in the table is that of the place.
    finished: Vec<bool>,
    /// Per place id: its computation is under way (it is on the stack of `ensure` and was
    /// advanced).
    waiting: Vec<bool>,
    /// Per place id, in the accepting world: its record of the round before, empty when there is
    /// none; and whether a record of this round differs from it.
    prev: Vec<Record>,
    changed: bool,
    /// The places that every round of the demand under way computes: the one asked for, and in the
    /// accepting world those of the rounds before and those read late.
    later: IdSet,
    /// The places whose records this round of `ensure` computed.
    made: Vec<usize>,
    /// Per place id whose record is not computed yet: the places the earlier runs of its abstract
    /// step needed, in order.
    asked: Vec<Vec<Place>>,
    /// The places the last run of an abstract step, or of a rule over every element of a list, needed
    /// after the one it gave as `Err`, without a record yet: for `ensure` to compute next.
    wanted: Vec<Place>,
    /// The runs of the abstract step, and the sets of outcomes given to them: what the query
    /// costs, counted, saturating at `usize::MAX` (they only measure the cost, so they never
    /// overflow).
    pub runs: usize,
    pub gives: usize,
    /// The most entries a stack of `ensure` held (tests).
    #[cfg(test)]
    pub stack_peak: usize,
    /// Per place id: the most entries `asked` held, and whether a place was put on it twice
    /// (tests).
    #[cfg(test)]
    pub asked_peak: Vec<usize>,
    #[cfg(test)]
    pub asked_twice: bool,
    /// Per place id: the most runs of its abstract step in one round, and its runs in this round
    /// (tests).
    #[cfg(test)]
    pub runs_at: Vec<usize>,
    #[cfg(test)]
    runs_now: Vec<usize>,
    /// The places needed and not computed yet (`ensure`).
    stack: NeedStack,
    /// What is known of the paths met.
    pub paths: Paths,
    /// What is found of the paths that supplied values name, and the entries of the places read on
    /// them (`follow_alone`).
    named: NamedPaths,
    met: Memo,
    /// The places read on the ways to instances.
    pub ways: Ways,
    /// (path, 0, 0) to the walk along it in `walks`.
    walk_index: PathIndex,
    walks: Vec<Walk>,
    /// (definition, label, 0) of a member to its global reads in `global_sets`.
    globals: KeyTable,
    global_sets: Vec<IdSet>,
}

/// The expression is the `given` of the member `l` with no fallback.
fn given_without_fallback(ctx: Ctx, expr: usize, l: usize) -> bool {
    match &ctx.program.exprs.nodes[expr] {
        Node::Given(x, None) => *x == l,
        _ => false,
    }
}

/// The member `l` of a definition is a `given` of its own key with no fallback.
fn member_without_fallback(ctx: Ctx, d: usize, l: usize) -> bool {
    match ctx.member(d, l) {
        Some(m) => given_without_fallback(ctx, m.expr, l),
        None => false,
    }
}

/// Add instances reached to a list, in order.
fn try_push_reached<M: IndexBuffer + Slot<Reached>>(
    into: &mut Vec<Reached>,
    add: &[Reached],
    host: &mut M,
) -> Result<(), Stop> {
    let mut i = 0;
    while i < add.len() {
        let reads = add[i].reads.try_copy(host)?;
        host.store(
            into,
            Reached {
                instance: add[i].instance,
                reads,
            },
        )?;
        i += 1;
    }
    Ok(())
}

#[cfg(test)]
thread_local! {
    static WALK_SEEN: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

/// The most steps and instances of a global walk on the thread (tests), and reset.
#[cfg(test)]
pub(crate) fn take_walk_seen() -> (usize, usize) {
    WALK_SEEN.with(|c| c.replace((0, 0)))
}

/// A global walk (`World::global_reads`): the instances reached, in order, with an index; per
/// instance the size places and lists of rows it reads; and the steps (parent, child, the places the
/// step reads).
struct GlobalWalk {
    insts: Vec<usize>,
    index: KeyTable,
    own: Vec<IdSet>,
    steps: Vec<(usize, usize, IdSet)>,
}

/// The steps from the instance `k` of a global walk to its children, each added once, with the
/// places the step reads.
fn try_global_steps<M: IndexBuffer + Slot<(usize, usize, IdSet)>>(
    k: usize,
    children: &[Reached],
    gw: &mut GlobalWalk,
    host: &mut M,
) -> Result<(), Stop> {
    let mut c = 0;
    while c < children.len() {
        let child = children[c].instance;
        let x = match gw.index.get((child, 0, 0)) {
            Some(x) => x,
            None => {
                let x = gw.insts.len();
                host.remember(&mut gw.index, (child, 0, 0), x)?;
                host.store(&mut gw.insts, child)?;
                x
            }
        };
        let reads = children[c].reads.try_copy(host)?;
        host.store(&mut gw.steps, (k, x, reads))?;
        c += 1;
    }
    Ok(())
}

/// The own places of every instance of a global walk, added to `out`, and per instance whether it
/// has one.
fn try_own_reads<M: IndexBuffer + Slot<bool>>(
    own: &[IdSet],
    out: &mut IdSet,
    host: &mut M,
) -> Result<Vec<bool>, Stop> {
    let mut wanted: Vec<bool> = Vec::new();
    let mut k = 0;
    while k < own.len() {
        host.store(&mut wanted, !own[k].is_empty())?;
        out.try_insert_all(&own[k], host)?;
        k += 1;
    }
    Ok(wanted)
}

/// Mark in `wanted` every instance of a global walk with a step to one that is marked: the
/// instances on a way to one that reads a size or a list.
fn want_parents(steps: &[(usize, usize, IdSet)], wanted: &mut [bool]) {
    let mut changed = true;
    while changed {
        changed = false;
        let mut s = 0;
        while s < steps.len() {
            if wanted[steps[s].1] && !wanted[steps[s].0] {
                wanted[steps[s].0] = true;
                changed = true;
            }
            s += 1;
        }
    }
}

/// The places that the steps of a global walk to a wanted instance read, added to `out`.
fn try_step_reads<M: IndexBuffer>(
    steps: &[(usize, usize, IdSet)],
    wanted: &[bool],
    out: &mut IdSet,
    host: &mut M,
) -> Result<(), Stop> {
    let mut s = 0;
    while s < steps.len() {
        if wanted[steps[s].1] {
            out.try_insert_all(&steps[s].2, host)?;
        }
        s += 1;
    }
    Ok(())
}

/// The elements of a value that is a list or a table (none of another value).
fn add_elements<M: RowBuffer + IndexBuffer>(
    heap: &mut Heap,
    v: usize,
    el: &mut Elems,
    host: &mut M,
) -> Result<(), Halt> {
    let n = list_len(heap, v).unwrap_or(0);
    let mut j = 0;
    loop {
        if j >= n {
            return Ok(());
        }
        room(heap.cells.len())?;
        let thunk = allocated(try_element(heap, v, j, host))?;
        allocated(el.elems.try_insert(thunk, host))?;
        j += 1;
    }
}

/// The elements of a list whose condition `find` reads: their thunks, the sets of their condition
/// places, and whether each may be forced.
struct Conditions {
    ts: Vec<usize>,
    reps: Vec<Rep>,
    forced: Vec<bool>,
}

/// The elements of every list of a set of outcomes.
fn add_list_elements<M: RowBuffer + IndexBuffer>(
    heap: &mut Heap,
    rep: &Rep,
    el: &mut Elems,
    host: &mut M,
) -> Result<(), Halt> {
    let ls = rep.lists();
    let mut k = 0;
    loop {
        if k >= ls.len() {
            return Ok(());
        }
        add_elements(heap, ls[k], el, host)?;
        k += 1;
    }
}

/// Rows of a list at a position: the place id of the list, its key, and the position (any
/// position for none).
#[derive(Clone, Copy)]
struct RowsAt {
    lid: usize,
    key: usize,
    k: Option<usize>,
}

/// A member is a `given` list of rows of a definition from which a way leads to a unit (`leads`).
fn leads_rows(ctx: Ctx, m: &Member, leads: &[bool]) -> bool {
    match Ctx::row_definition(&m.ty) {
        Some(f) => f < leads.len() && leads[f] && ctx.is_given(m),
        None => false,
    }
}

/// The member at the index `mi` of the definition `def`: its label, whether it is a `given` list of
/// rows of a definition from which a way leads to a unit (`leads_rows`), and whether it is the
/// first member of its label.
fn member_at(ctx: Ctx, def: usize, mi: usize, leads: &[bool]) -> (usize, bool, bool) {
    let dm = match ctx.definition(def) {
        Some(dm) => dm,
        None => panic!("BUG: a member index is of a definition of the program"),
    };
    let label = dm.members[mi].label;
    let lead = leads_rows(ctx, &dm.members[mi], leads);
    (label, lead, ctx.is_first_member(def, label, mi))
}

/// The application `n` of the definition `def` applies a definition from which a way leads to a
/// unit (`leads`).
fn applies_lead(ctx: Ctx, def: usize, n: usize, leads: &[bool]) -> bool {
    match ctx.applied_definition(def, n) {
        Some(f) => leads[f],
        None => false,
    }
}

/// The number of members of the definition `def`, none for a definition outside the program.
fn member_count(ctx: Ctx, def: usize) -> usize {
    match ctx.definition(def) {
        Some(dm) => dm.members.len(),
        None => 0,
    }
}

/// A `given` of the type `ty` that the request supplies with `supplied` gets the rows it gives
/// (`GivenRows`), when it is a list of rows and the value is rows.
fn given_rows<M: RowBuffer + IndexBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    supplied: Option<usize>,
    ty: &Ty,
    step: &Rep,
    el: &mut Elems,
    host: &mut M,
) -> Result<(), Halt> {
    let rows = match supplied {
        Some(rv) => matches!(ctx.request.values[rv], ReqVal::Rows(_)),
        None => false,
    };
    if rows && Ctx::row_definition(ty).is_some() {
        add_list_elements(heap, step, el, host)?;
    }
    Ok(())
}

/// The instance is at the position `k` (any position for none) of the list at the key `key`.
fn row_at(heap: &Heap, instance: usize, key: usize, k: Option<usize>) -> bool {
    match heap.cells[instance_path(heap, instance)] {
        Cell::PathPush(before, Seg::Position(x)) => {
            before == key
                && match k {
                    Some(y) => x == y,
                    None => true,
                }
        }
        _ => false,
    }
}

/// The list operand of an expression with a body, and the body (Lean `Expr.bodyOp?`).
pub fn body_op(node: &Node) -> Option<(usize, usize)> {
    match node {
        Node::Map(l, b)
        | Node::Filter(l, b)
        | Node::Sort(l, b, _)
        | Node::Find(l, b)
        | Node::Any(l, b)
        | Node::All(l, b)
        | Node::Sum(l, b, _)
        | Node::Product(l, b) => Some((*l, *b)),
        _ => None,
    }
}

/// The list that an expression picks an element of (Lean `Expr.picksFrom?`).
pub fn picks_from(node: &Node) -> Option<usize> {
    match node {
        Node::First(l) | Node::Last(l) | Node::Find(l, _) => Some(*l),
        Node::Lookup(t, _) => Some(*t),
        _ => None,
    }
}

type NamedUnit = (usize, usize, usize);

/// The units that a request value names where it can be read (`ReqVal.Names`): the factors of its
/// amounts.
fn try_named<M: Slot<usize> + Slot<NamedUnit>>(
    ctx: Ctx,
    rv: usize,
    host: &mut M,
) -> Result<Vec<NamedUnit>, Stop> {
    let amounts = ctx.request.try_amounts(rv, host)?;
    let mut out = Vec::new();
    let mut k = 0;
    while k < amounts.len() {
        if let ReqVal::Amount(_, fs) = &ctx.request.values[amounts[k]] {
            append_named(fs, &mut out, host)?;
        }
        k += 1;
    }
    Ok(out)
}

fn append_named<M: Slot<NamedUnit>>(
    fs: &[crate::eval::request::ReqFactor],
    out: &mut Vec<NamedUnit>,
    host: &mut M,
) -> Result<(), Stop> {
    let mut i = 0;
    while i < fs.len() {
        host.store(out, (fs[i].path, fs[i].measure, fs[i].unit))?;
        i += 1;
    }
    Ok(())
}

/// The instances of the values of a set.
#[cfg(test)]
pub(super) fn insts_of(heap: &Heap, rep: &Rep) -> Vec<usize> {
    match try_insts_of(heap, rep, &mut Direct) {
        Ok(values) => values,
        Err(_) => panic!("BUG: direct storage cannot refuse instance IDs"),
    }
}

pub(super) fn try_insts_of<M: Slot<usize>>(
    heap: &Heap,
    rep: &Rep,
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let values = rep.instances();
    let mut out = Vec::new();
    let mut i = 0;
    while i < values.len() {
        let j = match instance_of_value(heap, values[i]) {
            Some(j) => j,
            None => panic!("BUG: the instances of a set are instance values"),
        };
        host.store(&mut out, j)?;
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

/// The places read by the rule of `pi` whose value the rule puts in its own value (Lean
/// `Place.Flows`).
pub fn flows(ctx: Ctx, heap: &Heap, pi: Place, rho: Place) -> bool {
    let same = rho.frame == pi.frame;
    match &ctx.program.exprs.nodes[pi.expr] {
        Node::Name(_) | Node::Binder(_) => true,
        Node::Given(l, _) => match instance_argument(heap, frame_instance(heap, pi.frame), *l) {
            Some(t) => match pending_place(heap, t) {
                Some(p) => p.frame == rho.frame && p.expr == rho.expr,
                None => false,
            },
            None => false,
        },
        Node::Choose(d, bs, _) => {
            let mut hit = rho.expr == *d;
            let mut i = 0;
            while !hit && i < bs.len() {
                hit = bs[i].value == rho.expr;
                i += 1;
            }
            same && hit
        }
        Node::Append(a, b) | Node::Range(a, b) => same && (rho.expr == *a || rho.expr == *b),
        Node::Filter(l, _) | Node::Sort(l, _, _) | Node::Top(l, _) | Node::Index(l) => {
            same && rho.expr == *l
        }
        Node::Lower(e) | Node::Upper(e) => same && rho.expr == *e,
        Node::Product(_, b) => {
            rho.expr == *b
                && match heap.cells[rho.frame] {
                    Cell::Frame(_, _, binding, parent) => {
                        parent == pi.frame && binding.operator == pi.expr
                    }
                    _ => false,
                }
        }
        _ => false,
    }
}

/// The list whose pending elements the rules of a place read late in the accepting world: that of an
/// unknown element (`Late.MayOut.element`), and the one that a place picks from (`Late.MayOut.pick`).
fn late_list(ctx: Ctx, heap: &Heap, pi: Place) -> Option<Place> {
    match picks_from(&ctx.program.exprs.nodes[pi.expr]) {
        Some(l) => Some(Place {
            frame: pi.frame,
            expr: l,
        }),
        None => element_list(ctx, heap, pi),
    }
}

/// The list that an unknown element is of.
fn element_list(ctx: Ctx, heap: &Heap, pi: Place) -> Option<Place> {
    if !is_element(ctx, heap, pi) {
        return None;
    }
    let k = match &ctx.program.exprs.nodes[pi.expr] {
        Node::Binder(k) => *k,
        _ => return None,
    };
    match frame_binder(heap, pi.frame, k) {
        Some(t) => pending_place(heap, t),
        None => panic!("BUG: a binder is bound in its frame"),
    }
}

/// What a record adds to the elements of a place: its thunks and its families.
struct Elems {
    elems: IdSet,
    families: IdSet,
}

impl Elems {
    fn try_add<M: IndexBuffer>(&mut self, r: &Record, host: &mut M) -> Result<(), Stop> {
        self.elems.try_insert_all(&r.elems, host)?;
        self.families.try_insert_all(&r.families, host)?;
        Ok(())
    }
}

impl<'c> World<'c> {
    /// A world of a context. The accepting world reads the request that supplies nothing, so its
    /// context must have that request.
    pub fn new(ctx: Ctx<'c>, kind: Kind) -> World<'c> {
        copied(Self::try_new(ctx, kind, &mut Direct))
    }

    pub(super) fn try_new<M: IndexBuffer + VisitBuffer + Slot<Way>>(
        ctx: Ctx<'c>,
        kind: Kind,
        host: &mut M,
    ) -> Result<Self, Stop> {
        if kind == Kind::Accepting && !ctx.request.entries.is_empty() {
            panic!("BUG: the accepting world is of the request that supplies nothing");
        }
        let table = PlaceTable::try_new(host)?;
        let later = IdSet::try_new(host)?;
        let met = host.begin_memo(0)?;
        let ways = Ways::try_new(host)?;
        let globals = host.index()?;
        Ok(World {
            ctx,
            kind,
            table,
            finished: Vec::new(),
            waiting: Vec::new(),
            prev: Vec::new(),
            changed: false,
            later,
            made: Vec::new(),
            asked: Vec::new(),
            wanted: Vec::new(),
            runs: 0,
            gives: 0,
            #[cfg(test)]
            stack_peak: 0,
            #[cfg(test)]
            asked_peak: Vec::new(),
            #[cfg(test)]
            asked_twice: false,
            #[cfg(test)]
            runs_at: Vec::new(),
            #[cfg(test)]
            runs_now: Vec::new(),
            stack: NeedStack::new(),
            paths: Paths::new(ctx.program.root),
            named: NamedPaths::new(ctx.program.root),
            met,
            ways,
            walk_index: PathIndex::new(),
            walks: Vec::new(),
            globals,
            global_sets: Vec::new(),
        })
    }

    /// The id of a place in the table, or a stop when the table has no room for one more.
    pub fn id(&mut self, p: Place) -> Result<usize, Stop> {
        self.try_id(p, &mut Direct)
    }

    pub(super) fn try_id<M: RecordBuffer>(
        &mut self,
        p: Place,
        host: &mut M,
    ) -> Result<usize, Stop> {
        storage::room(self.table.len())?;
        let id = host.intern_place(&mut self.table, p)?;
        // Interning adds at most one place. A refusal discards the unfinished world.
        if self.finished.len() < self.table.len() {
            host.store(&mut self.finished, false)?;
            host.store(&mut self.waiting, false)?;
            let empty = host.blank()?;
            host.store(&mut self.prev, empty)?;
            host.store(&mut self.asked, Vec::new())?;
            #[cfg(test)]
            self.asked_peak.push(0);
            #[cfg(test)]
            self.runs_at.push(0);
            #[cfg(test)]
            self.runs_now.push(0);
        }
        Ok(id)
    }

    /// `id`, for a rule of the query.
    pub fn rule_id(&mut self, p: Place) -> Result<usize, Halt> {
        self.try_rule_id(p, &mut Direct)
    }

    fn try_rule_id<M: RecordBuffer>(&mut self, p: Place, host: &mut M) -> Result<usize, Halt> {
        allocated(self.try_id(p, host))
    }

    // ---------------------------------------------------------------------------------------
    // Records, on demand

    /// The record of a place, when it is computed.
    fn try_recall<M: RecordBuffer>(&mut self, p: Place, host: &mut M) -> Result<Record, Halt> {
        let id = self.try_rule_id(p, host)?;
        if !self.finished[id] {
            return Err(Halt::Need(p));
        }
        allocated(self.copy_record(id, host))
    }

    fn copy_record<M: RecordBuffer>(&self, id: usize, host: &mut M) -> Result<Record, Stop> {
        let r = self.table.record(id);
        if r.shared {
            host.materialize(r, self.table.record(r.reads.items[0]))
        } else {
            host.duplicate(r)
        }
    }

    /// The source must have finished in this world. Only a fixed, identical
    /// list can forward its elements through a single local name.
    fn share_elements(&self, pi: Place, rep: &Rep, reads: &IdSet) -> bool {
        if self.kind != Kind::Widening
            || !matches!(self.ctx.program.exprs.nodes[pi.expr], Node::Name(_))
            || reads.items.len() != 1
            || rep.lists().len() != 1
        {
            return false;
        }
        let source = reads.items[0];
        if !self.finished[source] {
            return false;
        }
        let producer = self.table.record(source);
        let lists = producer.rep.lists();
        !producer.shared && lists.len() == 1 && lists[0] == rep.lists()[0]
    }

    /// Only a changing list needs its element and family sets in these rules.
    fn try_top_record<M: RecordBuffer>(
        &mut self,
        p: Place,
        host: &mut M,
    ) -> Result<Option<Record>, Halt> {
        let id = self.try_rule_id(p, host)?;
        if !self.finished[id] {
            return Err(Halt::Need(p));
        }
        let record = self.table.record(id);
        if record.rep.is_top() {
            Ok(Some(allocated(host.duplicate(record))?))
        } else {
            Ok(None)
        }
    }

    /// The record of a place that the round before computed, empty when it did not: a late read of
    /// the accepting world. This round computes the place too.
    fn try_late<M: RecordBuffer>(&mut self, p: Place, host: &mut M) -> Result<Record, Halt> {
        let id = self.try_rule_id(p, host)?;
        allocated(host.schedule(&mut self.later, id))?;
        allocated(host.duplicate(&self.prev[id]))
    }

    /// The set of outcomes of a place, when it is computed.
    fn rep<M: RecordBuffer>(&mut self, p: Place, host: &mut M) -> Result<Rep, Halt> {
        Ok(self.try_recall(p, host)?.rep)
    }

    /// Every read of the record of a place id, those along its ways included.
    pub fn reads_of(&self, id: usize) -> IdSet {
        copied(self.try_reads_of(id, &mut Direct))
    }

    pub(super) fn try_reads_of<M: IndexBuffer>(
        &self,
        id: usize,
        host: &mut M,
    ) -> Result<IdSet, Stop> {
        let r = self.table.record(id);
        let mut reads = r.reads.try_copy(host)?;
        self.ways.try_places(&r.ways, &mut reads, host)?;
        Ok(reads)
    }

    /// One move of the demand for a place id: its record.
    fn advance<M: RoundBuffer>(
        &mut self,
        heap: &mut Heap,
        id: usize,
        host: &mut M,
    ) -> Result<(), Halt> {
        if self.finished[id] {
            return Ok(());
        }
        let r = self.try_compute(heap, id, host)?;
        self.compare(heap, id, &r, host)?;
        allocated(host.store(&mut self.made, id))?;
        self.table.set(id, r);
        self.finished[id] = true;
        self.asked[id] = Vec::new();
        Ok(())
    }

    /// What the record `r` of a place id means for the rounds of the accepting world. Every place
    /// that it reads, and the list whose elements its rules read late, gets its record in this round
    /// too, so that the places a round finishes are closed under what their rules read. And the
    /// round changed something when a late read takes more from `r` than from the record of the round
    /// before.
    fn compare<M: RoundBuffer>(
        &mut self,
        heap: &Heap,
        id: usize,
        r: &Record,
        host: &mut M,
    ) -> Result<(), Halt> {
        if self.kind == Kind::Widening {
            return Ok(());
        }
        let mut reads = allocated(r.reads.try_copy(host))?;
        allocated(self.ways.try_places(&r.ways, &mut reads, host))?;
        allocated(self.later.try_insert_all(&reads, host))?;
        if let Some(lp) = late_list(self.ctx, heap, self.table.place(id)) {
            let l = self.try_rule_id(lp, host)?;
            allocated(host.schedule(&mut self.later, l))?;
        }
        if !Record::same_late(r, &self.prev[id]) {
            self.changed = true;
        }
        Ok(())
    }

    /// Compute the record of a place and of every place it needs. Its id. In the accepting world the
    /// rounds are repeated until a late read takes the same from every record as from that of the round
    /// before. No record loses anything from one round to the next, and the records are sets of ids,
    /// so such a round comes.
    pub fn ensure(&mut self, heap: &mut Heap, p: Place) -> Result<usize, Stop> {
        self.try_ensure(heap, p, &mut Direct)
    }

    fn try_ensure<M: RoundBuffer>(
        &mut self,
        heap: &mut Heap,
        p: Place,
        host: &mut M,
    ) -> Result<usize, Stop> {
        let id0 = self.try_id(p, host)?;
        if self.finished[id0] {
            return Ok(id0);
        }
        if self.stack.top().is_some() {
            panic!("BUG: places are ensured one demand at a time");
        }
        self.later = IdSet::try_new(host)?;
        host.schedule(&mut self.later, id0)?;
        let mut more = true;
        while more {
            more = self.ensure_round(heap, host)?;
        }
        Ok(id0)
    }

    /// One round of `ensure`: the records of the places of `later` and of every place they need, and
    /// whether a record changed, so that the records of the round are computed again.
    fn ensure_round<M: RoundBuffer>(
        &mut self,
        heap: &mut Heap,
        host: &mut M,
    ) -> Result<bool, Stop> {
        self.changed = false;
        self.made = Vec::new();
        self.round_places(heap, host)?;
        let more = self.changed;
        if more {
            self.open_round(host)?;
        }
        Ok(more)
    }

    /// The records of the places of `later`, those that the rules add to it meanwhile included.
    fn round_places<M: RoundBuffer>(&mut self, heap: &mut Heap, host: &mut M) -> Result<(), Stop> {
        let mut k = 0;
        while k < self.later.items.len() {
            let id = self.later.items[k];
            self.round_place(heap, id, host)?;
            k += 1;
        }
        Ok(())
    }

    /// The record of a place id, when this round has none yet.
    fn round_place<M: RoundBuffer>(
        &mut self,
        heap: &mut Heap,
        id: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        if self.finished[id] {
            Ok(())
        } else {
            self.round(heap, id, host)
        }
    }

    /// The records of the last round become those of the round before, and are to be computed again.
    fn open_round<M: RoundBuffer>(&mut self, host: &mut M) -> Result<(), Stop> {
        let mut i = 0;
        while i < self.made.len() {
            let id = self.made[i];
            #[cfg(test)]
            {
                self.runs_now[id] = 0;
            }
            let previous = host.duplicate(self.table.record(id))?;
            self.prev[id] = previous;
            self.finished[id] = false;
            host.schedule(&mut self.later, id)?;
            i += 1;
        }
        Ok(())
    }

    /// Compute the record of a place id and of every place it needs that has none, the places needed
    /// first.
    fn round<M: RoundBuffer>(
        &mut self,
        heap: &mut Heap,
        id0: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        self.stack.try_push(id0, host)?;
        while let Some(top) = self.stack.top() {
            self.round_step(heap, top, host)?;
        }
        Ok(())
    }

    /// One step of a round: the record of the place id on top of the stack, or the places it needs
    /// put on top.
    fn round_step<M: RoundBuffer>(
        &mut self,
        heap: &mut Heap,
        top: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        self.waiting[top] = true;
        match self.advance(heap, top, host) {
            Ok(()) => {
                self.waiting[top] = false;
                self.stack.remove(top);
                Ok(())
            }
            Err(Halt::Stop(s)) => Err(s),
            Err(Halt::Need(q)) => self.push_needs(q, host),
        }
    }

    /// What the world holds leaves indices for the next rule (`storage::room`).
    fn room(&self, heap: &Heap) -> Result<(), Halt> {
        room(heap.cells.len())?;
        room(self.table.len())?;
        room(self.ways.count())
    }

    /// Put the places that a place under way needs on the stack of `ensure`: `q` first, then the
    /// other places the step needs (`wanted`), in order.
    fn push_needs<M: RoundBuffer>(&mut self, q: Place, host: &mut M) -> Result<(), Stop> {
        let mut all = Vec::new();
        host.store(&mut all, q)?;
        host.extend_places(&mut all, &self.wanted)?;
        self.wanted = Vec::new();
        let mut k = all.len();
        while k > 0 {
            k -= 1;
            self.push_need(all[k], host)?;
        }
        Ok(())
    }

    /// Put a place that a place under way needs on top of the stack of `ensure`. A place on the
    /// stack whose computation is not under way is moved to the top, to be computed first, so the
    /// stack holds each place once.
    fn push_need<M: RoundBuffer>(&mut self, q: Place, host: &mut M) -> Result<(), Stop> {
        let qid = self.try_id(q, host)?;
        if self.waiting[qid] {
            panic!(
                "BUG: the places of the world are decided in the order μ, but ({}, {}) needs \
                 itself",
                q.frame, q.expr
            );
        }
        self.stack.try_push(qid, host)?;
        #[cfg(test)]
        if self.stack.len > self.stack_peak {
            self.stack_peak = self.stack.len;
        }
        Ok(())
    }

    /// The record of a place (`ARec.Rep`).
    pub fn record(&mut self, heap: &mut Heap, p: Place) -> Result<Record, Stop> {
        self.try_record(heap, p, &mut Direct)
    }

    pub(super) fn try_record<M: RoundBuffer>(
        &mut self,
        heap: &mut Heap,
        p: Place,
        host: &mut M,
    ) -> Result<Record, Stop> {
        let id = self.try_ensure(heap, p, host)?;
        self.copy_record(id, host)
    }

    /// Each closure visits only the outgoing dependencies. Snapshot them before
    /// meeting other places, which may extend the table.
    pub(super) fn try_dependencies<M: RoundBuffer>(
        &mut self,
        heap: &mut Heap,
        p: Place,
        host: &mut M,
    ) -> Result<(IdSet, IdSet, bool), Stop> {
        let id = self.try_ensure(heap, p, host)?;
        let r = self.table.record(id);
        let reads = r.reads.try_copy(host)?;
        let ways = r.ways.try_copy(host)?;
        Ok((reads, ways, r.global))
    }

    /// Whether the list of a place may change (`World.Changes`): a good place changes exactly when
    /// it may have a `present` source (`FamilyUnobserved.changes`, `World.IsFix`).
    pub(super) fn changes<M: RoundBuffer>(
        &mut self,
        heap: &mut Heap,
        p: Place,
        host: &mut M,
    ) -> Result<bool, Stop> {
        let id = self.try_ensure(heap, p, host)?;
        Ok(self.table.record(id).rep.is_top())
    }

    // ---------------------------------------------------------------------------------------
    // The request of the world

    /// What is known of a path.
    pub fn facts(&mut self, heap: &Heap, path: usize) -> PathFacts {
        self.paths.at(self.ctx, heap, path)
    }

    /// A request of the world may yet supply the member `l` of the instance of a frame
    /// (`World.Supplies`): in the accepting world a member of its definition that a request can
    /// supply, when no argument binds it; in the widening world a member at a key that is open. The
    /// site and `Sealed` read a position only as at least 1, so every key that matches the key is of
    /// a member or none is; with a position `0` some matching key is not one that the request has.
    pub fn supplies(&mut self, heap: &mut Heap, frame: usize, l: usize) -> bool {
        copied(self.try_supplies(heap, frame, l, &mut Direct))
    }

    pub(super) fn try_supplies<M: PathBuffer + ApplicationBuffer>(
        &mut self,
        heap: &mut Heap,
        frame: usize,
        l: usize,
        host: &mut M,
    ) -> Result<bool, Stop> {
        let instance = frame_instance(heap, frame);
        match self.kind {
            Kind::Accepting => Ok(instance_argument(heap, instance, l).is_none()
                && may_supply(self.ctx, instance_definition(heap, instance), l)),
            Kind::Widening => self.key_open(heap, instance, l, host),
        }
    }

    /// A request that widens the request may yet supply a key that the key of the member `l` of an
    /// instance matches.
    fn key_open<M: PathBuffer + ApplicationBuffer>(
        &mut self,
        heap: &mut Heap,
        instance: usize,
        l: usize,
        host: &mut M,
    ) -> Result<bool, Stop> {
        let ctx = self.ctx;
        let path = instance_path(heap, instance);
        let at = self.paths.read_path(ctx, heap, path, host)?;
        let d = match at.site {
            Some(d) => d,
            None => return Ok(false),
        };
        if !may_supply(ctx, d, l) || self.paths.sealed(ctx, heap, path, l) {
            return Ok(false);
        }
        let key = host.extend(heap, path, Seg::Label(l))?;
        Ok(member_without_fallback(ctx, d, l) && (at.zero || ctx.request.lookup(key).is_none()))
    }

    /// What the `given` of the member `l` of the instance of a frame reads may
    /// still change (`World.Unsettled`). It stops when the value that the request supplies
    /// for the member has no room to be walked.
    fn unsettled<
        M: PathBuffer
            + Slot<KnownPath>
            + Slot<usize>
            + SearchBuffer
            + DimensionBuffer
            + ApplicationBuffer,
    >(
        &mut self,
        heap: &mut Heap,
        frame: usize,
        l: usize,
        host: &mut M,
    ) -> Result<bool, Stop> {
        if self.try_supplies(heap, frame, l, host)? {
            return Ok(true);
        }
        let ctx = self.ctx;
        let path = instance_path(heap, frame_instance(heap, frame));
        let key = host.extend(heap, path, Seg::Label(l))?;
        match ctx.request.lookup(key) {
            None => Ok(false),
            Some(rv) => {
                let known = self.known_paths(heap, rv, host)?;
                let member = supplied_member(ctx, heap, frame, l);
                if !try_shape_top(ctx, &known, member, &ctx.request.values[rv], host)? {
                    return Ok(false);
                }
                let mut pending = false;
                let mut i = 0;
                while !pending && i < known.paths.len() {
                    pending = matches!(known.paths[i].class, PathClass::Pending(_, _));
                    i += 1;
                }
                Ok(pending)
            }
        }
    }

    /// What is known of the paths that a request value names, without the instances on them.
    /// It stops when the value has no room to be walked, as the evaluator does before it walks one.
    fn known_paths<M: PathBuffer + Slot<KnownPath> + Slot<usize> + SearchBuffer>(
        &mut self,
        heap: &Heap,
        rv: usize,
        host: &mut M,
    ) -> Result<KnownPaths, Stop> {
        self.ctx.request.try_tree_room(rv, host)?;
        let mut known = KnownPaths::new();
        self.paths
            .know_value(self.ctx, heap, &mut known, rv, host)?;
        Ok(known)
    }

    /// The request value `rv` has the shape of the member `l` of the instance of a frame.
    /// It stops when the value has no room to be walked.
    pub(super) fn try_shape<
        M: PathBuffer + Slot<KnownPath> + Slot<usize> + SearchBuffer + DimensionBuffer,
    >(
        &mut self,
        heap: &Heap,
        frame: usize,
        l: usize,
        rv: usize,
        host: &mut M,
    ) -> Result<bool, Stop> {
        let known = self.known_paths(heap, rv, host)?;
        let member = supplied_member(self.ctx, heap, frame, l);
        try_shape_top(self.ctx, &known, member, &self.ctx.request.values[rv], host)
    }

    /// Reading a unit along a path reads the list of the member `l` of an instance
    /// (`World.RowsRead`).
    fn try_rows_read<M: ApplicationBuffer>(
        &self,
        heap: &mut Heap,
        instance: usize,
        l: usize,
        m_expr: usize,
        host: &mut M,
    ) -> Result<bool, Stop> {
        if instance_argument(heap, instance, l).is_some() {
            return Ok(false);
        }
        let ctx = self.ctx;
        let path = instance_path(heap, instance);
        let key = host.extend(heap, path, Seg::Label(l))?;
        let rows = match ctx.request.lookup(key) {
            Some(rv) => matches!(ctx.request.values[rv], ReqVal::Rows(_)),
            None => false,
        };
        Ok(rows || given_without_fallback(ctx, m_expr, l))
    }

    /// A `given` of a list of rows whose rows the request gives or that has no fallback
    /// (`RowsGiven`): its lists are the rows it makes, so it is no family.
    fn rows_given<M: ApplicationBuffer>(
        &self,
        heap: &mut Heap,
        pi: Place,
        host: &mut M,
    ) -> Result<bool, Stop> {
        let ctx = self.ctx;
        let (l, fb) = match &ctx.program.exprs.nodes[pi.expr] {
            Node::Given(l, fb) => (*l, *fb),
            _ => return Ok(false),
        };
        let instance = frame_instance(heap, pi.frame);
        if instance_argument(heap, instance, l).is_some() {
            return Ok(false);
        }
        let m = match ctx.member(instance_definition(heap, instance), l) {
            Some(m) => m,
            None => return Ok(false),
        };
        if Ctx::row_definition(&m.ty).is_none() {
            return Ok(false);
        }
        let path = instance_path(heap, instance);
        let key = host.extend(heap, path, Seg::Label(l))?;
        let rows = match ctx.request.lookup(key) {
            Some(rv) => matches!(ctx.request.values[rv], ReqVal::Rows(_)),
            None => false,
        };
        Ok(rows || fb.is_none())
    }

    // ---------------------------------------------------------------------------------------
    // AInstanceAt and UnitReads

    /// The instances an element of a list may force to, with the places forcing it reads.
    fn try_forced_insts<M: RecordBuffer + Slot<usize> + Slot<(usize, Option<Place>)>>(
        &mut self,
        heap: &Heap,
        t: usize,
        host: &mut M,
    ) -> Result<Vec<(usize, Option<Place>)>, Halt> {
        let mut out = Vec::new();
        match heap.cells[t] {
            Cell::Ready(v) => {
                if let Some(j) = instance_of_value(heap, v) {
                    allocated(host.store(&mut out, (j, None)))?;
                }
            }
            Cell::Pending(e, f) => {
                let p = Place { frame: f, expr: e };
                let r = self.try_recall(p, host)?.rep;
                let js = allocated(try_insts_of(heap, &r, host))?;
                let mut i = 0;
                while i < js.len() {
                    allocated(host.store(&mut out, (js[i], Some(p))))?;
                    i += 1;
                }
            }
            _ => panic!("BUG: a thunk id is a ready or a pending thunk"),
        }
        Ok(out)
    }

    /// The place of the list of the member `l` of an instance when reading a unit along a path
    /// reads it (`World.RowsRead`).
    fn try_rows_place<M: ApplicationBuffer + FrameBuffer>(
        &self,
        heap: &mut Heap,
        instance: usize,
        l: usize,
        host: &mut M,
    ) -> Result<Option<Place>, Stop> {
        let d = instance_definition(heap, instance);
        Ok(match self.ctx.member(d, l) {
            Some(m) => {
                if self.try_rows_read(heap, instance, l, m.expr, host)? {
                    let frame = host.frame(heap, instance, Some(l))?;
                    Some(Place {
                        frame,
                        expr: m.expr,
                    })
                } else {
                    None
                }
            }
            None => None,
        })
    }

    /// The instances an element of a list may force to that are rows at a position (`at`), each
    /// with the reads of `s`, the list and the place forcing it reads.
    fn rows_of_element<M: RecordBuffer + IndexBuffer + Slot<Reached>>(
        &mut self,
        heap: &mut Heap,
        s: &Reached,
        at: RowsAt,
        fs: &[(usize, Option<Place>)],
        out: &mut Vec<Reached>,
        host: &mut M,
    ) -> Result<(), Halt> {
        let mut j = 0;
        while j < fs.len() {
            if row_at(heap, fs[j].0, at.key, at.k) {
                let mut reads = allocated(s.reads.try_copy(host))?;
                allocated(reads.try_insert(at.lid, host))?;
                let forced = fs[j].1;
                if let Some(p) = forced {
                    self.try_insert_id(p, &mut reads, host)?;
                }
                allocated(host.store(
                    out,
                    Reached {
                        instance: fs[j].0,
                        reads,
                    },
                ))?;
            }
            j += 1;
        }
        Ok(())
    }

    /// One step of a walk, from the walk `k` along the path `before` by the part `s`: an
    /// application, or the position of a row after the label of its list. A label alone, and a
    /// position after no label, have no instance.
    fn walk_step<
        M: RecordBuffer
            + IndexBuffer
            + ApplicationBuffer
            + FrameBuffer
            + Slot<Reached>
            + Slot<(usize, Option<Place>)>
            + Slot<Way>,
    >(
        &mut self,
        heap: &mut Heap,
        k: usize,
        before: usize,
        s: Seg,
        host: &mut M,
    ) -> Result<Walk, Halt> {
        match s {
            Seg::Application(n) => self.app_step(heap, k, n, host),
            Seg::Position(j) => match heap.cells[before] {
                Cell::PathPush(owner, Seg::Label(l)) => match self.walk_index.get(owner, 0) {
                    Some(o) => self.row_step(heap, o, l, j, host),
                    None => panic!("BUG: a walk along a path follows those above it"),
                },
                _ => Ok(self.no_instances(k)),
            },
            Seg::Label(_) => Ok(self.no_instances(k)),
        }
    }

    /// The walk `k` with no instance at its end.
    fn no_instances(&self, k: usize) -> Walk {
        Walk {
            state: None,
            lists: self.walks[k].lists,
        }
    }

    /// The instance that a step from an instance with the way `way` meets, with its way: a step
    /// meets one instance at most.
    fn state_of<M: IndexBuffer + Slot<Way>>(
        &mut self,
        way: usize,
        step: &[Reached],
        host: &mut M,
    ) -> Result<Option<(usize, usize)>, Halt> {
        if step.is_empty() {
            return Ok(None);
        }
        let mut before = allocated(IdSet::try_new(host))?;
        allocated(before.try_insert(way, host))?;
        let next = self.add_way(allocated(step[0].reads.try_copy(host))?, before, host)?;
        Ok(Some((step[0].instance, next)))
    }

    /// A new way, or a stop when there is no room for one more.
    fn add_way<M: Slot<Way>>(
        &mut self,
        own: IdSet,
        before: IdSet,
        host: &mut M,
    ) -> Result<usize, Halt> {
        room(self.ways.count())?;
        allocated(self.ways.try_add(own, before, host))
    }

    /// One application `n` of a walk: the instance at it of the instance at the end of the walk `k`.
    fn app_step<
        M: RecordBuffer + IndexBuffer + ApplicationBuffer + FrameBuffer + Slot<Reached> + Slot<Way>,
    >(
        &mut self,
        heap: &mut Heap,
        k: usize,
        n: usize,
        host: &mut M,
    ) -> Result<Walk, Halt> {
        let lists = self.walks[k].lists;
        let (instance, way) = match self.walks[k].state {
            Some(x) => x,
            None => return Ok(Walk { state: None, lists }),
        };
        let s = Reached {
            instance,
            reads: allocated(IdSet::try_new(host))?,
        };
        let c = try_app_children(self, heap, &s, n, host)?;
        let state = self.state_of(way, &c, host)?;
        Ok(Walk { state, lists })
    }

    /// One row `[label l, position j]` of a walk: the row at it of the instance at the end of the
    /// walk `k`, and the lists of rows read on the way.
    fn row_step<
        M: RecordBuffer
            + IndexBuffer
            + ApplicationBuffer
            + FrameBuffer
            + Slot<Reached>
            + Slot<(usize, Option<Place>)>
            + Slot<Way>,
    >(
        &mut self,
        heap: &mut Heap,
        k: usize,
        l: usize,
        j: usize,
        host: &mut M,
    ) -> Result<Walk, Halt> {
        let lists = self.walks[k].lists;
        let (instance, way) = match self.walks[k].state {
            Some(x) => x,
            None => return Ok(Walk { state: None, lists }),
        };
        let lp = match allocated(self.try_rows_place(heap, instance, l, host))? {
            Some(p) => p,
            None => return Ok(Walk { state: None, lists }),
        };
        let mut own = allocated(IdSet::try_new(host))?;
        self.try_insert_id(lp, &mut own, host)?;
        let s = Reached {
            instance,
            reads: allocated(IdSet::try_new(host))?,
        };
        let c = try_row_children(self, heap, &s, l, Some(j), host)?;
        let state = self.state_of(way, &c, host)?;
        let mut before = allocated(IdSet::try_new(host))?;
        allocated(before.try_insert(lists, host))?;
        allocated(before.try_insert(way, host))?;
        let lists = self.add_way(own, before, host)?;
        Ok(Walk { state, lists })
    }

    /// The id of a place, in a set.
    fn try_insert_id<M: RecordBuffer>(
        &mut self,
        p: Place,
        into: &mut IdSet,
        host: &mut M,
    ) -> Result<(), Halt> {
        let id = self.try_rule_id(p, host)?;
        allocated(host.schedule(into, id))?;
        Ok(())
    }

    /// What reading a unit `(measure, unit)` at a key may read (`UnitReads`), as a way: the places
    /// on the way to an instance at a key that matches it and the size there, and the places on the
    /// way to a row on it and the list of that row.
    fn try_unit_reads_of<
        M: RecordBuffer
            + IndexBuffer
            + ApplicationBuffer
            + FrameBuffer
            + Slot<Reached>
            + Slot<(usize, Option<Place>)>
            + Slot<Way>
            + Slot<Walk>
            + PathBuffer,
    >(
        &mut self,
        heap: &mut Heap,
        key: usize,
        m: usize,
        u: usize,
        host: &mut M,
    ) -> Result<usize, Halt> {
        let w = try_walk(self, heap, key, host)?;
        let expr = self.ctx.size_of_expr(m, u);
        let mut own = allocated(IdSet::try_new(host))?;
        let mut before = allocated(IdSet::try_new(host))?;
        allocated(before.try_insert(self.walks[w].lists, host))?;
        if let Some((instance, way)) = self.walks[w].state {
            self.try_size_read(heap, instance, expr, &mut own, host)?;
            allocated(before.try_insert(way, host))?;
        }
        self.add_way(own, before, host)
    }

    /// The size place `expr` of a unit at an instance, in `own`.
    fn try_size_read<M: RecordBuffer + FrameBuffer>(
        &mut self,
        heap: &mut Heap,
        instance: usize,
        expr: usize,
        own: &mut IdSet,
        host: &mut M,
    ) -> Result<(), Halt> {
        room(heap.cells.len())?;
        let frame = allocated(host.frame(heap, instance, None))?;
        self.try_insert_id(Place { frame, expr }, own, host)
    }

    // ---------------------------------------------------------------------------------------
    // The global reads of `openReads`

    /// The global reads of the `given` of the member `l` of the definition `d` that a request
    /// may yet supply (`OpenRead`), as place ids: what reading a unit that a value of its shape may
    /// name may read. The units are those of `graph::nameable_units`; every one may be named at
    /// every key of its site. So the reads are those of the instances `AInstanceAt` reaches at the
    /// sites of such units, and of the lists of rows on the ways to them.
    pub fn global_reads(&mut self, heap: &mut Heap, d: usize, l: usize) -> Result<IdSet, Stop> {
        self.try_global_reads(heap, d, l, &mut Direct)
    }

    pub(super) fn try_global_reads<M>(
        &mut self,
        heap: &mut Heap,
        d: usize,
        l: usize,
        host: &mut M,
    ) -> Result<IdSet, Stop>
    where
        M: RoundBuffer
            + UnitSites
            + UnitBuffer
            + TableBuffer<Pivot>
            + Slot<IdSet>
            + Slot<(usize, usize, IdSet)>,
    {
        if let Some(k) = self.globals.get((d, l, 0)) {
            return self.global_sets[k].try_copy(host);
        }
        let units = try_nameable_units(self.ctx, d, l, host)?;
        let out = if units.is_empty() {
            IdSet::try_new(host)?
        } else {
            self.try_unit_places(heap, &units, host)?
        };
        self.try_keep_globals(d, l, &out, host)?;
        Ok(out)
    }

    /// Keep the global reads of the member for later visits.
    fn try_keep_globals<M: IndexBuffer + Slot<IdSet>>(
        &mut self,
        d: usize,
        l: usize,
        out: &IdSet,
        host: &mut M,
    ) -> Result<(), Stop> {
        storage::room(self.global_sets.len())?;
        host.remember(&mut self.globals, (d, l, 0), self.global_sets.len())?;
        let copy = out.try_copy(host)?;
        host.store(&mut self.global_sets, copy)
    }

    /// What reading a unit of `units` at a key of its site may read: the places of the global walk
    /// on a way to an instance that reads a size or a list, and those sizes and lists.
    fn try_unit_places<M: RoundBuffer + UnitSites + Slot<IdSet> + Slot<(usize, usize, IdSet)>>(
        &mut self,
        heap: &mut Heap,
        units: &[(usize, usize, usize)],
        host: &mut M,
    ) -> Result<IdSet, Stop> {
        let ctx = self.ctx;
        let (edges, mut targets) = host.unit_sites(ctx)?;
        mark_units(&mut targets, units);
        let leads = leads_to(&edges, targets);
        // every instance AInstanceAt reaches, with the reads of each step to it
        storage::room(heap.cells.len())?;
        let root = host.instance(heap, ctx.program.root, 0, Vec::new())?;
        let mut gw = GlobalWalk {
            insts: Vec::new(),
            index: host.index()?,
            own: Vec::new(),
            steps: Vec::new(),
        };
        host.store(&mut gw.insts, root)?;
        IndexBuffer::remember(host, &mut gw.index, (root, 0, 0), 0)?;
        self.try_global_walk(heap, units, &leads, &mut gw, host)?;
        #[cfg(test)]
        WALK_SEEN.with(|c| {
            let (st, ins) = c.get();
            c.set((st.max(gw.steps.len()), ins.max(gw.insts.len())));
        });
        let mut out = IdSet::try_new(host)?;
        let mut wanted = try_own_reads(&gw.own, &mut out, host)?;
        want_parents(&gw.steps, &mut wanted);
        try_step_reads(&gw.steps, &wanted, &mut out, host)?;
        Ok(out)
    }

    /// Every instance of a global walk, from its root: its children, its own places and
    /// the steps to its children.
    fn try_global_walk<M: RoundBuffer + Slot<IdSet> + Slot<(usize, usize, IdSet)>>(
        &mut self,
        heap: &mut Heap,
        units: &[(usize, usize, usize)],
        leads: &[bool],
        gw: &mut GlobalWalk,
        host: &mut M,
    ) -> Result<(), Stop> {
        let mut k = 0;
        while k < gw.insts.len() {
            storage::room(gw.steps.len())?;
            let i = gw.insts[k];
            let (children, mine) = self.global_step(heap, i, units, leads, host)?;
            host.store(&mut gw.own, mine)?;
            try_global_steps(k, &children, gw, host)?;
            k += 1;
        }
        Ok(())
    }

    /// The children and the own places of one instance of a global walk (`global_children`), with
    /// every record they need computed first.
    fn global_step<M: RoundBuffer>(
        &mut self,
        heap: &mut Heap,
        i: usize,
        units: &[(usize, usize, usize)],
        leads: &[bool],
        host: &mut M,
    ) -> Result<(Vec<Reached>, IdSet), Stop> {
        let mut out = None;
        while out.is_none() {
            let mut mine = IdSet::try_new(host)?;
            match self.try_global_children(heap, i, units, leads, &mut mine, host) {
                Ok(children) => out = Some((children, mine)),
                Err(Halt::Stop(s)) => return Err(s),
                Err(Halt::Need(q)) => {
                    self.try_ensure(heap, q, host)?;
                }
            }
        }
        match out {
            Some(x) => Ok(x),
            None => panic!("BUG: a step of a global walk is made"),
        }
    }

    /// The instances one part below an instance `i` that `AInstanceAt` reaches (at its
    /// applications, and at the rows of its lists of rows that reading a unit reads), and in
    /// `mine` the size places of the units `units` at `i` and the lists of rows on a way to them
    /// (`UnitReads.size`, `.list`; `leads` per definition: a way leads from it to a unit).
    fn try_global_children<M: RoundBuffer>(
        &mut self,
        heap: &mut Heap,
        i: usize,
        units: &[(usize, usize, usize)],
        leads: &[bool],
        mine: &mut IdSet,
        host: &mut M,
    ) -> Result<Vec<Reached>, Halt> {
        self.room(heap)?;
        let def = instance_definition(heap, i);
        // an instance that AInstanceAt reaches is at a site of its definition
        self.site_sizes(heap, i, def, units, mine, host)?;
        let s = Reached {
            instance: i,
            reads: allocated(IdSet::try_new(host))?,
        };
        let mut children: Vec<Reached> = Vec::new();
        // AInstanceAt.app
        self.global_apps(heap, def, &s, leads, &mut children, host)?;
        // UnitReads.list and AInstanceAt.row
        let rows = self.global_member_rows(heap, i, def, leads, mine, host)?;
        allocated(try_push_reached(&mut children, &rows, host))?;
        Ok(children)
    }

    /// The rows of the members of the definition `def` of an instance `i`
    /// (`global_rows`).
    fn global_member_rows<M: RoundBuffer>(
        &mut self,
        heap: &mut Heap,
        i: usize,
        def: usize,
        leads: &[bool],
        mine: &mut IdSet,
        host: &mut M,
    ) -> Result<Vec<Reached>, Halt> {
        let mut children: Vec<Reached> = Vec::new();
        let count = member_count(self.ctx, def);
        let mut mi = 0;
        while mi < count {
            self.room(heap)?;
            room(children.len())?;
            let c = self.global_rows(heap, i, mi, leads, mine, host)?;
            allocated(try_push_reached(&mut children, &c, host))?;
            mi += 1;
        }
        Ok(children)
    }

    /// The instances at the applications of the definition `def` of an instance `s`
    /// (`AInstanceAt.app`) whose applied definition leads to a unit (`leads`), added to
    /// `children`. The place of an application whose definition leads to no unit is not read.
    fn global_apps<M: RoundBuffer>(
        &mut self,
        heap: &mut Heap,
        def: usize,
        s: &Reached,
        leads: &[bool],
        children: &mut Vec<Reached>,
        host: &mut M,
    ) -> Result<(), Halt> {
        let ctx = self.ctx;
        let entries_len = ctx.tables.application_of.entries.len();
        let mut a = 0;
        while a < entries_len {
            let key = ctx.tables.application_of.entries[a].key;
            if key.0 == def && applies_lead(ctx, def, key.1, leads) {
                self.room(heap)?;
                room(children.len())?;
                let c = try_app_children(self, heap, s, key.1, host)?;
                allocated(try_push_reached(children, &c, host))?;
            }
            a += 1;
        }
        Ok(())
    }

    /// In `mine`, the size places of the units of `units` of the site definition `sd` at the
    /// instance `i` (`UnitReads.size`).
    fn site_sizes<M: RoundBuffer>(
        &mut self,
        heap: &mut Heap,
        i: usize,
        sd: usize,
        units: &[(usize, usize, usize)],
        mine: &mut IdSet,
        host: &mut M,
    ) -> Result<(), Halt> {
        let mut u = 0;
        while u < units.len() {
            if units[u].0 == sd {
                let expr = self.ctx.size_of_expr(units[u].1, units[u].2);
                self.try_size_read(heap, i, expr, mine, host)?;
            }
            u += 1;
        }
        Ok(())
    }

    /// The rows of the member at the index `mi` of the definition of an instance `i`,
    /// when it is the first of its label, a way leads from the definition of its rows to a unit and
    /// reading a unit reads its list; in `mine` that list.
    fn global_rows<M: RoundBuffer>(
        &mut self,
        heap: &mut Heap,
        i: usize,
        mi: usize,
        leads: &[bool],
        mine: &mut IdSet,
        host: &mut M,
    ) -> Result<Vec<Reached>, Halt> {
        let def = instance_definition(heap, i);
        let (label, leads_here, first) = member_at(self.ctx, def, mi, leads);
        self.first_rows(heap, i, label, first && leads_here, mine, host)
    }

    /// The rows of the list of the label `label` of an instance `i`, when `lead` and it
    /// is a list of rows; in `mine` that list (`global_rows`). The list of a label that does not
    /// lead to a unit is not read.
    fn first_rows<M: RoundBuffer>(
        &mut self,
        heap: &mut Heap,
        i: usize,
        label: usize,
        lead: bool,
        mine: &mut IdSet,
        host: &mut M,
    ) -> Result<Vec<Reached>, Halt> {
        if lead {
            match allocated(self.try_rows_place(heap, i, label, host))? {
                Some(lp) => self.lead_rows(heap, i, label, lp, mine, host),
                None => Ok(Vec::new()),
            }
        } else {
            Ok(Vec::new())
        }
    }

    /// The rows of the list `lp` of the label `label` of an instance `i`; in `mine` the
    /// list (`global_rows`).
    fn lead_rows<M: RoundBuffer>(
        &mut self,
        heap: &mut Heap,
        i: usize,
        label: usize,
        lp: Place,
        mine: &mut IdSet,
        host: &mut M,
    ) -> Result<Vec<Reached>, Halt> {
        self.try_insert_id(lp, mine, host)?;
        let s = Reached {
            instance: i,
            reads: allocated(IdSet::try_new(host))?,
        };
        try_row_children(self, heap, &s, label, None, host)
    }

    // ---------------------------------------------------------------------------------------
    // The record of a place

    /// Gives the set of outcomes of `p` when it has a record, and returns whether it has one.
    fn try_give_rep<M: ReadBuffer>(
        &mut self,
        p: Place,
        reps: &mut ReadReps,
        host: &mut M,
    ) -> Result<bool, Halt> {
        match host.operand(self, p) {
            Ok(rep) => {
                allocated(host.provide(reps, p, rep))?;
                self.gives = self.gives.saturating_add(1);
                Ok(true)
            }
            Err(Halt::Need(_)) => Ok(false),
            Err(Halt::Stop(s)) => Err(Halt::Stop(s)),
        }
    }

    /// The counts of the tests about the places asked for at the place `id`.
    #[cfg(test)]
    fn note_asked(&mut self, id: usize, needed: &[Place]) {
        for (j, q) in needed.iter().enumerate() {
            if self.asked[id]
                .iter()
                .chain(&needed[..j])
                .any(|a| a.frame == q.frame && a.expr == q.expr)
            {
                self.asked_twice = true;
            }
        }
        let asked = self.asked[id].len() + needed.len();
        if asked > self.asked_peak[id] {
            self.asked_peak[id] = asked;
        }
    }

    /// What forcing a thunk may give (`ForceOut`), and the place it reads.
    fn force_rep<M: RecordBuffer + IndexBuffer>(
        &mut self,
        heap: &mut Heap,
        t: usize,
        host: &mut M,
    ) -> Result<(Rep, Option<Place>), Halt> {
        match heap.cells[t] {
            Cell::Ready(v) => Ok((
                allocated(Rep::try_of_outcome(heap, Outcome::Val(v), host))?,
                None,
            )),
            Cell::Pending(e, f) => {
                let p = Place { frame: f, expr: e };
                Ok((self.try_recall(p, host)?.rep, Some(p)))
            }
            _ => panic!("BUG: a thunk id is a ready or a pending thunk"),
        }
    }

    /// Every pending element of a list has its record: else the place of the first that has none, and
    /// in `wanted` those of the others. A rule that reads every element needs them all whatever their
    /// records are, so it runs again once and not once for each.
    fn elements_known<M: RunBuffer>(
        &mut self,
        heap: &Heap,
        elems: &IdSet,
        host: &mut M,
    ) -> Result<(), Halt> {
        let mut missing = Vec::new();
        let mut i = 0;
        while i < elems.items.len() {
            if let Some(p) = pending_place(heap, elems.items[i]) {
                let id = self.try_rule_id(p, host)?;
                if !self.finished[id] {
                    allocated(host.store(&mut missing, p))?;
                }
            }
            i += 1;
        }
        if missing.is_empty() {
            Ok(())
        } else {
            self.wanted = allocated(host.snapshot(&missing[1..]))?;
            Err(Halt::Need(missing[0]))
        }
    }

    /// The outcomes and reads of the elements of a `Top` list that a rule takes on its own
    /// (`MayOut.element`, `pick`; `MayRead'.element`, `pick`, `keyElem`): what forcing each
    /// explicit element may give, and the place of each pending one. The ready elements of the
    /// families are rigid values or instances that explicit elements force to (`fam_ready_kind`,
    /// `fam_insts`), so they add nothing.
    fn by_elements<M: RunBuffer + IndexBuffer>(
        &mut self,
        heap: &mut Heap,
        list: &Record,
        rep: &mut Rep,
        reads: &mut IdSet,
        host: &mut M,
    ) -> Result<(), Halt> {
        if self.kind == Kind::Accepting {
            return self.late_outcomes(heap, &list.elems, rep, host);
        }
        self.elements_known(heap, &list.elems, host)?;
        let mut i = 0;
        while i < list.elems.items.len() {
            let (r, p) = self.force_rep(heap, list.elems.items[i], host)?;
            *rep = allocated(Rep::try_join(rep, &r, host))?;
            if let Some(p) = p {
                let id = self.try_rule_id(p, host)?;
                allocated(reads.try_insert(id, host))?;
            }
            i += 1;
        }
        Ok(())
    }

    /// What forcing each element of a `Top` list may give in the accepting world (`Late.PickOut`): a
    /// pending one what the round before found.
    fn late_outcomes<M: RecordBuffer + IndexBuffer>(
        &mut self,
        heap: &mut Heap,
        elems: &IdSet,
        rep: &mut Rep,
        host: &mut M,
    ) -> Result<(), Halt> {
        let mut i = 0;
        while i < elems.items.len() {
            let r = self.late_rep(heap, elems.items[i], host)?;
            *rep = allocated(Rep::try_join(rep, &r, host))?;
            i += 1;
        }
        Ok(())
    }

    /// What forcing one element may give in the accepting world.
    fn late_rep<M: RecordBuffer + IndexBuffer>(
        &mut self,
        heap: &mut Heap,
        t: usize,
        host: &mut M,
    ) -> Result<Rep, Halt> {
        match heap.cells[t] {
            Cell::Ready(v) => Ok(allocated(Rep::try_of_outcome(heap, Outcome::Val(v), host))?),
            Cell::Pending(e, f) => Ok(self.try_late(Place { frame: f, expr: e }, host)?.rep),
            _ => panic!("BUG: a thunk id is a ready or a pending thunk"),
        }
    }

    /// The operand, the label and the set of outcomes of the operand of a projection of a `Top`
    /// operand in the accepting world.
    fn try_late_operand<M: RecordBuffer>(
        &mut self,
        pi: Place,
        host: &mut M,
    ) -> Result<Option<(Place, usize, Rep)>, Halt> {
        let ctx = self.ctx;
        if self.kind == Kind::Widening {
            return Ok(None);
        }
        let (e, l) = match &ctx.program.exprs.nodes[pi.expr] {
            Node::Project(e, l, _, _) => (*e, *l),
            _ => return Ok(None),
        };
        let op = Place {
            frame: pi.frame,
            expr: e,
        };
        let rep = self.try_recall(op, host)?.rep;
        if rep.is_top() {
            Ok(Some((op, l, rep)))
        } else {
            Ok(None)
        }
    }

    /// `Late.AStep.member`, `Late.MayOut.lateMember`: a projection of the label `l` of a `Top`
    /// operand `op` may be every violation and rigid value, and what the member of each instance
    /// that the operand may be is.
    fn late_project<M: ProjectionBuffer>(
        &mut self,
        heap: &mut Heap,
        op: Place,
        l: usize,
        orep: &Rep,
        host: &mut M,
    ) -> Result<AResult, Halt> {
        let row = allocated(host.possible_row(heap))?;
        let mut a = AResult {
            rep: Rep::Top(allocated(Parts::try_empty(host))?),
            reads: Vec::new(),
        };
        allocated(host.store(&mut a.reads, op))?;
        let values = orep.instances();
        let mut k = 0;
        while k < values.len() {
            let j = match instance_of_value(heap, values[k]) {
                Some(j) => j,
                None => panic!("BUG: the instances of a set are instance values"),
            };
            self.project_member(heap, j, l, row, &mut a, host)?;
            k += 1;
        }
        Ok(a)
    }

    /// What the member `l` of the instance `j` is, for `late_project`: read late at the path `row`
    /// of the rows that a request may yet give.
    fn project_member<M: ProjectionBuffer>(
        &mut self,
        heap: &mut Heap,
        j: usize,
        l: usize,
        row: usize,
        a: &mut AResult,
        host: &mut M,
    ) -> Result<(), Halt> {
        room(heap.cells.len())?;
        let p = match self.ctx.member(instance_definition(heap, j), l) {
            Some(m) => Place {
                frame: allocated(host.frame(heap, j, Some(l)))?,
                expr: m.expr,
            },
            None => return Ok(()),
        };
        if instance_path(heap, j) == row {
            let r = self.try_late(p, host)?.rep;
            a.rep = allocated(Rep::try_join(&a.rep, &r, host))?;
        } else {
            let r = self.try_recall(p, host)?.rep;
            if !r.is_empty() {
                allocated(host.store(&mut a.reads, p))?;
            }
            a.rep = allocated(Rep::try_join(&a.rep, &r, host))?;
        }
        Ok(())
    }

    /// The record of the place of an id: the union of every rule of the world (see the module).
    fn try_compute<
        M: ProjectionBuffer
            + SupplyBuffer
            + MapBuffer
            + Slot<Reached>
            + Slot<(usize, Option<Place>)>
            + Slot<Way>
            + Slot<Walk>
            + PathBuffer
            + VisitBuffer
            + Slot<KnownPath>
            + Slot<Found>
            + TableBuffer<Place>
            + DimensionBuffer
            + Slot<usize>
            + SearchBuffer
            + Slot<NamedUnit>
            + Slot<Rep>,
    >(
        &mut self,
        heap: &mut Heap,
        id: usize,
        host: &mut M,
    ) -> Result<Record, Halt> {
        self.room(heap)?;
        let pi = self.table.place(id);
        let (followed, ways) = self.try_named_by(heap, pi, host)?;
        self.room(heap)?;
        let a = try_step_of(self, heap, id, pi, followed, host)?;
        self.room(heap)?;
        let (mut rep, mut reads, mut el) = try_rule_inputs(self, &a, host)?;
        let global = self.given_rules(heap, pi, &a.rep, &mut rep, &mut el, host)?;
        self.room(heap)?;
        self.element_rules(heap, pi, &mut rep, &mut reads, host)?;
        self.pick_rules(heap, pi, &mut rep, &mut reads, host)?;
        self.body_rules(heap, pi, &mut rep, &mut reads, &mut el, host)?;
        self.key_rules(heap, pi, &mut reads, host)?;
        self.room(heap)?;
        let shared = self.share_elements(pi, &rep, &reads);
        if !shared {
            self.elements(heap, pi, &rep, &reads, &mut el, host)?;
        }
        self.add_family(heap, id, pi, &rep, &mut el, host)?;
        self.room(heap)?;
        Ok(Record {
            rep,
            elems: el.elems,
            families: el.families,
            reads,
            ways,
            global,
            shared,
        })
    }

    /// A top list belongs to its own family unless its rows already supply the elements.
    fn add_family<M: ApplicationBuffer + IndexBuffer>(
        &self,
        heap: &mut Heap,
        id: usize,
        pi: Place,
        rep: &Rep,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        if rep.is_top() && !allocated(self.rows_given(heap, pi, host))? {
            allocated(el.families.try_insert(id, host))?;
        }
        Ok(())
    }

    /// For a `given` that no argument binds and that the request supplies: what is known of the paths
    /// that the supplied value names, and the ways of what reading its units reads
    /// (`MayRead'.supplied`), which hold every place on those paths that its rule reads.
    fn try_named_by<
        M: RecordBuffer
            + IndexBuffer
            + ApplicationBuffer
            + FrameBuffer
            + Slot<Reached>
            + Slot<(usize, Option<Place>)>
            + Slot<Way>
            + Slot<Walk>
            + PathBuffer
            + VisitBuffer
            + Slot<KnownPath>
            + Slot<Found>
            + TableBuffer<Place>
            + DimensionBuffer
            + Slot<usize>
            + SearchBuffer
            + Slot<NamedUnit>,
    >(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        host: &mut M,
    ) -> Result<(Followed, IdSet), Halt> {
        let ctx = self.ctx;
        let mut ways = allocated(IdSet::try_new(host))?;
        let l = match &ctx.program.exprs.nodes[pi.expr] {
            Node::Given(l, _) => *l,
            _ => return Ok((Followed::new(), ways)),
        };
        let instance = frame_instance(heap, pi.frame);
        if instance_argument(heap, instance, l).is_some() {
            return Ok((Followed::new(), ways));
        }
        let path = instance_path(heap, instance);
        let key = allocated(host.extend(heap, path, Seg::Label(l)))?;
        let rv = match ctx.request.lookup(key) {
            Some(rv) => rv,
            None => return Ok((Followed::new(), ways)),
        };
        let followed = allocated(try_follow_alone(
            ctx,
            heap,
            &mut self.named,
            &mut self.met,
            pi,
            (l, rv),
            host,
        ))?;
        self.room(heap)?;
        let member = supplied_member(ctx, heap, pi.frame, l);
        if allocated(try_shape_top(
            ctx,
            &followed.known,
            member,
            &ctx.request.values[rv],
            host,
        ))? {
            let units = allocated(try_named(ctx, rv, host))?;
            ways = self.try_unit_ways(heap, &units, host)?;
        }
        Ok((followed, ways))
    }

    /// The ways of what reading the units `fs` reads.
    fn try_unit_ways<
        M: RecordBuffer
            + IndexBuffer
            + ApplicationBuffer
            + FrameBuffer
            + Slot<Reached>
            + Slot<(usize, Option<Place>)>
            + Slot<Way>
            + Slot<Walk>
            + PathBuffer,
    >(
        &mut self,
        heap: &mut Heap,
        fs: &[NamedUnit],
        host: &mut M,
    ) -> Result<IdSet, Halt> {
        let mut ways = allocated(IdSet::try_new(host))?;
        let mut k = 0;
        loop {
            if k >= fs.len() {
                return Ok(ways);
            }
            self.room(heap)?;
            let way = self.try_unit_reads_of(heap, fs[k].0, fs[k].1, fs[k].2, host)?;
            allocated(ways.try_insert(way, host))?;
            k += 1;
        }
    }

    /// The rules of a `given` that no argument binds: `supplied`, `opened`, `GivenRows`,
    /// `ElemFrom.fallback`; whether it has global reads (`OpenGiven`). `step`
    /// is the set of outcomes of the abstract step.
    fn given_rules<
        M: PathBuffer
            + Slot<KnownPath>
            + Slot<usize>
            + SearchBuffer
            + DimensionBuffer
            + SupplyBuffer
            + RowBuffer
            + IndexBuffer
            + RecordBuffer,
    >(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        step: &Rep,
        rep: &mut Rep,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<bool, Halt> {
        let ctx = self.ctx;
        let (l, fb) = match &ctx.program.exprs.nodes[pi.expr] {
            Node::Given(l, fb) => (*l, *fb),
            _ => return Ok(false),
        };
        let instance = frame_instance(heap, pi.frame);
        if instance_argument(heap, instance, l).is_some() {
            return Ok(false);
        }
        let d = instance_definition(heap, instance);
        let unsettled = match self.unsettled(heap, pi.frame, l, host) {
            Ok(u) => u,
            Err(s) => return Err(Halt::Stop(s)),
        };
        if unsettled {
            self.supplied_rules(heap, pi, rep, el, host)?;
        }
        let m = match ctx.member(d, l) {
            Some(m) => m,
            None => panic!("BUG: a given is of a member of the definition of its frame"),
        };
        let global = allocated(self.try_supplies(heap, pi.frame, l, host))?;
        let path = instance_path(heap, instance);
        let key = allocated(host.extend(heap, path, Seg::Label(l)))?;
        let supplied = ctx.request.lookup(key);
        given_rows(ctx, heap, supplied, &m.ty, step, el, host)?;
        if supplied.is_none() {
            self.fallback_elements(pi.frame, fb, el, host)?;
        }
        Ok(global)
    }

    /// The elements of the fallback `fb` of a `given` in `frame` that no request value supplies
    /// (`ElemFrom.fallback`), in `el`.
    fn fallback_elements<M: RecordBuffer + IndexBuffer>(
        &mut self,
        frame: usize,
        fb: Option<usize>,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        if let Some(e) = fb {
            let r = self.try_recall(Place { frame, expr: e }, host)?;
            if !r.rep.is_empty() {
                allocated(el.try_add(&r, host))?;
            }
        }
        Ok(())
    }

    /// `supplied`, `opened`: the outcomes a request that may yet change the place may supply, with
    /// their elements, and `Top`.
    fn supplied_rules<M: SupplyBuffer + RowBuffer + IndexBuffer>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        rep: &mut Rep,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        let outs = allocated(supplied_outcomes(
            self.ctx,
            heap,
            pi,
            self.kind == Kind::Accepting,
            host,
        ))?;
        let mut k = 0;
        loop {
            if k >= outs.len() {
                let parts = allocated(Parts::try_empty(host))?;
                *rep = allocated(Rep::try_join(rep, &Rep::Top(parts), host))?;
                return Ok(());
            }
            *rep = allocated(Rep::try_add(heap, rep, outs[k], host))?;
            if let Outcome::Val(v) = outs[k] {
                add_elements(heap, v, el, host)?;
            }
            k += 1;
        }
    }

    /// `MayOut.unknown`, `element`; `MayRead'.element`: the unknown element of a list.
    fn element_rules<M: RunBuffer + IndexBuffer>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        rep: &mut Rep,
        reads: &mut IdSet,
        host: &mut M,
    ) -> Result<(), Halt> {
        let ctx = self.ctx;
        if !is_element(ctx, heap, pi) {
            return Ok(());
        }
        let top = Rep::Top(allocated(Parts::try_empty(host))?);
        *rep = allocated(Rep::try_join(rep, &top, host))?;
        let k = match &ctx.program.exprs.nodes[pi.expr] {
            Node::Binder(k) => *k,
            _ => return Ok(()),
        };
        let t = match frame_binder(heap, pi.frame, k) {
            Some(t) => t,
            None => panic!("BUG: a binder is bound in its frame"),
        };
        match pending_place(heap, t) {
            Some(lp) => {
                let lr = self.try_recall(lp, host)?;
                self.by_elements(heap, &lr, rep, reads, host)
            }
            None => Ok(()),
        }
    }

    /// `MayOut.pick`, `pickFree`; `MayRead'.pick`: a pick from a `Top` list.
    fn pick_rules<M: RunBuffer + IndexBuffer>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        rep: &mut Rep,
        reads: &mut IdSet,
        host: &mut M,
    ) -> Result<(), Halt> {
        let ctx = self.ctx;
        let l = match picks_from(&ctx.program.exprs.nodes[pi.expr]) {
            Some(l) => l,
            None => return Ok(()),
        };
        let lp = Place {
            frame: pi.frame,
            expr: l,
        };
        let Some(lr) = self.try_top_record(lp, host)? else {
            return Ok(());
        };
        let top = Rep::Top(allocated(Parts::try_empty(host))?);
        *rep = allocated(Rep::try_join(rep, &top, host))?;
        self.by_elements(heap, &lr, rep, reads, host)
    }

    /// `MayRead'.listOf`, `body`; `MayOut.product`, `changing`; `ElemFrom.map`: a list operator
    /// whose list may change.
    fn body_rules<M: RecordBuffer + IndexBuffer + MapBuffer>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        rep: &mut Rep,
        reads: &mut IdSet,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        let ctx = self.ctx;
        let node = &ctx.program.exprs.nodes[pi.expr];
        let (l, b) = match body_op(node) {
            Some(x) => x,
            None => return Ok(()),
        };
        let product = matches!(node, Node::Product(_, _));
        let map = matches!(node, Node::Map(_, _));
        let lp = Place {
            frame: pi.frame,
            expr: l,
        };
        if !self.try_recall(lp, host)?.rep.is_top() {
            return Ok(());
        }
        self.try_insert_id(lp, reads, host)?;
        let lt = allocated(host.pending(heap, l, pi.frame))?;
        let bf = allocated(host.bind(heap, pi, lt, 0))?;
        let bp = Place { frame: bf, expr: b };
        self.try_insert_id(bp, reads, host)?;
        if product {
            let br = self.try_recall(bp, host)?.rep;
            *rep = allocated(Rep::try_join(rep, &br, host))?;
        }
        let top = Rep::Top(allocated(Parts::try_empty(host))?);
        *rep = allocated(Rep::try_join(rep, &top, host))?;
        if map {
            // ElemFrom.map
            let pending = allocated(host.pending(heap, b, bf))?;
            allocated(el.elems.try_insert(pending, host))?;
        }
        Ok(())
    }

    /// `MayRead'.keyElem`, `keyPlace`: `unique` and `index` of a `Top` list read each pending
    /// element and the key places of every instance it may force to, but not in the accepting world.
    fn key_rules<M: RunBuffer + FrameBuffer + Slot<usize> + Slot<(usize, Option<Place>)>>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        reads: &mut IdSet,
        host: &mut M,
    ) -> Result<(), Halt> {
        let ctx = self.ctx;
        if self.kind == Kind::Accepting {
            return Ok(());
        }
        let l = match &ctx.program.exprs.nodes[pi.expr] {
            Node::Unique(l) | Node::Index(l) => *l,
            _ => return Ok(()),
        };
        let lp = Place {
            frame: pi.frame,
            expr: l,
        };
        let Some(lr) = self.try_top_record(lp, host)? else {
            return Ok(());
        };
        self.elements_known(heap, &lr.elems, host)?;
        let mut k = 0;
        while k < lr.elems.items.len() {
            self.key_reads(heap, lr.elems.items[k], reads, host)?;
            k += 1;
        }
        Ok(())
    }

    /// The reads of `keyElem` and `keyPlace` at one element of a `Top` list.
    fn key_reads<M: RecordBuffer + FrameBuffer + Slot<usize> + Slot<(usize, Option<Place>)>>(
        &mut self,
        heap: &mut Heap,
        t: usize,
        reads: &mut IdSet,
        host: &mut M,
    ) -> Result<(), Halt> {
        let fs = self.try_forced_insts(heap, t, host)?;
        self.pending_read(heap, t, reads, host)?;
        let mut j = 0;
        while j < fs.len() {
            self.key_places(heap, fs[j].0, reads, host)?;
            j += 1;
        }
        Ok(())
    }

    /// The place of a pending element, in `reads`.
    fn pending_read<M: RecordBuffer>(
        &mut self,
        heap: &Heap,
        t: usize,
        reads: &mut IdSet,
        host: &mut M,
    ) -> Result<(), Halt> {
        match pending_place(heap, t) {
            Some(p) => self.try_insert_id(p, reads, host),
            None => Ok(()),
        }
    }

    /// The key places of an instance, in `reads`.
    fn key_places<M: RecordBuffer + FrameBuffer>(
        &mut self,
        heap: &mut Heap,
        inst: usize,
        reads: &mut IdSet,
        host: &mut M,
    ) -> Result<(), Halt> {
        let ctx = self.ctx;
        let n = key_len(ctx, heap, inst);
        let mut q = 0;
        while q < n {
            room(heap.cells.len())?;
            let kp = allocated(try_key_place(ctx, heap, inst, q, host))?;
            self.try_insert_id(kp, reads, host)?;
            q += 1;
        }
        Ok(())
    }

    /// The elements of a place by `ElemFromE.list`, `pass`, `member`, `picked`, `head`, `tail`,
    /// `found` (and `FamOf` alike), from its outcomes and reads.
    fn elements<M: ProjectionBuffer + MapBuffer + Slot<usize> + Slot<Rep>>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        rep: &Rep,
        reads: &IdSet,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        // list: the one list of a place that is not Top
        add_list_elements(heap, rep, el, host)?;
        self.pass_elements(heap, pi, reads, el, host)?;
        self.room(heap)?;
        self.member_elements(heap, pi, reads, el, host)?;
        self.picked_elements(heap, pi, el, host)?;
        self.room(heap)?;
        self.end_elements(heap, pi, el, host)?;
        self.find_elements(heap, pi, el, host)?;
        self.room(heap)?;
        self.late_elements(heap, pi, el, host)
    }

    fn add_from<M: RecordBuffer + IndexBuffer>(
        &mut self,
        p: Place,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        let record = self.try_recall(p, host)?;
        allocated(el.try_add(&record, host))
    }

    /// `ElemFromE.pass`: the elements of every place read that the place passes on.
    fn pass_elements<M: RecordBuffer + IndexBuffer>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        reads: &IdSet,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        let ctx = self.ctx;
        let mut k = 0;
        while k < reads.items.len() {
            let rho = self.table.place(reads.items[k]);
            if flows(ctx, heap, pi, rho) {
                self.add_from(rho, el, host)?;
            }
            k += 1;
        }
        Ok(())
    }

    /// `ElemFromE.member`: the elements of the member of every instance a projection reads.
    fn member_elements<M: RecordBuffer + IndexBuffer + FrameBuffer + Slot<usize>>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        reads: &IdSet,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        let ctx = self.ctx;
        let (e, l) = match &ctx.program.exprs.nodes[pi.expr] {
            Node::Project(e, l, _, _) => (*e, *l),
            _ => return Ok(()),
        };
        let op = Place {
            frame: pi.frame,
            expr: e,
        };
        let orep = self.rep(op, host)?;
        let js = allocated(try_insts_of(heap, &orep, host))?;
        let mut k = 0;
        while k < js.len() {
            self.member_element(heap, js[k], l, reads, el, host)?;
            k += 1;
        }
        Ok(())
    }

    /// The elements of the member `l` of the instance `j`, when its place is read.
    fn member_element<M: RecordBuffer + IndexBuffer + FrameBuffer>(
        &mut self,
        heap: &mut Heap,
        j: usize,
        l: usize,
        reads: &IdSet,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        room(heap.cells.len())?;
        let ctx = self.ctx;
        if let Some(m) = ctx.member(instance_definition(heap, j), l) {
            let p = Place {
                frame: allocated(host.frame(heap, j, Some(l)))?,
                expr: m.expr,
            };
            if let Some(pid) = self.table.id_of(p) {
                if reads.contains(pid) {
                    self.add_from(p, el, host)?;
                }
            }
        }
        Ok(())
    }

    /// `ElemFromE.picked`: the elements of every pending element of a `Top` list picked from, but not
    /// in the accepting world (`late_elements`).
    fn picked_elements<M: RecordBuffer + IndexBuffer>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        let ctx = self.ctx;
        if self.kind == Kind::Accepting {
            return Ok(());
        }
        let l = match picks_from(&ctx.program.exprs.nodes[pi.expr]) {
            Some(l) => l,
            None => return Ok(()),
        };
        let lp = Place {
            frame: pi.frame,
            expr: l,
        };
        let Some(lr) = self.try_top_record(lp, host)? else {
            return Ok(());
        };
        let mut k = 0;
        while k < lr.elems.items.len() {
            if let Some(p) = pending_place(heap, lr.elems.items[k]) {
                self.add_from(p, el, host)?;
            }
            k += 1;
        }
        Ok(())
    }

    /// `ElemFromE.head`, `tail`: the elements of the first or last element of each list, when
    /// pending and its place has an outcome.
    fn end_elements<M: RecordBuffer + IndexBuffer + RowBuffer>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        let ctx = self.ctx;
        let (l, first) = match &ctx.program.exprs.nodes[pi.expr] {
            Node::First(l) => (*l, true),
            Node::Last(l) => (*l, false),
            _ => return Ok(()),
        };
        let lp = Place {
            frame: pi.frame,
            expr: l,
        };
        let lrep = self.rep(lp, host)?;
        let ls = lrep.lists();
        let mut k = 0;
        while k < ls.len() {
            self.end_element(heap, ls[k], first, el, host)?;
            k += 1;
        }
        Ok(())
    }

    /// The elements of the first or last element of one list, when it is pending and its place has
    /// an outcome.
    fn end_element<M: RecordBuffer + IndexBuffer + RowBuffer>(
        &mut self,
        heap: &mut Heap,
        list: usize,
        first: bool,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        room(heap.cells.len())?;
        let n =
            list_len(heap, list).expect("BUG: the lists of a set of outcomes are lists or tables");
        if n > 0 {
            let t = allocated(try_element(heap, list, if first { 0 } else { n - 1 }, host))?;
            if let Some(p) = pending_place(heap, t) {
                let r = self.try_recall(p, host)?;
                if !r.rep.is_empty() {
                    allocated(el.try_add(&r, host))?;
                }
            }
        }
        Ok(())
    }

    /// `ElemFromE.found` of `find` over each of its lists.
    fn find_elements<M: RecordBuffer + IndexBuffer + MapBuffer + Slot<usize> + Slot<Rep>>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        let ctx = self.ctx;
        let (l, c) = match &ctx.program.exprs.nodes[pi.expr] {
            Node::Find(l, c) => (*l, *c),
            _ => return Ok(()),
        };
        let lp = Place {
            frame: pi.frame,
            expr: l,
        };
        let lrep = self.rep(lp, host)?;
        self.found_in_lists(heap, pi, lrep.lists(), c, el, host)
    }

    fn found_in_lists<M: RecordBuffer + IndexBuffer + MapBuffer + Slot<usize> + Slot<Rep>>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        ls: &[usize],
        c: usize,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        let mut k = 0;
        while k < ls.len() {
            self.found_elements(heap, pi, ls[k], c, el, host)?;
            k += 1;
        }
        Ok(())
    }

    /// `ElemFromE.found` over one list: the pending elements that may be found (`found_at`).
    fn found_elements<M: RecordBuffer + IndexBuffer + MapBuffer + Slot<usize> + Slot<Rep>>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        list: usize,
        cond: usize,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        let cs = self.conditions(heap, pi, list, cond, host)?;
        let reads = find_reads(heap, &cs.reps, &cs.forced);
        let mut k = 0;
        while k < cs.reps.len() {
            if let Some(p) = pending_place(heap, cs.ts[k]) {
                if found_at(heap, &cs.reps, &cs.forced, reads, k) {
                    self.add_from(p, el, host)?;
                }
            }
            k += 1;
        }
        Ok(())
    }

    /// The elements of a list that `find` reads the condition of, up to the first that may not be
    /// `false`: their thunks, the sets of their condition places, and whether each may be forced
    /// (a ready thunk, or a pending one whose place has an outcome), decided only where the
    /// condition may be `true`.
    fn conditions<M: RecordBuffer + MapBuffer + Slot<usize> + Slot<Rep>>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        list: usize,
        cond: usize,
        host: &mut M,
    ) -> Result<Conditions, Halt> {
        let n =
            list_len(heap, list).expect("BUG: the lists of a set of outcomes are lists or tables");
        let mut ts = Vec::new();
        let mut reps: Vec<Rep> = Vec::new();
        let mut forced = Vec::new();
        let mut go = true;
        while go && reps.len() < n {
            let (t, r, f) = self.condition(heap, pi, list, cond, reps.len(), host)?;
            go = may_bool(heap, false, &r);
            allocated(host.store(&mut ts, t))?;
            allocated(host.store(&mut reps, r))?;
            allocated(host.store(&mut forced, f))?;
        }
        Ok(Conditions { ts, reps, forced })
    }

    /// The element `k` of a list that `find` reads the condition of: its thunk, the set of its
    /// condition place, and whether it may be forced.
    fn condition<M: RecordBuffer + MapBuffer>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        list: usize,
        cond: usize,
        k: usize,
        host: &mut M,
    ) -> Result<(usize, Rep, bool), Halt> {
        room(heap.cells.len())?;
        let t = allocated(try_element(heap, list, k, host))?;
        let cp = Place {
            frame: allocated(host.bind(heap, pi, t, k + 1))?,
            expr: cond,
        };
        let r = self.rep(cp, host)?;
        // whether the element may be forced is read only where its condition may be `true`
        // (`found_at`, `find_reads`): elsewhere `find` does not read the element
        let f = match pending_place(heap, t) {
            Some(p) if may_bool(heap, true, &r) => !self.rep(p, host)?.is_empty(),
            _ => true,
        };
        Ok((t, r, f))
    }

    /// `ElemFromE.lateElement`, `latePicked`, `lateMember`, in the accepting world: the elements
    /// that the round before found of the pending elements of the list of an unknown element, of
    /// those of a `Top` list picked from, and of the member of the instance at `row_path` that a
    /// projection of a `Top` operand may be of.
    fn late_elements<M: ProjectionBuffer + Slot<usize>>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        if self.kind == Kind::Widening {
            return Ok(());
        }
        self.late_of_element(heap, pi, el, host)?;
        self.late_of_pick(heap, pi, el, host)?;
        self.room(heap)?;
        self.late_of_members(heap, pi, el, host)
    }

    /// `ElemFromE.lateElement`.
    fn late_of_element<M: RecordBuffer + IndexBuffer>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        let ctx = self.ctx;
        if !is_element(ctx, heap, pi) {
            return Ok(());
        }
        let k = match &ctx.program.exprs.nodes[pi.expr] {
            Node::Binder(k) => *k,
            _ => return Ok(()),
        };
        let t = match frame_binder(heap, pi.frame, k) {
            Some(t) => t,
            None => panic!("BUG: a binder is bound in its frame"),
        };
        match pending_place(heap, t) {
            Some(lp) => {
                let lr = self.try_recall(lp, host)?;
                self.late_pending(heap, &lr.elems, el, host)
            }
            None => Ok(()),
        }
    }

    /// `ElemFromE.latePicked`.
    fn late_of_pick<M: RecordBuffer + IndexBuffer>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        let l = match picks_from(&self.ctx.program.exprs.nodes[pi.expr]) {
            Some(l) => l,
            None => return Ok(()),
        };
        let lp = Place {
            frame: pi.frame,
            expr: l,
        };
        let lr = self.try_recall(lp, host)?;
        if lr.rep.is_top() {
            self.late_pending(heap, &lr.elems, el, host)
        } else {
            Ok(())
        }
    }

    /// The late elements of the place of every pending element among `elems`.
    fn late_pending<M: RecordBuffer + IndexBuffer>(
        &mut self,
        heap: &mut Heap,
        elems: &IdSet,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        let mut k = 0;
        while k < elems.items.len() {
            if let Some(p) = pending_place(heap, elems.items[k]) {
                self.late_add(p, el, host)?;
            }
            k += 1;
        }
        Ok(())
    }

    /// The elements that the round before found of a place, when it found an outcome of it.
    fn late_add<M: RecordBuffer + IndexBuffer>(
        &mut self,
        p: Place,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        let r = self.try_late(p, host)?;
        if !r.rep.is_empty() {
            allocated(el.elems.try_insert_all(&r.elems, host))?;
        }
        Ok(())
    }

    /// `ElemFromE.lateMember`.
    fn late_of_members<M: ProjectionBuffer + Slot<usize>>(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        match self.try_late_operand(pi, host)? {
            Some((_, l, orep)) => {
                let row = allocated(host.possible_row(heap))?;
                let js = allocated(try_insts_of(heap, &orep, host))?;
                let mut k = 0;
                while k < js.len() {
                    self.late_of_member(heap, js[k], l, row, el, host)?;
                    k += 1;
                }
                Ok(())
            }
            None => Ok(()),
        }
    }

    /// The late elements of the member `l` of the instance `j`, when its path is `row`.
    fn late_of_member<M: RecordBuffer + IndexBuffer + FrameBuffer>(
        &mut self,
        heap: &mut Heap,
        j: usize,
        l: usize,
        row: usize,
        el: &mut Elems,
        host: &mut M,
    ) -> Result<(), Halt> {
        room(heap.cells.len())?;
        if instance_path(heap, j) != row {
            return Ok(());
        }
        match self.ctx.member(instance_definition(heap, j), l) {
            Some(m) => {
                let p = Place {
                    frame: allocated(host.frame(heap, j, Some(l)))?,
                    expr: m.expr,
                };
                self.late_add(p, el, host)
            }
            None => Ok(()),
        }
    }
}

#[cfg(test)]
mod tests;
