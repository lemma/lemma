//! The world of a query (design A, L.3; Lean `Specification/Ir/QueryWorld.lean`): the record of
//! every place that a query computes, for the world of the requests that widen the request
//! (`Ctx.widening`, for `query`) or of those that a plan may accept (`Ctx.accepting`, for `must`).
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
    element, frame_binder, frame_extend, frame_instance, instance_argument, instance_definition,
    instance_of_value, instance_path, list_len, make_frame, make_instance, member_place, path_push,
    thunk_pending,
};
use crate::eval::context::Ctx;
use crate::eval::given::{shape_of_member, KnownPaths, PathClass};
use crate::eval::heap::{Cell, Heap, Seg};
use crate::eval::intake::may_supply;
use crate::eval::keyed::{key_len, key_place};
use crate::eval::outcome::{Memo, Outcome, Place};
use crate::eval::paths::{
    follow_alone, known_above, Followed, NamedPaths, PathFacts, PathIndex, Paths,
};
use crate::eval::query::astep::{
    abstract_step, is_element, row_path, supplied_outcomes, AResult, ReadReps,
};
use crate::eval::query::decide::{found_at, may_bool};
use crate::eval::query::graph::{leads_to, mark_units, nameable_units, site_edges};
use crate::eval::query::table::{room, Halt, IdSet, Parts, PlaceTable, Record, Rep};
use crate::eval::query::ways::{NeedStack, Ways};
use crate::eval::reads::element_place;
use crate::eval::request::ReqVal;
use crate::eval::storage::{self, Stop};
use crate::eval::table::KeyTable;
use crate::ir::program::{Member, Node};
use crate::ir::syntax::Ty;

/// Which world: that of the requests that widen the request of the context (`query`), or that of
/// the requests a plan may accept, of a context whose request supplies nothing (`must`).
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
struct Walk {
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
fn push_reached(into: &mut Vec<Reached>, add: &[Reached]) {
    let mut i = 0;
    while i < add.len() {
        into.push(Reached {
            instance: add[i].instance,
            reads: add[i].reads.copy(),
        });
        i += 1;
    }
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
fn global_steps(k: usize, children: &[Reached], gw: &mut GlobalWalk) {
    let mut c = 0;
    while c < children.len() {
        let child = children[c].instance;
        let x = match gw.index.get((child, 0, 0)) {
            Some(x) => x,
            None => {
                let x = gw.insts.len();
                gw.index.insert((child, 0, 0), x);
                gw.insts.push(child);
                x
            }
        };
        gw.steps.push((k, x, children[c].reads.copy()));
        c += 1;
    }
}

/// The own places of every instance of a global walk, added to `out`, and per instance whether it
/// has one.
fn own_reads(own: &[IdSet], out: &mut IdSet) -> Vec<bool> {
    let mut wanted: Vec<bool> = Vec::new();
    let mut k = 0;
    while k < own.len() {
        wanted.push(!own[k].is_empty());
        out.insert_all(&own[k]);
        k += 1;
    }
    wanted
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
fn step_reads(steps: &[(usize, usize, IdSet)], wanted: &[bool], out: &mut IdSet) {
    let mut s = 0;
    while s < steps.len() {
        if wanted[steps[s].1] {
            out.insert_all(&steps[s].2);
        }
        s += 1;
    }
}

/// The elements of a value that is a list or a table (none of another value).
fn add_elements(heap: &mut Heap, v: usize, el: &mut Elems) -> Result<(), Halt> {
    let n = list_len(heap, v).unwrap_or(0);
    let mut j = 0;
    while j < n {
        room(heap.cells.len())?;
        el.elems.insert(element(heap, v, j));
        j += 1;
    }
    Ok(())
}

/// The elements of a list whose condition `find` reads: their thunks, the sets of their condition
/// places, and whether each may be forced.
struct Conditions {
    ts: Vec<usize>,
    reps: Vec<Rep>,
    forced: Vec<bool>,
}

/// The elements of every list of a set of outcomes.
fn add_list_elements(heap: &mut Heap, rep: &Rep, el: &mut Elems) -> Result<(), Halt> {
    let ls = lists_of(rep);
    let mut k = 0;
    while k < ls.len() {
        add_elements(heap, ls[k], el)?;
        k += 1;
    }
    Ok(())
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
fn given_rows(
    ctx: Ctx,
    heap: &mut Heap,
    supplied: Option<usize>,
    ty: &Ty,
    step: &Rep,
    el: &mut Elems,
) -> Result<(), Halt> {
    let rows = match supplied {
        Some(rv) => matches!(ctx.request.values[rv], ReqVal::Rows(_)),
        None => false,
    };
    if rows && Ctx::row_definition(ty).is_some() {
        add_list_elements(heap, step, el)?;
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

/// The units that a request value names where it can be read (`ReqVal.Names`): the factors of its
/// amounts.
fn named(ctx: Ctx, rv: usize) -> Vec<(usize, usize, usize)> {
    let amounts = ctx.request.amounts(rv);
    let mut out = Vec::new();
    let mut k = 0;
    while k < amounts.len() {
        if let ReqVal::Amount(_, fs) = &ctx.request.values[amounts[k]] {
            let mut i = 0;
            while i < fs.len() {
                out.push((fs[i].path, fs[i].measure, fs[i].unit));
                i += 1;
            }
        }
        k += 1;
    }
    out
}

/// The instances of the values of a set.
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

/// The lists of a set that is not `Top`.
fn lists_of(rep: &Rep) -> Vec<usize> {
    match rep {
        Rep::Plain(_, p) => p.lists.items.to_vec(),
        _ => Vec::new(),
    }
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
    fn add(&mut self, r: &Record) {
        self.elems.insert_all(&r.elems);
        self.families.insert_all(&r.families);
    }
}

impl<'c> World<'c> {
    /// A world of a context. The accepting world reads the request that supplies nothing, so its
    /// context must have that request.
    pub fn new(ctx: Ctx<'c>, kind: Kind) -> World<'c> {
        if kind == Kind::Accepting && !ctx.request.entries.is_empty() {
            panic!("BUG: the accepting world is of the request that supplies nothing");
        }
        World {
            ctx,
            kind,
            table: PlaceTable::new(),
            finished: Vec::new(),
            waiting: Vec::new(),
            prev: Vec::new(),
            changed: false,
            later: IdSet::new(),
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
            met: Memo::new(),
            ways: Ways::new(),
            walk_index: PathIndex::new(),
            walks: Vec::new(),
            globals: KeyTable::new(),
            global_sets: Vec::new(),
        }
    }

    /// The id of a place in the table, or a stop when the table has no room for one more.
    pub fn id(&mut self, p: Place) -> Result<usize, Stop> {
        storage::room(self.table.len())?;
        let id = self.table.add(p);
        while self.finished.len() < self.table.len() {
            self.finished.push(false);
            self.waiting.push(false);
            self.prev.push(Record::empty());
            self.asked.push(Vec::new());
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
        match self.id(p) {
            Ok(id) => Ok(id),
            Err(s) => Err(Halt::Stop(s)),
        }
    }

    // ---------------------------------------------------------------------------------------
    // Records, on demand

    /// The record of a place, when it is computed.
    fn recall(&mut self, p: Place) -> Result<Record, Halt> {
        let id = self.rule_id(p)?;
        if !self.finished[id] {
            return Err(Halt::Need(p));
        }
        Ok(self.table.record(id).copy())
    }

    /// The record of a place that the round before computed, empty when it did not: a late read of
    /// the accepting world. This round computes the place too.
    fn late(&mut self, p: Place) -> Result<Record, Halt> {
        let id = self.rule_id(p)?;
        self.later.insert(id);
        Ok(self.prev[id].copy())
    }

    /// The set of outcomes of a place, when it is computed.
    fn rep(&mut self, p: Place) -> Result<Rep, Halt> {
        Ok(self.recall(p)?.rep)
    }

    /// Every read of the record of a place id, those along its ways included.
    pub fn reads_of(&self, id: usize) -> IdSet {
        let r = self.table.record(id);
        let mut reads = r.reads.copy();
        self.ways.places(&r.ways, &mut reads);
        reads
    }

    /// One move of the demand for a place id: its record.
    fn advance(&mut self, heap: &mut Heap, id: usize) -> Result<(), Halt> {
        if self.finished[id] {
            return Ok(());
        }
        let r = self.compute(heap, id)?;
        self.compare(heap, id, &r)?;
        self.table.set(id, r);
        self.finished[id] = true;
        self.made.push(id);
        self.asked[id] = Vec::new();
        Ok(())
    }

    /// What the record `r` of a place id means for the rounds of the accepting world. Every place
    /// that it reads, and the list whose elements its rules read late, gets its record in this round
    /// too, so that the places a round finishes are closed under what their rules read. And the
    /// round changed something when a late read takes more from `r` than from the record of the round
    /// before.
    fn compare(&mut self, heap: &Heap, id: usize, r: &Record) -> Result<(), Halt> {
        if self.kind == Kind::Widening {
            return Ok(());
        }
        let mut reads = r.reads.copy();
        self.ways.places(&r.ways, &mut reads);
        self.later.insert_all(&reads);
        if let Some(lp) = late_list(self.ctx, heap, self.table.place(id)) {
            let l = self.rule_id(lp)?;
            self.later.insert(l);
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
        let id0 = self.id(p)?;
        if self.finished[id0] {
            return Ok(id0);
        }
        if self.stack.top().is_some() {
            panic!("BUG: places are ensured one demand at a time");
        }
        self.later = IdSet::new();
        self.later.insert(id0);
        let mut more = true;
        while more {
            more = self.ensure_round(heap)?;
        }
        Ok(id0)
    }

    /// One round of `ensure`: the records of the places of `later` and of every place they need, and
    /// whether a record changed, so that the records of the round are computed again.
    fn ensure_round(&mut self, heap: &mut Heap) -> Result<bool, Stop> {
        self.changed = false;
        self.made = Vec::new();
        self.round_places(heap)?;
        let more = self.changed;
        if more {
            self.open_round();
        }
        Ok(more)
    }

    /// The records of the places of `later`, those that the rules add to it meanwhile included.
    fn round_places(&mut self, heap: &mut Heap) -> Result<(), Stop> {
        let mut k = 0;
        while k < self.later.items.len() {
            let id = self.later.items[k];
            self.round_place(heap, id)?;
            k += 1;
        }
        Ok(())
    }

    /// The record of a place id, when this round has none yet.
    fn round_place(&mut self, heap: &mut Heap, id: usize) -> Result<(), Stop> {
        if self.finished[id] {
            Ok(())
        } else {
            self.round(heap, id)
        }
    }

    /// The records of the last round become those of the round before, and are to be computed again.
    fn open_round(&mut self) {
        let mut i = 0;
        while i < self.made.len() {
            let id = self.made[i];
            #[cfg(test)]
            {
                self.runs_now[id] = 0;
            }
            self.prev[id] = self.table.record(id).copy();
            self.finished[id] = false;
            self.later.insert(id);
            i += 1;
        }
    }

    /// Compute the record of a place id and of every place it needs that has none, the places needed
    /// first.
    fn round(&mut self, heap: &mut Heap, id0: usize) -> Result<(), Stop> {
        self.stack.push(id0);
        while let Some(top) = self.stack.top() {
            self.round_step(heap, top)?;
        }
        Ok(())
    }

    /// One step of a round: the record of the place id on top of the stack, or the places it needs
    /// put on top.
    fn round_step(&mut self, heap: &mut Heap, top: usize) -> Result<(), Stop> {
        self.waiting[top] = true;
        match self.advance(heap, top) {
            Ok(()) => {
                self.waiting[top] = false;
                self.stack.remove(top);
                Ok(())
            }
            Err(Halt::Stop(s)) => Err(s),
            Err(Halt::Need(q)) => self.push_needs(q),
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
    fn push_needs(&mut self, q: Place) -> Result<(), Stop> {
        let mut all = Vec::new();
        all.push(q);
        all.extend_from_slice(&self.wanted);
        self.wanted = Vec::new();
        let mut k = all.len();
        while k > 0 {
            k -= 1;
            self.push_need(all[k])?;
        }
        Ok(())
    }

    /// Put a place that a place under way needs on top of the stack of `ensure`. A place on the
    /// stack whose computation is not under way is moved to the top, to be computed first, so the
    /// stack holds each place once.
    fn push_need(&mut self, q: Place) -> Result<(), Stop> {
        let qid = self.id(q)?;
        if self.waiting[qid] {
            panic!(
                "BUG: the places of the world are decided in the order μ, but ({}, {}) needs \
                 itself",
                q.frame, q.expr
            );
        }
        self.stack.push(qid);
        #[cfg(test)]
        if self.stack.len > self.stack_peak {
            self.stack_peak = self.stack.len;
        }
        Ok(())
    }

    /// The record of a place (`ARec.Rep`).
    pub fn record(&mut self, heap: &mut Heap, p: Place) -> Result<Record, Stop> {
        let id = self.ensure(heap, p)?;
        Ok(self.table.record(id).copy())
    }

    /// Whether the list of a place may change (`World.Changes`): a good place changes exactly when
    /// it may have a `present` source (`FamilyUnobserved.changes`, `World.IsFix`).
    pub fn changes(&mut self, heap: &mut Heap, p: Place) -> Result<bool, Stop> {
        Ok(self.record(heap, p)?.rep.is_top())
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
        let instance = frame_instance(heap, frame);
        match self.kind {
            Kind::Accepting => {
                instance_argument(heap, instance, l).is_none()
                    && may_supply(self.ctx, instance_definition(heap, instance), l)
            }
            Kind::Widening => self.key_open(heap, instance, l),
        }
    }

    /// A request that widens the request may yet supply a key that the key of the member `l` of an
    /// instance matches.
    fn key_open(&mut self, heap: &mut Heap, instance: usize, l: usize) -> bool {
        let ctx = self.ctx;
        let path = instance_path(heap, instance);
        let at = self.facts(heap, path);
        let d = match at.site {
            Some(d) => d,
            None => return false,
        };
        if !may_supply(ctx, d, l) || self.paths.sealed(ctx, heap, path, l) {
            return false;
        }
        let key = path_push(heap, path, Seg::Label(l));
        member_without_fallback(ctx, d, l) && (at.zero || ctx.request.lookup(key).is_none())
    }

    /// What the `given` of the member `l` of the instance of a frame reads may
    /// still change (`World.Unsettled`). It stops when the value that the request supplies
    /// for the member has no room to be walked.
    pub fn unsettled(&mut self, heap: &mut Heap, frame: usize, l: usize) -> Result<bool, Stop> {
        if self.supplies(heap, frame, l) {
            return Ok(true);
        }
        let ctx = self.ctx;
        let path = instance_path(heap, frame_instance(heap, frame));
        let key = path_push(heap, path, Seg::Label(l));
        match ctx.request.lookup(key) {
            None => Ok(false),
            Some(rv) => {
                let known = self.known_paths(heap, rv)?;
                if !shape_of_member(ctx, heap, frame, l, rv, &known) {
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
    fn known_paths(&mut self, heap: &Heap, rv: usize) -> Result<KnownPaths, Stop> {
        self.ctx.request.tree_room(rv)?;
        let mut known = KnownPaths::new();
        self.paths.know_value(self.ctx, heap, &mut known, rv);
        Ok(known)
    }

    /// The request value `rv` has the shape of the member `l` of the instance of a frame.
    /// It stops when the value has no room to be walked.
    pub fn shape(&mut self, heap: &Heap, frame: usize, l: usize, rv: usize) -> Result<bool, Stop> {
        let known = self.known_paths(heap, rv)?;
        Ok(shape_of_member(self.ctx, heap, frame, l, rv, &known))
    }

    /// Reading a unit along a path reads the list of the member `l` of an instance
    /// (`World.RowsRead`).
    fn rows_read(&self, heap: &mut Heap, instance: usize, l: usize, m_expr: usize) -> bool {
        if instance_argument(heap, instance, l).is_some() {
            return false;
        }
        let ctx = self.ctx;
        let path = instance_path(heap, instance);
        let key = path_push(heap, path, Seg::Label(l));
        let rows = match ctx.request.lookup(key) {
            Some(rv) => matches!(ctx.request.values[rv], ReqVal::Rows(_)),
            None => false,
        };
        rows || given_without_fallback(ctx, m_expr, l)
    }

    /// A `given` of a list of rows whose rows the request gives or that has no fallback
    /// (`RowsGiven`): its lists are the rows it makes, so it is no family.
    fn rows_given(&self, heap: &mut Heap, pi: Place) -> bool {
        let ctx = self.ctx;
        let (l, fb) = match &ctx.program.exprs.nodes[pi.expr] {
            Node::Given(l, fb) => (*l, *fb),
            _ => return false,
        };
        let instance = frame_instance(heap, pi.frame);
        if instance_argument(heap, instance, l).is_some() {
            return false;
        }
        let m = match ctx.member(instance_definition(heap, instance), l) {
            Some(m) => m,
            None => return false,
        };
        if Ctx::row_definition(&m.ty).is_none() {
            return false;
        }
        let path = instance_path(heap, instance);
        let key = path_push(heap, path, Seg::Label(l));
        let rows = match ctx.request.lookup(key) {
            Some(rv) => matches!(ctx.request.values[rv], ReqVal::Rows(_)),
            None => false,
        };
        rows || fb.is_none()
    }

    // ---------------------------------------------------------------------------------------
    // AInstanceAt and UnitReads

    /// The instances an element of a list may force to, with the places forcing it reads.
    fn forced_insts(
        &mut self,
        heap: &mut Heap,
        t: usize,
    ) -> Result<Vec<(usize, Option<Place>)>, Halt> {
        let mut out = Vec::new();
        match heap.cells[t] {
            Cell::Ready(v) => {
                if let Some(j) = instance_of_value(heap, v) {
                    out.push((j, None));
                }
            }
            Cell::Pending(e, f) => {
                let p = Place { frame: f, expr: e };
                let r = self.rep(p)?;
                let js = insts_of(heap, &r);
                let mut i = 0;
                while i < js.len() {
                    out.push((js[i], Some(p)));
                    i += 1;
                }
            }
            _ => panic!("BUG: a thunk id is a ready or a pending thunk"),
        }
        Ok(out)
    }

    /// `AInstanceAt.app`: the instances at the application `n` of an instance reached.
    fn app_children(
        &mut self,
        heap: &mut Heap,
        s: &Reached,
        n: usize,
    ) -> Result<Vec<Reached>, Halt> {
        let mut out = Vec::new();
        let d = instance_definition(heap, s.instance);
        let (owner, e) = match self.ctx.application(d, n) {
            Some(x) => x,
            None => return Ok(out),
        };
        let frame = make_frame(heap, s.instance, owner);
        let p = Place { frame, expr: e };
        let r = self.rep(p)?;
        let base = instance_path(heap, s.instance);
        let path = path_push(heap, base, Seg::Application(n));
        let js = insts_of(heap, &r);
        let pid = self.rule_id(p)?;
        let mut i = 0;
        while i < js.len() {
            if instance_path(heap, js[i]) == path {
                let mut reads = s.reads.copy();
                reads.insert(pid);
                out.push(Reached {
                    instance: js[i],
                    reads,
                });
            }
            i += 1;
        }
        Ok(out)
    }

    /// The place of the list of the member `l` of an instance when reading a unit along a path
    /// reads it (`World.RowsRead`).
    fn rows_place(&self, heap: &mut Heap, instance: usize, l: usize) -> Option<Place> {
        let d = instance_definition(heap, instance);
        match self.ctx.member(d, l) {
            Some(m) => {
                if self.rows_read(heap, instance, l, m.expr) {
                    let frame = make_frame(heap, instance, Some(l));
                    Some(Place {
                        frame,
                        expr: m.expr,
                    })
                } else {
                    None
                }
            }
            None => None,
        }
    }

    /// `AInstanceAt.row`: the rows of the list of the member `l` of an instance reached, at the
    /// position `k`, or at any position.
    fn row_children(
        &mut self,
        heap: &mut Heap,
        s: &Reached,
        l: usize,
        k: Option<usize>,
    ) -> Result<Vec<Reached>, Halt> {
        let mut out = Vec::new();
        let lp = match self.rows_place(heap, s.instance, l) {
            Some(p) => p,
            None => return Ok(out),
        };
        let r = self.recall(lp)?;
        let lid = self.rule_id(lp)?;
        let base = instance_path(heap, s.instance);
        let key = path_push(heap, base, Seg::Label(l));
        let mut need = None;
        let mut i = 0;
        while need.is_none() && i < r.elems.items.len() {
            room(out.len())?;
            match self.forced_insts(heap, r.elems.items[i]) {
                Ok(fs) => self.rows_of_element(heap, s, RowsAt { lid, key, k }, &fs, &mut out)?,
                Err(q) => need = Some(q),
            }
            i += 1;
        }
        match need {
            Some(q) => Err(q),
            None => Ok(out),
        }
    }

    /// The instances an element of a list may force to that are rows at a position (`at`), each
    /// with the reads of `s`, the list and the place forcing it reads.
    fn rows_of_element(
        &mut self,
        heap: &mut Heap,
        s: &Reached,
        at: RowsAt,
        fs: &[(usize, Option<Place>)],
        out: &mut Vec<Reached>,
    ) -> Result<(), Halt> {
        let mut j = 0;
        while j < fs.len() {
            if row_at(heap, fs[j].0, at.key, at.k) {
                let mut reads = s.reads.copy();
                reads.insert(at.lid);
                let forced = fs[j].1;
                if let Some(p) = forced {
                    self.insert_id(p, &mut reads)?;
                }
                out.push(Reached {
                    instance: fs[j].0,
                    reads,
                });
            }
            j += 1;
        }
        Ok(())
    }

    /// The walk along a path from the root (`AInstanceAt`), as its position in `walks`: one step from
    /// the walk along the path above it.
    fn walk(&mut self, heap: &mut Heap, path: usize) -> Result<usize, Halt> {
        self.room(heap)?;
        if self.walk_index.get(0, 0).is_none() {
            let root = make_instance(heap, self.ctx.program.root, 0, Vec::new());
            let first = Walk {
                state: Some((root, 0)),
                lists: 0,
            };
            self.walk_index.insert(0, 0, self.walks.len());
            self.walks.push(first);
        }
        let (mut k, steps) = known_above(heap, &self.walk_index, 0, path);
        let mut i = steps.len();
        while i > 0 {
            i -= 1;
            self.room(heap)?;
            let (p, before, s) = steps[i];
            let next = self.walk_step(heap, k, before, s)?;
            k = self.walks.len();
            self.walk_index.insert(p, 0, k);
            self.walks.push(next);
        }
        Ok(k)
    }

    /// One step of a walk, from the walk `k` along the path `before` by the part `s`: an
    /// application, or the position of a row after the label of its list. A label alone, and a
    /// position after no label, have no instance.
    fn walk_step(
        &mut self,
        heap: &mut Heap,
        k: usize,
        before: usize,
        s: Seg,
    ) -> Result<Walk, Halt> {
        match s {
            Seg::Application(n) => self.app_step(heap, k, n),
            Seg::Position(j) => match heap.cells[before] {
                Cell::PathPush(owner, Seg::Label(l)) => match self.walk_index.get(owner, 0) {
                    Some(o) => self.row_step(heap, o, l, j),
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
    fn state_of(&mut self, way: usize, step: &[Reached]) -> Result<Option<(usize, usize)>, Halt> {
        if step.is_empty() {
            return Ok(None);
        }
        let mut before = IdSet::new();
        before.insert(way);
        let next = self.add_way(step[0].reads.copy(), before)?;
        Ok(Some((step[0].instance, next)))
    }

    /// A new way, or a stop when there is no room for one more.
    fn add_way(&mut self, own: IdSet, before: IdSet) -> Result<usize, Halt> {
        room(self.ways.count())?;
        Ok(self.ways.add(own, before))
    }

    /// One application `n` of a walk: the instance at it of the instance at the end of the walk `k`.
    fn app_step(&mut self, heap: &mut Heap, k: usize, n: usize) -> Result<Walk, Halt> {
        let lists = self.walks[k].lists;
        let (instance, way) = match self.walks[k].state {
            Some(x) => x,
            None => return Ok(Walk { state: None, lists }),
        };
        let s = Reached {
            instance,
            reads: IdSet::new(),
        };
        let c = self.app_children(heap, &s, n)?;
        let state = self.state_of(way, &c)?;
        Ok(Walk { state, lists })
    }

    /// One row `[label l, position j]` of a walk: the row at it of the instance at the end of the
    /// walk `k`, and the lists of rows read on the way.
    fn row_step(&mut self, heap: &mut Heap, k: usize, l: usize, j: usize) -> Result<Walk, Halt> {
        let lists = self.walks[k].lists;
        let (instance, way) = match self.walks[k].state {
            Some(x) => x,
            None => return Ok(Walk { state: None, lists }),
        };
        let lp = match self.rows_place(heap, instance, l) {
            Some(p) => p,
            None => return Ok(Walk { state: None, lists }),
        };
        let mut own = IdSet::new();
        self.insert_id(lp, &mut own)?;
        let s = Reached {
            instance,
            reads: IdSet::new(),
        };
        let c = self.row_children(heap, &s, l, Some(j))?;
        let state = self.state_of(way, &c)?;
        let mut before = IdSet::new();
        before.insert(lists);
        before.insert(way);
        let lists = self.add_way(own, before)?;
        Ok(Walk { state, lists })
    }

    /// The ids of places, in a set.
    fn insert_ids(&mut self, ps: &[Place], into: &mut IdSet) -> Result<(), Halt> {
        let mut i = 0;
        while i < ps.len() {
            self.insert_id(ps[i], into)?;
            i += 1;
        }
        Ok(())
    }

    /// The id of a place, in a set.
    fn insert_id(&mut self, p: Place, into: &mut IdSet) -> Result<(), Halt> {
        let id = self.rule_id(p)?;
        into.insert(id);
        Ok(())
    }

    /// What reading a unit `(measure, unit)` at a key may read (`UnitReads`), as a way: the places
    /// on the way to an instance at a key that matches it and the size there, and the places on the
    /// way to a row on it and the list of that row.
    fn unit_reads_of(
        &mut self,
        heap: &mut Heap,
        key: usize,
        m: usize,
        u: usize,
    ) -> Result<usize, Halt> {
        let w = self.walk(heap, key)?;
        let expr = self.ctx.size_of_expr(m, u);
        let mut own = IdSet::new();
        let mut before = IdSet::new();
        before.insert(self.walks[w].lists);
        if let Some((instance, way)) = self.walks[w].state {
            self.size_read(heap, instance, expr, &mut own)?;
            before.insert(way);
        }
        self.add_way(own, before)
    }

    /// The size place `expr` of a unit at an instance, in `own`.
    fn size_read(
        &mut self,
        heap: &mut Heap,
        instance: usize,
        expr: usize,
        own: &mut IdSet,
    ) -> Result<(), Halt> {
        room(heap.cells.len())?;
        let frame = make_frame(heap, instance, None);
        self.insert_id(Place { frame, expr }, own)
    }

    // ---------------------------------------------------------------------------------------
    // The global reads of `openReads`

    /// The global reads of the `given` of the member `l` of the definition `d` that a request
    /// may yet supply (`OpenRead`), as place ids: what reading a unit that a value of its shape may
    /// name may read. The units are those of `graph::nameable_units`; every one may be named at
    /// every key of its site. So the reads are those of the instances `AInstanceAt` reaches at the
    /// sites of such units, and of the lists of rows on the ways to them.
    pub fn global_reads(&mut self, heap: &mut Heap, d: usize, l: usize) -> Result<IdSet, Stop> {
        if let Some(k) = self.globals.get((d, l, 0)) {
            return Ok(self.global_sets[k].copy());
        }
        let ctx = self.ctx;
        let units = nameable_units(ctx, d, l)?;
        let out = if units.is_empty() {
            IdSet::new()
        } else {
            self.unit_places(heap, &units)?
        };
        self.keep_globals(d, l, &out)?;
        Ok(out)
    }

    /// Keep the global reads of the `given` of the member `l` of the definition `d` (`globals`).
    fn keep_globals(&mut self, d: usize, l: usize, out: &IdSet) -> Result<(), Stop> {
        storage::room(self.global_sets.len())?;
        self.globals.insert((d, l, 0), self.global_sets.len());
        self.global_sets.push(out.copy());
        Ok(())
    }

    /// What reading a unit of `units` at a key of its site may read: the places of the global walk
    /// on a way to an instance that reads a size or a list, and those sizes and lists.
    fn unit_places(
        &mut self,
        heap: &mut Heap,
        units: &[(usize, usize, usize)],
    ) -> Result<IdSet, Stop> {
        let ctx = self.ctx;
        let edges = site_edges(ctx);
        let mut targets = vec![false; ctx.program.definitions.len()];
        mark_units(&mut targets, units);
        let leads = leads_to(&edges, targets);
        // every instance AInstanceAt reaches, with the reads of each step to it
        storage::room(heap.cells.len())?;
        let root = make_instance(heap, ctx.program.root, 0, Vec::new());
        let mut gw = GlobalWalk {
            insts: Vec::new(),
            index: KeyTable::new(),
            own: Vec::new(),
            steps: Vec::new(),
        };
        gw.insts.push(root);
        gw.index.insert((root, 0, 0), 0);
        self.global_walk(heap, units, &leads, &mut gw)?;
        #[cfg(test)]
        WALK_SEEN.with(|c| {
            let (st, ins) = c.get();
            c.set((st.max(gw.steps.len()), ins.max(gw.insts.len())));
        });
        let mut out = IdSet::new();
        let mut wanted = own_reads(&gw.own, &mut out);
        want_parents(&gw.steps, &mut wanted);
        step_reads(&gw.steps, &wanted, &mut out);
        Ok(out)
    }

    /// Every instance of a global walk, from its root: its children, its own places and
    /// the steps to its children.
    fn global_walk(
        &mut self,
        heap: &mut Heap,
        units: &[(usize, usize, usize)],
        leads: &[bool],
        gw: &mut GlobalWalk,
    ) -> Result<(), Stop> {
        let mut k = 0;
        while k < gw.insts.len() {
            storage::room(gw.steps.len())?;
            let i = gw.insts[k];
            let (children, mine) = self.global_step(heap, i, units, leads)?;
            gw.own.push(mine);
            global_steps(k, &children, gw);
            k += 1;
        }
        Ok(())
    }

    /// The children and the own places of one instance of a global walk (`global_children`), with
    /// every record they need computed first.
    fn global_step(
        &mut self,
        heap: &mut Heap,
        i: usize,
        units: &[(usize, usize, usize)],
        leads: &[bool],
    ) -> Result<(Vec<Reached>, IdSet), Stop> {
        let mut out = None;
        while out.is_none() {
            let mut mine = IdSet::new();
            match self.global_children(heap, i, units, leads, &mut mine) {
                Ok(children) => out = Some((children, mine)),
                Err(Halt::Stop(s)) => return Err(s),
                Err(Halt::Need(q)) => {
                    self.ensure(heap, q)?;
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
    fn global_children(
        &mut self,
        heap: &mut Heap,
        i: usize,
        units: &[(usize, usize, usize)],
        leads: &[bool],
        mine: &mut IdSet,
    ) -> Result<Vec<Reached>, Halt> {
        self.room(heap)?;
        let def = instance_definition(heap, i);
        // an instance that AInstanceAt reaches is at a site of its definition
        self.site_sizes(heap, i, def, units, mine)?;
        let s = Reached {
            instance: i,
            reads: IdSet::new(),
        };
        let mut children: Vec<Reached> = Vec::new();
        // AInstanceAt.app
        self.global_apps(heap, def, &s, leads, &mut children)?;
        // UnitReads.list and AInstanceAt.row
        let rows = self.global_member_rows(heap, i, def, leads, mine)?;
        push_reached(&mut children, &rows);
        Ok(children)
    }

    /// The rows of the members of the definition `def` of an instance `i`
    /// (`global_rows`).
    fn global_member_rows(
        &mut self,
        heap: &mut Heap,
        i: usize,
        def: usize,
        leads: &[bool],
        mine: &mut IdSet,
    ) -> Result<Vec<Reached>, Halt> {
        let mut children: Vec<Reached> = Vec::new();
        let count = member_count(self.ctx, def);
        let mut mi = 0;
        while mi < count {
            self.room(heap)?;
            room(children.len())?;
            let c = self.global_rows(heap, i, mi, leads, mine)?;
            push_reached(&mut children, &c);
            mi += 1;
        }
        Ok(children)
    }

    /// The instances at the applications of the definition `def` of an instance `s`
    /// (`AInstanceAt.app`) whose applied definition leads to a unit (`leads`), added to
    /// `children`. The place of an application whose definition leads to no unit is not read.
    fn global_apps(
        &mut self,
        heap: &mut Heap,
        def: usize,
        s: &Reached,
        leads: &[bool],
        children: &mut Vec<Reached>,
    ) -> Result<(), Halt> {
        let ctx = self.ctx;
        let entries_len = ctx.tables.application_of.entries.len();
        let mut a = 0;
        while a < entries_len {
            let key = ctx.tables.application_of.entries[a].key;
            if key.0 == def && applies_lead(ctx, def, key.1, leads) {
                self.room(heap)?;
                room(children.len())?;
                let c = self.app_children(heap, s, key.1)?;
                push_reached(children, &c);
            }
            a += 1;
        }
        Ok(())
    }

    /// In `mine`, the size places of the units of `units` of the site definition `sd` at the
    /// instance `i` (`UnitReads.size`).
    fn site_sizes(
        &mut self,
        heap: &mut Heap,
        i: usize,
        sd: usize,
        units: &[(usize, usize, usize)],
        mine: &mut IdSet,
    ) -> Result<(), Halt> {
        let mut u = 0;
        while u < units.len() {
            if units[u].0 == sd {
                let expr = self.ctx.size_of_expr(units[u].1, units[u].2);
                self.size_read(heap, i, expr, mine)?;
            }
            u += 1;
        }
        Ok(())
    }

    /// The rows of the member at the index `mi` of the definition of an instance `i`,
    /// when it is the first of its label, a way leads from the definition of its rows to a unit and
    /// reading a unit reads its list; in `mine` that list.
    fn global_rows(
        &mut self,
        heap: &mut Heap,
        i: usize,
        mi: usize,
        leads: &[bool],
        mine: &mut IdSet,
    ) -> Result<Vec<Reached>, Halt> {
        let def = instance_definition(heap, i);
        let (label, leads_here, first) = member_at(self.ctx, def, mi, leads);
        self.first_rows(heap, i, label, first && leads_here, mine)
    }

    /// The rows of the list of the label `label` of an instance `i`, when `lead` and it
    /// is a list of rows; in `mine` that list (`global_rows`). The list of a label that does not
    /// lead to a unit is not read.
    fn first_rows(
        &mut self,
        heap: &mut Heap,
        i: usize,
        label: usize,
        lead: bool,
        mine: &mut IdSet,
    ) -> Result<Vec<Reached>, Halt> {
        if lead {
            match self.rows_place(heap, i, label) {
                Some(lp) => self.lead_rows(heap, i, label, lp, mine),
                None => Ok(Vec::new()),
            }
        } else {
            Ok(Vec::new())
        }
    }

    /// The rows of the list `lp` of the label `label` of an instance `i`; in `mine` the
    /// list (`global_rows`).
    fn lead_rows(
        &mut self,
        heap: &mut Heap,
        i: usize,
        label: usize,
        lp: Place,
        mine: &mut IdSet,
    ) -> Result<Vec<Reached>, Halt> {
        self.insert_id(lp, mine)?;
        let s = Reached {
            instance: i,
            reads: IdSet::new(),
        };
        self.row_children(heap, &s, label, None)
    }

    // ---------------------------------------------------------------------------------------
    // The record of a place

    /// The abstract step at a place, with the sets of outcomes of the places it reads.
    fn astep(
        &mut self,
        heap: &mut Heap,
        id: usize,
        pi: Place,
        followed: Followed,
    ) -> Result<AResult, Halt> {
        let mut reps = ReadReps::with_followed(followed);
        // what the earlier runs needed: `ensure` computed every one of them before this run
        let asked = self.asked[id].to_vec();
        let missing = self.give_reps(&asked, &mut reps)?;
        if !missing.is_empty() {
            panic!(
                "BUG: a place that an earlier run of an abstract step needed has its record \
                 when the step runs again, not ({}, {})",
                missing[0].frame, missing[0].expr
            );
        }
        self.run_astep(heap, id, pi, reps)
    }

    /// Runs the abstract step until it has the sets of outcomes of every place it reads: after each
    /// run the sets of the places it needed are given, or those without a record are needed first.
    fn run_astep(
        &mut self,
        heap: &mut Heap,
        id: usize,
        pi: Place,
        first: ReadReps,
    ) -> Result<AResult, Halt> {
        let mut reps = first;
        let mut out = None;
        while out.is_none() {
            let mut more = Vec::new();
            self.runs = self.runs.saturating_add(1);
            #[cfg(test)]
            {
                self.runs_now[id] += 1;
                self.runs_at[id] = self.runs_at[id].max(self.runs_now[id]);
            }
            let run = abstract_step(self.ctx, heap, &reps, pi, &mut more);
            room(heap.cells.len())?;
            match run {
                Ok(r) => out = Some(r),
                Err(Halt::Stop(s)) => return Err(Halt::Stop(s)),
                Err(Halt::Need(q)) => {
                    room(more.len())?;
                    let mut needed = Vec::new();
                    needed.push(q);
                    needed.extend_from_slice(&more);
                    #[cfg(test)]
                    self.note_asked(id, &needed);
                    self.asked[id].extend_from_slice(&needed);
                    let missing = self.give_reps(&needed, &mut reps)?;
                    if !missing.is_empty() {
                        self.wanted = missing[1..].to_vec();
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

    /// Gives the sets of outcomes of those of `places` that have a record, and returns the others.
    fn give_reps(&mut self, places: &[Place], reps: &mut ReadReps) -> Result<Vec<Place>, Halt> {
        let mut missing = Vec::new();
        let mut i = 0;
        while i < places.len() {
            if !self.give_rep(places[i], reps)? {
                missing.push(places[i]);
            }
            i += 1;
        }
        Ok(missing)
    }

    /// Gives the set of outcomes of `p` when it has a record, and returns whether it has one.
    fn give_rep(&mut self, p: Place, reps: &mut ReadReps) -> Result<bool, Halt> {
        match self.rep(p) {
            Ok(r) => {
                reps.give(p, r);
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
    fn force_rep(&mut self, heap: &mut Heap, t: usize) -> Result<(Rep, Option<Place>), Halt> {
        match heap.cells[t] {
            Cell::Ready(v) => Ok((Rep::of_outcome(heap, Outcome::Val(v)), None)),
            Cell::Pending(e, f) => {
                let p = Place { frame: f, expr: e };
                Ok((self.rep(p)?, Some(p)))
            }
            _ => panic!("BUG: a thunk id is a ready or a pending thunk"),
        }
    }

    /// Every pending element of a list has its record: else the place of the first that has none, and
    /// in `wanted` those of the others. A rule that reads every element needs them all whatever their
    /// records are, so it runs again once and not once for each.
    fn elements_known(&mut self, heap: &Heap, elems: &IdSet) -> Result<(), Halt> {
        let mut missing = Vec::new();
        let mut i = 0;
        while i < elems.items.len() {
            if let Some(p) = pending_place(heap, elems.items[i]) {
                let id = self.rule_id(p)?;
                if !self.finished[id] {
                    missing.push(p);
                }
            }
            i += 1;
        }
        if missing.is_empty() {
            Ok(())
        } else {
            self.wanted = missing[1..].to_vec();
            Err(Halt::Need(missing[0]))
        }
    }

    /// The outcomes and reads of the elements of a `Top` list that a rule takes on its own
    /// (`MayOut.element`, `pick`; `MayRead'.element`, `pick`, `keyElem`): what forcing each
    /// explicit element may give, and the place of each pending one. The ready elements of the
    /// families are rigid values or instances that explicit elements force to (`fam_ready_kind`,
    /// `fam_insts`), so they add nothing.
    fn by_elements(
        &mut self,
        heap: &mut Heap,
        list: &Record,
        rep: &mut Rep,
        reads: &mut IdSet,
    ) -> Result<(), Halt> {
        if self.kind == Kind::Accepting {
            return self.late_outcomes(heap, &list.elems, rep);
        }
        self.elements_known(heap, &list.elems)?;
        let mut i = 0;
        while i < list.elems.items.len() {
            let (r, p) = self.force_rep(heap, list.elems.items[i])?;
            *rep = Rep::join(rep, &r);
            if let Some(p) = p {
                reads.insert(self.rule_id(p)?);
            }
            i += 1;
        }
        Ok(())
    }

    /// What forcing each element of a `Top` list may give in the accepting world (`Late.PickOut`): a
    /// pending one what the round before found.
    fn late_outcomes(&mut self, heap: &mut Heap, elems: &IdSet, rep: &mut Rep) -> Result<(), Halt> {
        let mut i = 0;
        while i < elems.items.len() {
            let r = self.late_rep(heap, elems.items[i])?;
            *rep = Rep::join(rep, &r);
            i += 1;
        }
        Ok(())
    }

    /// What forcing one element may give in the accepting world.
    fn late_rep(&mut self, heap: &mut Heap, t: usize) -> Result<Rep, Halt> {
        match heap.cells[t] {
            Cell::Ready(v) => Ok(Rep::of_outcome(heap, Outcome::Val(v))),
            Cell::Pending(e, f) => Ok(self.late(Place { frame: f, expr: e })?.rep),
            _ => panic!("BUG: a thunk id is a ready or a pending thunk"),
        }
    }

    /// The rule of a place from the sets of outcomes it reads: the abstract step, or `late_project`.
    fn step_of(
        &mut self,
        heap: &mut Heap,
        id: usize,
        pi: Place,
        followed: Followed,
    ) -> Result<AResult, Halt> {
        match self.late_operand(pi)? {
            Some((op, l, rep)) => self.late_project(heap, op, l, &rep),
            None => self.astep(heap, id, pi, followed),
        }
    }

    /// The operand, the label and the set of outcomes of the operand of a projection of a `Top`
    /// operand in the accepting world.
    fn late_operand(&mut self, pi: Place) -> Result<Option<(Place, usize, Rep)>, Halt> {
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
        let rep = self.rep(op)?;
        if rep.is_top() {
            Ok(Some((op, l, rep)))
        } else {
            Ok(None)
        }
    }

    /// `Late.AStep.member`, `Late.MayOut.lateMember`: a projection of the label `l` of a `Top`
    /// operand `op` may be every violation and rigid value, and what the member of each instance
    /// that the operand may be is.
    fn late_project(
        &mut self,
        heap: &mut Heap,
        op: Place,
        l: usize,
        orep: &Rep,
    ) -> Result<AResult, Halt> {
        let row = row_path(heap);
        let mut a = AResult {
            rep: Rep::Top(Parts::empty()),
            reads: Vec::new(),
        };
        a.reads.push(op);
        let js = insts_of(heap, orep);
        let mut k = 0;
        while k < js.len() {
            self.project_member(heap, js[k], l, row, &mut a)?;
            k += 1;
        }
        Ok(a)
    }

    /// What the member `l` of the instance `j` is, for `late_project`: read late at the path `row`
    /// of the rows that a request may yet give.
    fn project_member(
        &mut self,
        heap: &mut Heap,
        j: usize,
        l: usize,
        row: usize,
        a: &mut AResult,
    ) -> Result<(), Halt> {
        room(heap.cells.len())?;
        let p = match self.ctx.member(instance_definition(heap, j), l) {
            Some(m) => member_place(heap, j, l, m.expr),
            None => return Ok(()),
        };
        if instance_path(heap, j) == row {
            let r = self.late(p)?.rep;
            a.rep = Rep::join(&a.rep, &r);
        } else {
            let r = self.rep(p)?;
            if !r.is_empty() {
                a.reads.push(p);
            }
            a.rep = Rep::join(&a.rep, &r);
        }
        Ok(())
    }

    /// The record of the place of an id: the union of every rule of the world (see the module).
    fn compute(&mut self, heap: &mut Heap, id: usize) -> Result<Record, Halt> {
        self.room(heap)?;
        let pi = self.table.place(id);
        let (followed, ways) = self.named_by(heap, pi)?;
        self.room(heap)?;
        let a = self.step_of(heap, id, pi, followed)?;
        self.room(heap)?;
        let mut rep = a.rep.copy();
        let mut reads = IdSet::new();
        self.insert_ids(&a.reads, &mut reads)?;
        let mut el = Elems {
            elems: IdSet::new(),
            families: IdSet::new(),
        };
        let global = self.given_rules(heap, pi, &a.rep, &mut rep, &mut el)?;
        self.room(heap)?;
        self.element_rules(heap, pi, &mut rep, &mut reads)?;
        self.pick_rules(heap, pi, &mut rep, &mut reads)?;
        self.body_rules(heap, pi, &mut rep, &mut reads, &mut el)?;
        self.key_rules(heap, pi, &mut reads)?;
        self.room(heap)?;
        self.elements(heap, pi, &rep, &reads, &mut el)?;
        if rep.is_top() && !self.rows_given(heap, pi) {
            el.families.insert(id);
        }
        self.room(heap)?;
        Ok(Record {
            rep,
            elems: el.elems,
            families: el.families,
            reads,
            ways,
            global,
        })
    }

    /// For a `given` that no argument binds and that the request supplies: what is known of the paths
    /// that the supplied value names, and the ways of what reading its units reads
    /// (`MayRead'.supplied`), which hold every place on those paths that its rule reads.
    fn named_by(&mut self, heap: &mut Heap, pi: Place) -> Result<(Followed, IdSet), Halt> {
        let ctx = self.ctx;
        let mut ways = IdSet::new();
        let l = match &ctx.program.exprs.nodes[pi.expr] {
            Node::Given(l, _) => *l,
            _ => return Ok((Followed::new(), ways)),
        };
        let instance = frame_instance(heap, pi.frame);
        if instance_argument(heap, instance, l).is_some() {
            return Ok((Followed::new(), ways));
        }
        let path = instance_path(heap, instance);
        let key = path_push(heap, path, Seg::Label(l));
        let rv = match ctx.request.lookup(key) {
            Some(rv) => rv,
            None => return Ok((Followed::new(), ways)),
        };
        let run = follow_alone(ctx, heap, &mut self.named, &mut self.met, pi, (l, rv));
        let followed = match run {
            Ok(followed) => followed,
            Err(s) => return Err(Halt::Stop(s)),
        };
        self.room(heap)?;
        if shape_of_member(ctx, heap, pi.frame, l, rv, &followed.known) {
            ways = self.unit_ways(heap, &named(ctx, rv))?;
        }
        Ok((followed, ways))
    }

    /// The ways of what reading the units `fs` reads.
    fn unit_ways(&mut self, heap: &mut Heap, fs: &[(usize, usize, usize)]) -> Result<IdSet, Halt> {
        let mut ways = IdSet::new();
        let mut k = 0;
        while k < fs.len() {
            self.room(heap)?;
            ways.insert(self.unit_reads_of(heap, fs[k].0, fs[k].1, fs[k].2)?);
            k += 1;
        }
        Ok(ways)
    }

    /// The rules of a `given` that no argument binds: `supplied`, `opened`, `GivenRows`,
    /// `ElemFrom.fallback`; whether it has global reads (`OpenGiven`). `step`
    /// is the set of outcomes of the abstract step.
    fn given_rules(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        step: &Rep,
        rep: &mut Rep,
        el: &mut Elems,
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
        let unsettled = match self.unsettled(heap, pi.frame, l) {
            Ok(u) => u,
            Err(s) => return Err(Halt::Stop(s)),
        };
        if unsettled {
            self.supplied_rules(heap, pi, rep, el)?;
        }
        let m = match ctx.member(d, l) {
            Some(m) => m,
            None => panic!("BUG: a given is of a member of the definition of its frame"),
        };
        let global = self.supplies(heap, pi.frame, l);
        let path = instance_path(heap, instance);
        let key = path_push(heap, path, Seg::Label(l));
        let supplied = ctx.request.lookup(key);
        given_rows(ctx, heap, supplied, &m.ty, step, el)?;
        if supplied.is_none() {
            self.fallback_elements(pi.frame, fb, el)?;
        }
        Ok(global)
    }

    /// The elements of the fallback `fb` of a `given` in `frame` that no request value supplies
    /// (`ElemFrom.fallback`), in `el`.
    fn fallback_elements(
        &mut self,
        frame: usize,
        fb: Option<usize>,
        el: &mut Elems,
    ) -> Result<(), Halt> {
        if let Some(e) = fb {
            let r = self.recall(Place { frame, expr: e })?;
            if !r.rep.is_empty() {
                el.add(&r);
            }
        }
        Ok(())
    }

    /// `supplied`, `opened`: the outcomes a request that may yet change the place may supply, with
    /// their elements, and `Top`.
    fn supplied_rules(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        rep: &mut Rep,
        el: &mut Elems,
    ) -> Result<(), Halt> {
        let outs = supplied_outcomes(self.ctx, heap, pi, self.kind == Kind::Accepting);
        let mut k = 0;
        while k < outs.len() {
            *rep = Rep::add(heap, rep, outs[k]);
            if let Outcome::Val(v) = outs[k] {
                add_elements(heap, v, el)?;
            }
            k += 1;
        }
        *rep = Rep::join(rep, &Rep::Top(Parts::empty()));
        Ok(())
    }

    /// `MayOut.unknown`, `element`; `MayRead'.element`: the unknown element of a list.
    fn element_rules(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        rep: &mut Rep,
        reads: &mut IdSet,
    ) -> Result<(), Halt> {
        let ctx = self.ctx;
        if !is_element(ctx, heap, pi) {
            return Ok(());
        }
        *rep = Rep::join(rep, &Rep::Top(Parts::empty()));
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
                let lr = self.recall(lp)?;
                self.by_elements(heap, &lr, rep, reads)
            }
            None => Ok(()),
        }
    }

    /// `MayOut.pick`, `pickFree`; `MayRead'.pick`: a pick from a `Top` list.
    fn pick_rules(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        rep: &mut Rep,
        reads: &mut IdSet,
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
        let lr = self.recall(lp)?;
        if !lr.rep.is_top() {
            return Ok(());
        }
        *rep = Rep::join(rep, &Rep::Top(Parts::empty()));
        self.by_elements(heap, &lr, rep, reads)
    }

    /// `MayRead'.listOf`, `body`; `MayOut.product`, `changing`; `ElemFrom.map`: a list operator
    /// whose list may change.
    fn body_rules(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        rep: &mut Rep,
        reads: &mut IdSet,
        el: &mut Elems,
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
        if !self.rep(lp)?.is_top() {
            return Ok(());
        }
        reads.insert(self.rule_id(lp)?);
        let lt = thunk_pending(heap, l, pi.frame);
        let bf = frame_extend(heap, pi.frame, pi.expr, lt, 0);
        let bp = Place { frame: bf, expr: b };
        reads.insert(self.rule_id(bp)?);
        if product {
            let br = self.rep(bp)?;
            *rep = Rep::join(rep, &br);
        }
        *rep = Rep::join(rep, &Rep::Top(Parts::empty()));
        if map {
            // ElemFrom.map
            el.elems.insert(thunk_pending(heap, b, bf));
        }
        Ok(())
    }

    /// `MayRead'.keyElem`, `keyPlace`: `unique` and `index` of a `Top` list read each pending
    /// element and the key places of every instance it may force to, but not in the accepting world.
    fn key_rules(&mut self, heap: &mut Heap, pi: Place, reads: &mut IdSet) -> Result<(), Halt> {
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
        let lr = self.recall(lp)?;
        if !lr.rep.is_top() {
            return Ok(());
        }
        self.elements_known(heap, &lr.elems)?;
        let mut k = 0;
        while k < lr.elems.items.len() {
            self.key_reads(heap, lr.elems.items[k], reads)?;
            k += 1;
        }
        Ok(())
    }

    /// The reads of `keyElem` and `keyPlace` at one element of a `Top` list.
    fn key_reads(&mut self, heap: &mut Heap, t: usize, reads: &mut IdSet) -> Result<(), Halt> {
        let fs = self.forced_insts(heap, t)?;
        self.pending_read(heap, t, reads)?;
        let mut j = 0;
        while j < fs.len() {
            self.key_places(heap, fs[j].0, reads)?;
            j += 1;
        }
        Ok(())
    }

    /// The place of a pending element, in `reads`.
    fn pending_read(&mut self, heap: &Heap, t: usize, reads: &mut IdSet) -> Result<(), Halt> {
        match pending_place(heap, t) {
            Some(p) => {
                reads.insert(self.rule_id(p)?);
                Ok(())
            }
            None => Ok(()),
        }
    }

    /// The key places of an instance, in `reads`.
    fn key_places(&mut self, heap: &mut Heap, inst: usize, reads: &mut IdSet) -> Result<(), Halt> {
        let ctx = self.ctx;
        let n = key_len(ctx, heap, inst);
        let mut q = 0;
        while q < n {
            room(heap.cells.len())?;
            let kp = key_place(ctx, heap, inst, q);
            reads.insert(self.rule_id(kp)?);
            q += 1;
        }
        Ok(())
    }

    /// The elements of a place by `ElemFromE.list`, `pass`, `member`, `picked`, `head`, `tail`,
    /// `found` (and `FamOf` alike), from its outcomes and reads.
    fn elements(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        rep: &Rep,
        reads: &IdSet,
        el: &mut Elems,
    ) -> Result<(), Halt> {
        // list: the one list of a place that is not Top
        add_list_elements(heap, rep, el)?;
        self.pass_elements(heap, pi, reads, el)?;
        self.room(heap)?;
        self.member_elements(heap, pi, reads, el)?;
        self.picked_elements(heap, pi, el)?;
        self.room(heap)?;
        self.end_elements(heap, pi, el)?;
        self.find_elements(heap, pi, el)?;
        self.room(heap)?;
        self.late_elements(heap, pi, el)
    }

    /// `ElemFromE.pass`: the elements of every place read that the place passes on.
    fn pass_elements(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        reads: &IdSet,
        el: &mut Elems,
    ) -> Result<(), Halt> {
        let ctx = self.ctx;
        let mut k = 0;
        while k < reads.items.len() {
            let rho = self.table.place(reads.items[k]);
            if flows(ctx, heap, pi, rho) {
                let r = self.recall(rho)?;
                el.add(&r);
            }
            k += 1;
        }
        Ok(())
    }

    /// `ElemFromE.member`: the elements of the member of every instance a projection reads.
    fn member_elements(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        reads: &IdSet,
        el: &mut Elems,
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
        let orep = self.rep(op)?;
        let js = insts_of(heap, &orep);
        let mut k = 0;
        while k < js.len() {
            self.member_element(heap, js[k], l, reads, el)?;
            k += 1;
        }
        Ok(())
    }

    /// The elements of the member `l` of the instance `j`, when its place is read.
    fn member_element(
        &mut self,
        heap: &mut Heap,
        j: usize,
        l: usize,
        reads: &IdSet,
        el: &mut Elems,
    ) -> Result<(), Halt> {
        room(heap.cells.len())?;
        let ctx = self.ctx;
        if let Some(m) = ctx.member(instance_definition(heap, j), l) {
            let p = member_place(heap, j, l, m.expr);
            if let Some(pid) = self.table.id_of(p) {
                if reads.contains(pid) {
                    let r = self.recall(p)?;
                    el.add(&r);
                }
            }
        }
        Ok(())
    }

    /// `ElemFromE.picked`: the elements of every pending element of a `Top` list picked from, but not
    /// in the accepting world (`late_elements`).
    fn picked_elements(&mut self, heap: &mut Heap, pi: Place, el: &mut Elems) -> Result<(), Halt> {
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
        let lr = self.recall(lp)?;
        if !lr.rep.is_top() {
            return Ok(());
        }
        let mut k = 0;
        while k < lr.elems.items.len() {
            if let Some(p) = pending_place(heap, lr.elems.items[k]) {
                let r = self.recall(p)?;
                el.add(&r);
            }
            k += 1;
        }
        Ok(())
    }

    /// `ElemFromE.head`, `tail`: the elements of the first or last element of each list, when
    /// pending and its place has an outcome.
    fn end_elements(&mut self, heap: &mut Heap, pi: Place, el: &mut Elems) -> Result<(), Halt> {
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
        let lrep = self.rep(lp)?;
        let ls = lists_of(&lrep);
        let mut k = 0;
        while k < ls.len() {
            self.end_element(heap, ls[k], first, el)?;
            k += 1;
        }
        Ok(())
    }

    /// The elements of the first or last element of one list, when it is pending and its place has
    /// an outcome.
    fn end_element(
        &mut self,
        heap: &mut Heap,
        list: usize,
        first: bool,
        el: &mut Elems,
    ) -> Result<(), Halt> {
        room(heap.cells.len())?;
        let n =
            list_len(heap, list).expect("BUG: the lists of a set of outcomes are lists or tables");
        if n > 0 {
            let t = element(heap, list, if first { 0 } else { n - 1 });
            if let Some(p) = pending_place(heap, t) {
                let r = self.recall(p)?;
                if !r.rep.is_empty() {
                    el.add(&r);
                }
            }
        }
        Ok(())
    }

    /// `ElemFromE.found` of `find` over each of its lists.
    fn find_elements(&mut self, heap: &mut Heap, pi: Place, el: &mut Elems) -> Result<(), Halt> {
        let ctx = self.ctx;
        let (l, c) = match &ctx.program.exprs.nodes[pi.expr] {
            Node::Find(l, c) => (*l, *c),
            _ => return Ok(()),
        };
        let lp = Place {
            frame: pi.frame,
            expr: l,
        };
        let lrep = self.rep(lp)?;
        self.found_in_lists(heap, pi, &lists_of(&lrep), c, el)
    }

    fn found_in_lists(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        ls: &[usize],
        c: usize,
        el: &mut Elems,
    ) -> Result<(), Halt> {
        let mut k = 0;
        while k < ls.len() {
            self.found_elements(heap, pi, ls[k], c, el)?;
            k += 1;
        }
        Ok(())
    }

    /// `ElemFromE.found` over one list: the pending elements that may be found (`found_at`).
    fn found_elements(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        list: usize,
        cond: usize,
        el: &mut Elems,
    ) -> Result<(), Halt> {
        let cs = self.conditions(heap, pi, list, cond)?;
        let mut k = 0;
        while k < cs.reps.len() {
            if let Some(p) = pending_place(heap, cs.ts[k]) {
                if found_at(heap, &cs.reps, &cs.forced, k) {
                    let r = self.recall(p)?;
                    el.add(&r);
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
    fn conditions(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        list: usize,
        cond: usize,
    ) -> Result<Conditions, Halt> {
        let n =
            list_len(heap, list).expect("BUG: the lists of a set of outcomes are lists or tables");
        let mut ts = Vec::new();
        let mut reps: Vec<Rep> = Vec::new();
        let mut forced = Vec::new();
        let mut go = true;
        while go && reps.len() < n {
            let (t, r, f) = self.condition(heap, pi, list, cond, reps.len())?;
            go = may_bool(heap, false, &r);
            ts.push(t);
            reps.push(r);
            forced.push(f);
        }
        Ok(Conditions { ts, reps, forced })
    }

    /// The element `k` of a list that `find` reads the condition of: its thunk, the set of its
    /// condition place, and whether it may be forced.
    fn condition(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        list: usize,
        cond: usize,
        k: usize,
    ) -> Result<(usize, Rep, bool), Halt> {
        room(heap.cells.len())?;
        let t = element(heap, list, k);
        let cp = element_place(heap, pi.expr, pi.frame, t, k + 1, cond);
        let r = self.rep(cp)?;
        // whether the element may be forced is read only where its condition may be `true`
        // (`found_at`, `find_completes`): elsewhere `find` does not read the element
        let f = match pending_place(heap, t) {
            Some(p) if may_bool(heap, true, &r) => !self.rep(p)?.is_empty(),
            _ => true,
        };
        Ok((t, r, f))
    }

    /// `ElemFromE.lateElement`, `latePicked`, `lateMember`, in the accepting world: the elements
    /// that the round before found of the pending elements of the list of an unknown element, of
    /// those of a `Top` list picked from, and of the member of the instance at `row_path` that a
    /// projection of a `Top` operand may be of.
    fn late_elements(&mut self, heap: &mut Heap, pi: Place, el: &mut Elems) -> Result<(), Halt> {
        if self.kind == Kind::Widening {
            return Ok(());
        }
        self.late_of_element(heap, pi, el)?;
        self.late_of_pick(heap, pi, el)?;
        self.room(heap)?;
        self.late_of_members(heap, pi, el)
    }

    /// `ElemFromE.lateElement`.
    fn late_of_element(&mut self, heap: &mut Heap, pi: Place, el: &mut Elems) -> Result<(), Halt> {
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
                let lr = self.recall(lp)?;
                self.late_pending(heap, &lr.elems, el)
            }
            None => Ok(()),
        }
    }

    /// `ElemFromE.latePicked`.
    fn late_of_pick(&mut self, heap: &mut Heap, pi: Place, el: &mut Elems) -> Result<(), Halt> {
        let l = match picks_from(&self.ctx.program.exprs.nodes[pi.expr]) {
            Some(l) => l,
            None => return Ok(()),
        };
        let lp = Place {
            frame: pi.frame,
            expr: l,
        };
        let lr = self.recall(lp)?;
        if lr.rep.is_top() {
            self.late_pending(heap, &lr.elems, el)
        } else {
            Ok(())
        }
    }

    /// The late elements of the place of every pending element among `elems`.
    fn late_pending(&mut self, heap: &mut Heap, elems: &IdSet, el: &mut Elems) -> Result<(), Halt> {
        let mut k = 0;
        while k < elems.items.len() {
            if let Some(p) = pending_place(heap, elems.items[k]) {
                self.late_add(p, el)?;
            }
            k += 1;
        }
        Ok(())
    }

    /// The elements that the round before found of a place, when it found an outcome of it.
    fn late_add(&mut self, p: Place, el: &mut Elems) -> Result<(), Halt> {
        let r = self.late(p)?;
        if !r.rep.is_empty() {
            el.elems.insert_all(&r.elems);
        }
        Ok(())
    }

    /// `ElemFromE.lateMember`.
    fn late_of_members(&mut self, heap: &mut Heap, pi: Place, el: &mut Elems) -> Result<(), Halt> {
        match self.late_operand(pi)? {
            Some((_, l, orep)) => {
                let row = row_path(heap);
                let js = insts_of(heap, &orep);
                let mut k = 0;
                while k < js.len() {
                    self.late_of_member(heap, js[k], l, row, el)?;
                    k += 1;
                }
                Ok(())
            }
            None => Ok(()),
        }
    }

    /// The late elements of the member `l` of the instance `j`, when its path is `row`.
    fn late_of_member(
        &mut self,
        heap: &mut Heap,
        j: usize,
        l: usize,
        row: usize,
        el: &mut Elems,
    ) -> Result<(), Halt> {
        room(heap.cells.len())?;
        if instance_path(heap, j) != row {
            return Ok(());
        }
        match self.ctx.member(instance_definition(heap, j), l) {
            Some(m) => {
                let p = member_place(heap, j, l, m.expr);
                self.late_add(p, el)
            }
            None => Ok(()),
        }
    }
}

#[cfg(test)]
mod tests;
