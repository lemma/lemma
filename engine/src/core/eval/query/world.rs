//! The world of a query (design A, L.3; Lean `Specification/Ir/QueryWorld.lean`): the record of
//! every place that a query computes, for the world of the requests that widen the request
//! (`Ctx.widening`, for `query`) or of those that a plan may accept (`Ctx.accepting`, for `must`).
//!
//! A record is computed for a canonical place only (design A.7, `canon.rs`): the place with the
//! root of each region on its path, outermost first, swapped for the first root met of its class
//! (`OneClass`: definition, rows, and whether `AInstanceAt` reaches it). The record of another
//! place is the record of its canonical place, swapped back (`world_rename`, `openRead_iff`: the
//! global reads are a set that the swap maps onto itself, so they are kept apart, by member).
//!
//! Records are computed on demand, with an explicit stack: a rule that needs the record of a place
//! that has none yet gives that place (`Err`), which is computed first, together with the other
//! places the abstract step reads whatever their records are (`abstract_step`, `more`). Every
//! place that a rule of a good place reads or takes as a premise is lower in `μ` (`RankedWorld`),
//! so the demand never comes back to a place whose computation is under way; if it does, that is a
//! bug, and it panics. When the step of a place runs again, the places that its earlier runs
//! needed are given at once (`asked`), so each run reads every set once.
//!
//! The record of a place is the union of what each rule of the world gives, from the records of
//! lower places:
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
    path_segments, thunk_pending,
};
use crate::eval::context::Ctx;
use crate::eval::given::{path_pending, shape_of_member};
use crate::eval::heap::{Cell, Heap, Seg};
use crate::eval::intake::key_of_member;
use crate::eval::keyed::{key_len, key_place};
use crate::eval::outcome::{Outcome, Place};
use crate::eval::query::astep::{
    abstract_step, is_element, key_rows, supplied_outcomes, AResult, ReadReps,
};
use crate::eval::query::canon::{
    all_below, first_root, has_zero, innermost_root, path_of, zero_to_one, Renamer, Swap,
};
use crate::eval::query::decide::{found_at, may_bool};
use crate::eval::query::graph::{leads_to_units, nameable_units, site_edges};
use crate::eval::query::table::{DepthTable, IdSet, Parts, PlaceTable, Record, Rep};
use crate::eval::reads::element_place;
use crate::eval::request::ReqVal;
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

/// A `given` in a frame: the frame, the label of its member, and its fallback.
#[derive(Clone, Copy)]
struct GivenAt {
    frame: usize,
    l: usize,
    fb: Option<usize>,
}

/// An instance that `AInstanceAt` may reach, with every place read on some way to it.
pub struct Reached {
    pub instance: usize,
    pub reads: IdSet,
}

/// The global reads of a member (`OpenRead`), over canonical places (design A.7, `openRead_iff`:
/// they are a set that the swap of two roots of one class maps onto itself). `places` are
/// canonical place ids. A place with no root on the path of its instance stands for itself; one
/// whose innermost root is `r` (the first root of its class) stands for the place with `r` swapped
/// for every root that `edges` spell for `r`. An edge `(from, path, to)` of path ids spells for
/// the first root `to` every root spelled for the first root `from` followed by `path`; the empty
/// path spells itself. `path` ends in a label and the position `0`.
pub struct Globals {
    pub places: IdSet,
    pub edges: Vec<ClassEdge>,
}

/// An edge of `Globals`: (first root, path, first root), as path ids.
pub type ClassEdge = (usize, usize, usize);

impl Globals {
    pub fn copy(&self) -> Globals {
        Globals {
            places: self.places.copy(),
            edges: self.edges.clone(),
        }
    }
}

/// The world: the context, which world, the limits, and the records.
pub struct World<'c> {
    pub ctx: Ctx<'c>,
    pub kind: Kind,
    pub rows_limit: usize,
    pub depth_limit: usize,
    pub table: PlaceTable,
    /// Per place id: the id of its canonical place, once decided.
    canon: Vec<Option<usize>>,
    /// Per place id: the swaps that make it its canonical place, in order.
    swaps: Vec<Vec<Swap>>,
    /// Per place id: its record in the table is that of the place.
    finished: Vec<bool>,
    /// Per place id: its computation is under way (it is on the stack of `ensure` and was
    /// advanced), so it is below every place on the stack above it in `μ`.
    waiting: Vec<bool>,
    /// Per place id whose record is not computed yet: the places the earlier runs of its abstract
    /// step needed, in order.
    asked: Vec<Vec<Place>>,
    /// The places the last run of an abstract step needed after the one it gave as `Err`, without a
    /// record yet: for `ensure` to compute next.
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
    /// Per place id: the runs of its abstract step (tests).
    #[cfg(test)]
    pub runs_at: Vec<usize>,
    /// (definition, rows, reached) of a class to its first root met.
    classes: KeyTable,
    /// A root to whether `AInstanceAt` reaches it (1) or not (0).
    reached: KeyTable,
    renamer: Renamer,
    depths: DepthTable,
    /// (definition, label, 0) of a member to its global reads in `global_sets`.
    globals: KeyTable,
    global_sets: Vec<Globals>,
}

/// The expression is the `given` of the member `l` with no fallback.
fn given_without_fallback(ctx: Ctx, expr: usize, l: usize) -> bool {
    match &ctx.program.exprs.nodes[expr] {
        Node::Given(x, None) => *x == l,
        _ => false,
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

/// A global walk (`World::global_reads_of`): the canonical instances reached, in order, with an
/// index; per instance the size places and lists of rows it reads; the steps (parent, child, the
/// places the step reads); and the edges of `Globals` made.
struct GlobalWalk {
    insts: Vec<usize>,
    index: KeyTable,
    own: Vec<IdSet>,
    steps: Vec<(usize, usize, IdSet)>,
    made: KeyTable,
}

/// The elements of a value that is a list or a table (none of another value).
fn add_elements(heap: &mut Heap, v: usize, el: &mut Elems) {
    let n = list_len(heap, v).unwrap_or(0);
    let mut j = 0;
    while j < n {
        el.elems.insert(element(heap, v, j));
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
fn add_list_elements(heap: &mut Heap, rep: &Rep, el: &mut Elems) {
    let ls = lists_of(rep);
    let mut k = 0;
    while k < ls.len() {
        add_elements(heap, ls[k], el);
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
fn given_rows(
    ctx: Ctx,
    heap: &mut Heap,
    supplied: Option<usize>,
    ty: &Ty,
    step: &Rep,
    el: &mut Elems,
) {
    let rows = match supplied {
        Some(rv) => matches!(ctx.request.values[rv], ReqVal::Rows(_)),
        None => false,
    };
    if rows && Ctx::row_definition(ty).is_some() {
        add_list_elements(heap, step, el);
    }
}

/// The position after the label at `i` of a key, if one follows it.
fn position_after(segs: &[Seg], i: usize) -> Option<usize> {
    if i + 1 < segs.len() {
        let s = segs[i + 1];
        match s {
            Seg::Position(j) => Some(j),
            Seg::Label(_) | Seg::Application(_) => None,
        }
    } else {
        None
    }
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

/// The units that a request value names (`ReqVal.Names`): the factors of its amounts, also in a
/// range and in a list.
fn named(ctx: Ctx, rv: usize) -> Vec<(usize, usize, usize)> {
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
                    out.push((fs[i].path, fs[i].measure, fs[i].unit));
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
    pub fn new(ctx: Ctx<'c>, kind: Kind, rows_limit: usize, depth_limit: usize) -> World<'c> {
        if kind == Kind::Accepting && !ctx.request.entries.is_empty() {
            panic!("BUG: the accepting world is of the request that supplies nothing");
        }
        World {
            ctx,
            kind,
            rows_limit,
            depth_limit,
            table: PlaceTable::new(),
            canon: Vec::new(),
            swaps: Vec::new(),
            finished: Vec::new(),
            waiting: Vec::new(),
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
            classes: KeyTable::new(),
            reached: KeyTable::new(),
            renamer: Renamer::new(),
            depths: DepthTable::new(),
            globals: KeyTable::new(),
            global_sets: Vec::new(),
        }
    }

    /// The id of a place in the table.
    pub fn id(&mut self, p: Place) -> usize {
        let id = self.table.add(p);
        while self.canon.len() < self.table.len() {
            self.canon.push(None);
            self.swaps.push(Vec::new());
            self.finished.push(false);
            self.waiting.push(false);
            self.asked.push(Vec::new());
            #[cfg(test)]
            self.asked_peak.push(0);
            #[cfg(test)]
            self.runs_at.push(0);
        }
        id
    }

    /// The canonical id of a place id, once decided.
    pub fn canonical(&self, id: usize) -> Option<usize> {
        self.canon[id]
    }

    /// The swaps that make a place id its canonical place.
    pub fn swaps_of(&self, id: usize) -> &[Swap] {
        &self.swaps[id]
    }

    // ---------------------------------------------------------------------------------------
    // Records, on demand

    /// The record of a place, when it is known: that of its canonical place, swapped back.
    fn recall(&mut self, heap: &mut Heap, p: Place) -> Result<Record, Place> {
        let id = self.id(p);
        if !self.finished[id] {
            match self.canon[id] {
                Some(c) if self.finished[c] => self.materialize(heap, id, c),
                _ => return Err(p),
            }
        }
        Ok(self.table.record(id).copy())
    }

    /// The set of outcomes of a place, when it is known.
    fn rep(&mut self, heap: &mut Heap, p: Place) -> Result<Rep, Place> {
        Ok(self.recall(heap, p)?.rep)
    }

    /// Give a place id the record of its canonical place, swapped back (`world_rename`): a rigid
    /// value holds no key and stays. The reads and families go through the swaps as places, and
    /// only their final images get ids.
    fn materialize(&mut self, heap: &mut Heap, id: usize, c: usize) {
        let mut rep = self.table.record(c).rep.copy();
        let mut elems = self.table.record(c).elems.copy();
        let global = self.table.record(c).global;
        let mut families = places_in(&self.table, &self.table.record(c).families);
        let mut reads = places_in(&self.table, &self.table.record(c).reads);
        let n = self.swaps[id].len();
        let mut k = n;
        while k > 0 {
            k -= 1;
            let s = self.swaps[id][k];
            rep = self.swap_rep(heap, s, &rep);
            elems = self.swap_ids(heap, s, &elems);
            families = self.swap_places(heap, s, &families);
            reads = self.swap_places(heap, s, &reads);
        }
        let r = Record {
            rep,
            elems,
            families: self.ids_of(&families),
            reads: self.ids_of(&reads),
            global,
        };
        self.table.set(id, r);
        self.finished[id] = true;
    }

    /// The ids of places, a set in their order.
    fn ids_of(&mut self, ps: &[Place]) -> IdSet {
        let mut out = IdSet::new();
        let mut i = 0;
        while i < ps.len() {
            out.insert(self.id(ps[i]));
            i += 1;
        }
        out
    }

    fn swap_ids(&mut self, heap: &mut Heap, s: Swap, set: &IdSet) -> IdSet {
        let mut out = IdSet::new();
        let mut i = 0;
        while i < set.items.len() {
            out.insert(self.renamer.cell(heap, s, set.items[i]));
            i += 1;
        }
        out
    }

    /// Places swapped, in their order.
    fn swap_places(&mut self, heap: &mut Heap, s: Swap, ps: &[Place]) -> Vec<Place> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < ps.len() {
            out.push(self.renamer.place(heap, s, ps[i]));
            i += 1;
        }
        out
    }

    fn swap_parts(&mut self, heap: &mut Heap, s: Swap, p: &Parts) -> Parts {
        Parts {
            lists: self.swap_ids(heap, s, &p.lists),
            insts: self.swap_ids(heap, s, &p.insts),
            other: self.swap_ids(heap, s, &p.other),
        }
    }

    /// A set of outcomes swapped: a rigid value holds no key and stays.
    fn swap_rep(&mut self, heap: &mut Heap, s: Swap, rep: &Rep) -> Rep {
        match rep {
            Rep::Top(p) => Rep::Top(self.swap_parts(heap, s, p)),
            Rep::Single(v) => Rep::Single(*v),
            Rep::Plain(f, p) => Rep::Plain(*f, self.swap_parts(heap, s, p)),
        }
    }

    /// One move of the demand for a place id: decide its canonical place, then its record.
    fn advance(&mut self, heap: &mut Heap, id: usize) -> Result<(), Place> {
        if self.finished[id] {
            return Ok(());
        }
        if self.canon[id].is_none() {
            self.canonicalize(heap, id)?;
        }
        let c = match self.canon[id] {
            Some(c) => c,
            None => panic!("BUG: a place has a canonical place once decided"),
        };
        if c != id {
            if self.finished[c] {
                self.materialize(heap, id, c);
                return Ok(());
            }
            return Err(self.table.place(c));
        }
        let r = self.compute(heap, self.table.place(id))?;
        self.table.set(id, r);
        self.finished[id] = true;
        self.asked[id] = Vec::new();
        Ok(())
    }

    /// Compute the record of a place and of every place it needs, lower places first. Its id.
    pub fn ensure(&mut self, heap: &mut Heap, p: Place) -> usize {
        let id0 = self.id(p);
        let mut stack = Vec::new();
        stack.push(id0);
        while !stack.is_empty() {
            let n = stack.len();
            let top = stack[n - 1];
            self.waiting[top] = true;
            match self.advance(heap, top) {
                Ok(()) => {
                    self.waiting[top] = false;
                    stack.resize(n - 1, 0);
                }
                Err(q) => {
                    // `q` first, then the other places the step needs, in order
                    let more = self.wanted.to_vec();
                    self.wanted = Vec::new();
                    let mut k = more.len();
                    while k > 0 {
                        k -= 1;
                        self.push_need(more[k], &mut stack);
                    }
                    self.push_need(q, &mut stack);
                }
            }
        }
        id0
    }

    /// Put a place that a place under way needs on top of the stack of `ensure`. A place on the
    /// stack whose computation is not under way is moved to the top, to be computed first, so the
    /// stack holds each place once.
    fn push_need(&mut self, q: Place, stack: &mut Vec<usize>) {
        let qid = self.id(q);
        if self.waiting[qid] {
            panic!(
                "BUG: the places of the world are decided in the order μ, but ({}, {}) needs \
                 itself",
                q.frame, q.expr
            );
        }
        let n = stack.len();
        let mut k = 0;
        while k < n && stack[k] != qid {
            k += 1;
        }
        if k < n {
            // the entries above it move down by one, and it goes on top
            while k + 1 < n {
                stack[k] = stack[k + 1];
                k += 1;
            }
            stack[n - 1] = qid;
        } else {
            stack.push(qid);
        }
        #[cfg(test)]
        if stack.len() > self.stack_peak {
            self.stack_peak = stack.len();
        }
    }

    /// The record of a place (`ARec.Rep`).
    pub fn record(&mut self, heap: &mut Heap, p: Place) -> Record {
        self.ensure(heap, p);
        match self.recall(heap, p) {
            Ok(r) => r,
            Err(_) => panic!("BUG: a place has its record once ensured"),
        }
    }

    /// Whether the list of a place may change (`World.Changes`): a good place changes exactly when
    /// it may have a `present` source (`FamilyUnobserved.changes`, `World.IsFix`).
    pub fn changes(&mut self, heap: &mut Heap, p: Place) -> bool {
        self.record(heap, p).rep.is_top()
    }

    // ---------------------------------------------------------------------------------------
    // Canonical places

    /// Decide the canonical place of a place id: swap each root on the path of its instance,
    /// outermost first, for the first root met of its class.
    fn canonicalize(&mut self, heap: &mut Heap, id: usize) -> Result<(), Place> {
        let mut cur = self.table.place(id);
        let mut swaps: Vec<Swap> = Vec::new();
        let mut start = 0;
        let mut more = true;
        while more {
            let path = instance_path(heap, frame_instance(heap, cur.frame));
            let segs = path_segments(heap, path);
            match first_root(&segs, start + 1) {
                None => more = false,
                Some(len) => {
                    let root = path_of(heap, &segs[..len]);
                    let rep = self.class_root(heap, root)?;
                    if rep != root {
                        if !all_below(heap, cur.frame, root) {
                            panic!("BUG: a place below a root holds only keys below the root");
                        }
                        let s = Swap { a: root, b: rep };
                        swaps.push(s);
                        cur = self.renamer.place(heap, s, cur);
                    }
                    start = path_segments(heap, rep).len();
                }
            }
        }
        let c = self.id(cur);
        self.canon[id] = Some(c);
        self.swaps[id] = swaps;
        if self.canon[c].is_none() {
            self.canon[c] = Some(c);
        }
        Ok(())
    }

    /// The first root met of the class of a root (`OneClass`). In the widening world a place below
    /// a root that `AInstanceAt` does not reach is never needed (`known_class`), so meeting one is
    /// a bug.
    fn class_root(&mut self, heap: &mut Heap, root: usize) -> Result<usize, Place> {
        let one = zero_to_one(heap, root);
        let dd = match self.ctx.site(heap, one) {
            Some(d) => d,
            None => panic!("BUG: a root is the row of a list at a site (IsRoot)"),
        };
        let rows = key_rows(heap, root);
        let reached = self.root_reached(heap, root, dd)?;
        if self.kind == Kind::Widening && !reached {
            panic!("BUG: in the widening world a place below a root is below a reached root");
        }
        let key = (dd, rows, if reached { 1 } else { 0 });
        self.classes.insert(key, root);
        match self.classes.get(key) {
            Some(r) => Ok(r),
            None => panic!("BUG: a class has its first root once inserted"),
        }
    }

    /// Whether `AInstanceAt` reaches the row with no arguments of `dd` at a root (`Reached`).
    fn root_reached(&mut self, heap: &mut Heap, root: usize, dd: usize) -> Result<bool, Place> {
        if let Some(x) = self.reached.get((root, 0, 0)) {
            return Ok(x == 1);
        }
        let target = make_instance(heap, dd, root, Vec::new());
        let (states, _) = self.walk(heap, root, false)?;
        let mut found = false;
        let mut i = 0;
        while !found && i < states.len() {
            found = states[i].instance == target;
            i += 1;
        }
        self.reached.insert((root, 0, 0), if found { 1 } else { 0 });
        Ok(found)
    }

    // ---------------------------------------------------------------------------------------
    // The request of the world

    /// A request of the world may yet supply the member `l` of the instance of a frame
    /// (`World.Supplies`): a key that matches its key is open. The site and `Sealed` read a
    /// position only as at least 1, so every matching key is of a member or none is; with a
    /// position `0` some matching key is not one that the request has.
    pub fn supplies(&mut self, heap: &mut Heap, frame: usize, l: usize) -> bool {
        let ctx = self.ctx;
        let path = instance_path(heap, frame_instance(heap, frame));
        let one = zero_to_one(heap, path);
        let k1 = path_push(heap, one, Seg::Label(l));
        if !key_of_member(ctx, heap, k1) {
            return false;
        }
        match self.kind {
            Kind::Accepting => true,
            Kind::Widening => {
                let no_fallback = match ctx.site(heap, one) {
                    Some(d) => match ctx.member(d, l) {
                        Some(m) => given_without_fallback(ctx, m.expr, l),
                        None => false,
                    },
                    None => false,
                };
                let key = path_push(heap, path, Seg::Label(l));
                no_fallback && (has_zero(heap, path) || ctx.request.lookup(key).is_none())
            }
        }
    }

    /// What the `given` of the member `l` of the instance of a frame, of type `ty`, reads may
    /// still change (`World.Unsettled`).
    pub fn unsettled(&mut self, heap: &mut Heap, frame: usize, l: usize, ty: &Ty) -> bool {
        if self.supplies(heap, frame, l) {
            return true;
        }
        let ctx = self.ctx;
        let path = instance_path(heap, frame_instance(heap, frame));
        let key = path_push(heap, path, Seg::Label(l));
        match ctx.request.lookup(key) {
            None => false,
            Some(rv) => {
                if !shape_of_member(ctx, heap, frame, l, ty, rv) {
                    return false;
                }
                let fs = named(ctx, rv);
                let mut pending = false;
                let mut i = 0;
                while !pending && i < fs.len() {
                    pending = path_pending(ctx, heap, fs[i].0);
                    i += 1;
                }
                pending
            }
        }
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
    ) -> Result<Vec<(usize, Option<Place>)>, Place> {
        let mut out = Vec::new();
        match heap.cells[t] {
            Cell::Ready(v) => {
                if let Some(j) = instance_of_value(heap, v) {
                    out.push((j, None));
                }
            }
            Cell::Pending(e, f) => {
                let p = Place { frame: f, expr: e };
                let r = self.rep(heap, p)?;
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
    ) -> Result<Vec<Reached>, Place> {
        let mut out = Vec::new();
        let d = instance_definition(heap, s.instance);
        let (owner, e) = match self.ctx.application(d, n) {
            Some(x) => x,
            None => return Ok(out),
        };
        let frame = make_frame(heap, s.instance, owner);
        let p = Place { frame, expr: e };
        let r = self.rep(heap, p)?;
        let base = instance_path(heap, s.instance);
        let path = path_push(heap, base, Seg::Application(n));
        let js = insts_of(heap, &r);
        let pid = self.id(p);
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
    ) -> Result<Vec<Reached>, Place> {
        let mut out = Vec::new();
        let lp = match self.rows_place(heap, s.instance, l) {
            Some(p) => p,
            None => return Ok(out),
        };
        let r = self.recall(heap, lp)?;
        let lid = self.id(lp);
        let base = instance_path(heap, s.instance);
        let key = path_push(heap, base, Seg::Label(l));
        let mut need = None;
        let mut i = 0;
        while need.is_none() && i < r.elems.items.len() {
            match self.forced_insts(heap, r.elems.items[i]) {
                Ok(fs) => self.rows_of_element(heap, s, RowsAt { lid, key, k }, &fs, &mut out),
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
    ) {
        let mut j = 0;
        while j < fs.len() {
            if row_at(heap, fs[j].0, at.key, at.k) {
                let mut reads = s.reads.copy();
                reads.insert(at.lid);
                let forced = fs[j].1;
                if let Some(p) = forced {
                    self.insert_id(p, &mut reads);
                }
                out.push(Reached {
                    instance: fs[j].0,
                    reads,
                });
            }
            j += 1;
        }
    }

    /// Merge instances reached: one per instance, with the union of the reads.
    fn merge(into: &mut Vec<Reached>, index: &mut KeyTable, add: Vec<Reached>) {
        let mut i = 0;
        while i < add.len() {
            match index.get((add[i].instance, 0, 0)) {
                Some(k) => {
                    into[k].reads.insert_all(&add[i].reads);
                }
                None => {
                    index.insert((add[i].instance, 0, 0), into.len());
                    into.push(Reached {
                        instance: add[i].instance,
                        reads: add[i].reads.copy(),
                    });
                }
            }
            i += 1;
        }
    }

    /// Walk a key from the root (`AInstanceAt`): the instances at the end with their reads, and the
    /// reads of `UnitReads.list` on the way (the lists of rows read before each row of the key).
    /// When `wild`, a position `j ≥ 1` of the key is also matched by the position `0`
    /// (`Key.Matches`).
    fn walk(
        &mut self,
        heap: &mut Heap,
        key: usize,
        wild: bool,
    ) -> Result<(Vec<Reached>, IdSet), Place> {
        let segs = path_segments(heap, key);
        let mut states = Vec::new();
        let root = make_instance(heap, self.ctx.program.root, 0, Vec::new());
        states.push(Reached {
            instance: root,
            reads: IdSet::new(),
        });
        let mut lists = IdSet::new();
        let (states, i) = self.walk_steps(heap, &segs, states, wild, &mut lists)?;
        if i > segs.len() {
            panic!("BUG: a walk ends at the end of its key");
        }
        Ok((states, lists))
    }

    /// The steps of a walk over its key `segs` from `states`: the states at the end, and the part
    /// of the key where the walk ended.
    fn walk_steps(
        &mut self,
        heap: &mut Heap,
        segs: &[Seg],
        start: Vec<Reached>,
        wild: bool,
        lists: &mut IdSet,
    ) -> Result<(Vec<Reached>, usize), Place> {
        let mut states = start;
        let mut i = 0;
        while i < segs.len() && !states.is_empty() {
            let (next, after) = self.walk_step(heap, segs, i, &states, wild, lists)?;
            states = next;
            i = after;
        }
        Ok((states, i))
    }

    /// The step of a walk at the part `i` of its key `segs`: the states after it, and the part
    /// after it (the end of the key when no row or application starts at `i`).
    fn walk_step(
        &mut self,
        heap: &mut Heap,
        segs: &[Seg],
        i: usize,
        states: &[Reached],
        wild: bool,
        lists: &mut IdSet,
    ) -> Result<(Vec<Reached>, usize), Place> {
        let s = segs[i];
        match s {
            Seg::Application(n) => match self.app_step(heap, states, n) {
                Ok(next) => Ok((next, i + 1)),
                Err(q) => Err(q),
            },
            Seg::Label(l) => match position_after(segs, i) {
                Some(j) => match self.row_step(heap, states, l, j, wild, lists) {
                    Ok(next) => Ok((next, i + 2)),
                    Err(q) => Err(q),
                },
                None => Ok((Vec::new(), segs.len())),
            },
            Seg::Position(_) => Ok((Vec::new(), segs.len())),
        }
    }

    /// One application `n` of a walk: the instances at it of every state, merged.
    fn app_step(
        &mut self,
        heap: &mut Heap,
        states: &[Reached],
        n: usize,
    ) -> Result<Vec<Reached>, Place> {
        let mut next: Vec<Reached> = Vec::new();
        let mut index = KeyTable::new();
        let mut need = None;
        let mut k = 0;
        while need.is_none() && k < states.len() {
            match self.app_children(heap, &states[k], n) {
                Ok(c) => World::merge(&mut next, &mut index, c),
                Err(q) => need = Some(q),
            }
            k += 1;
        }
        match need {
            Some(q) => Err(q),
            None => Ok(next),
        }
    }

    /// One row `[label l, position j]` of a walk: the rows at it of every state (when `wild` and
    /// `j ≥ 1` also at the position `0`), merged, and the lists of rows read on the way.
    fn row_step(
        &mut self,
        heap: &mut Heap,
        states: &[Reached],
        l: usize,
        j: usize,
        wild: bool,
        lists: &mut IdSet,
    ) -> Result<Vec<Reached>, Place> {
        let mut next: Vec<Reached> = Vec::new();
        let mut index = KeyTable::new();
        let mut k = 0;
        while k < states.len() {
            self.list_read(heap, &states[k], l, lists);
            let c = self.row_children(heap, &states[k], l, Some(j))?;
            World::merge(&mut next, &mut index, c);
            if wild && j >= 1 {
                let c0 = self.row_children(heap, &states[k], l, Some(0))?;
                World::merge(&mut next, &mut index, c0);
            }
            k += 1;
        }
        Ok(next)
    }

    /// The list of rows `l` of a state, if it has one, with the reads on the way to it, in `lists`.
    fn list_read(&mut self, heap: &mut Heap, s: &Reached, l: usize, lists: &mut IdSet) {
        let lp = self.rows_place(heap, s.instance, l);
        if let Some(lp) = lp {
            let mut rs = s.reads.copy();
            self.insert_id(lp, &mut rs);
            lists.insert_all(&rs);
        }
    }

    /// The id of a place, in a set.
    fn insert_id(&mut self, p: Place, into: &mut IdSet) {
        let id = self.id(p);
        into.insert(id);
    }

    /// The instances `AInstanceAt` reaches at a key, with the places read on the ways to each.
    pub fn instance_at(&mut self, heap: &mut Heap, key: usize) -> Vec<Reached> {
        let mut out = None;
        while out.is_none() {
            match self.walk(heap, key, false) {
                Ok((states, _)) => out = Some(states),
                Err(q) => {
                    self.ensure(heap, q);
                }
            }
        }
        match out {
            Some(x) => x,
            None => panic!("BUG: a walk ends"),
        }
    }

    /// What reading a unit `(measure, unit)` at a key may read (`UnitReads`): the places on the way
    /// to an instance at a key that matches it and the size there, and the places on the way to a
    /// row on it and the list of that row.
    fn unit_reads_of(
        &mut self,
        heap: &mut Heap,
        key: usize,
        m: usize,
        u: usize,
    ) -> Result<IdSet, Place> {
        let (states, mut out) = self.walk(heap, key, true)?;
        let expr = self.ctx.size_of_expr(m, u);
        let mut i = 0;
        while i < states.len() {
            let frame = make_frame(heap, states[i].instance, None);
            out.insert_all(&states[i].reads);
            let sid = self.id(Place { frame, expr });
            out.insert(sid);
            i += 1;
        }
        Ok(out)
    }

    /// `UnitReads` of a unit at a key, as place ids.
    pub fn unit_reads(&mut self, heap: &mut Heap, key: usize, m: usize, u: usize) -> IdSet {
        let mut out = None;
        while out.is_none() {
            match self.unit_reads_of(heap, key, m, u) {
                Ok(x) => out = Some(x),
                Err(q) => {
                    self.ensure(heap, q);
                }
            }
        }
        match out {
            Some(x) => x,
            None => panic!("BUG: a walk ends"),
        }
    }

    // ---------------------------------------------------------------------------------------
    // The global reads of `openReads`

    /// The global reads of the `given` of the member `l` of the definition `d` that a request
    /// may yet supply (`OpenRead`), over canonical places (`Globals`): what reading a unit that a
    /// value of its shape may name may read. The units are those of `graph::nameable_units`; every
    /// one may be named at every key of its site. So the reads are those of the instances
    /// `AInstanceAt` reaches at the sites of such units, and of the lists of rows on the ways to
    /// them. The instances are walked canonical (`aInst_swap`: the instances below a root of a
    /// class are those below its first root, swapped), so their number does not grow with the
    /// number of roots of a class.
    pub fn global_reads(&mut self, heap: &mut Heap, d: usize, l: usize) -> Globals {
        let mut out = None;
        while out.is_none() {
            match self.global_reads_of(heap, d, l) {
                Ok(x) => out = Some(x),
                Err(q) => {
                    self.ensure(heap, q);
                }
            }
        }
        match out {
            Some(x) => x,
            None => panic!("BUG: the global reads are computed"),
        }
    }

    /// The canonical id of a place whose record is known.
    fn canonical_id(&self, id: usize) -> usize {
        match self.canon[id] {
            Some(c) => c,
            None => panic!("BUG: a place with a record has its canonical place"),
        }
    }

    /// The canonical instance of an instance one part below a canonical instance at `parent`, and
    /// the edge of `Globals` when the part makes a root: (root of the parent, the parts from it to
    /// the new root, the first root of the class of the new root).
    fn canonical_child(
        &mut self,
        heap: &mut Heap,
        parent: usize,
        child: usize,
    ) -> Result<(usize, Option<ClassEdge>), Place> {
        let segs = path_segments(heap, instance_path(heap, child));
        let pb = innermost_root(&path_segments(heap, parent));
        let cb = innermost_root(&segs);
        if cb <= pb {
            return Ok((child, None));
        }
        let root = path_of(heap, &segs[..cb]);
        let rep = self.class_root(heap, root)?;
        let c = if rep == root {
            child
        } else {
            // A deeper root is the entire path of a row child. Its only key is its path.
            match heap.cells[child] {
                Cell::Instance(d, path, args) if path == root && args.len == 0 => {
                    make_instance(heap, d, rep, Vec::new())
                }
                _ => panic!("BUG: a global walk root child is an argument-free row at the root"),
            }
        };
        let from = path_of(heap, &segs[..pb]);
        let rel = path_of(heap, &segs[pb..cb]);
        Ok((c, Some((from, rel, rep))))
    }

    fn global_reads_of(&mut self, heap: &mut Heap, d: usize, l: usize) -> Result<Globals, Place> {
        if let Some(k) = self.globals.get((d, l, 0)) {
            return Ok(self.global_sets[k].copy());
        }
        let ctx = self.ctx;
        let units = nameable_units(ctx, d, l);
        let edges = site_edges(ctx);
        let leads = leads_to_units(&edges, &units);
        let mut out = Globals {
            places: IdSet::new(),
            edges: Vec::new(),
        };
        if units.is_empty() {
            self.globals.insert((d, l, 0), self.global_sets.len());
            self.global_sets.push(out.copy());
            return Ok(out);
        }
        // every canonical instance AInstanceAt reaches, with the reads of each step to it
        let root = make_instance(heap, ctx.program.root, 0, Vec::new());
        let mut gw = GlobalWalk {
            insts: Vec::new(),
            index: KeyTable::new(),
            own: Vec::new(),
            steps: Vec::new(),
            made: KeyTable::new(),
        };
        gw.insts.push(root);
        gw.index.insert((root, 0, 0), 0);
        self.global_walk(heap, &units, &leads, &mut gw, &mut out)?;
        #[cfg(test)]
        WALK_SEEN.with(|c| {
            let (st, ins) = c.get();
            c.set((st.max(gw.steps.len()), ins.max(gw.insts.len())));
        });
        let own = gw.own;
        let steps = gw.steps;
        // the instances on a way to one that reads a size or a list
        let mut wanted: Vec<bool> = Vec::new();
        let mut k = 0;
        while k < own.len() {
            wanted.push(!own[k].is_empty());
            out.places.insert_all(&own[k]);
            k += 1;
        }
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
        let mut s = 0;
        while s < steps.len() {
            if wanted[steps[s].1] {
                out.places.insert_all(&steps[s].2);
            }
            s += 1;
        }
        self.globals.insert((d, l, 0), self.global_sets.len());
        self.global_sets.push(out.copy());
        Ok(out)
    }

    /// Every canonical instance of a global walk, from its root: its children, its own places and
    /// the steps to its children.
    fn global_walk(
        &mut self,
        heap: &mut Heap,
        units: &[(usize, usize, usize)],
        leads: &[bool],
        gw: &mut GlobalWalk,
        out: &mut Globals,
    ) -> Result<(), Place> {
        let mut k = 0;
        while k < gw.insts.len() {
            let i = gw.insts[k];
            let path = instance_path(heap, i);
            let mut mine = IdSet::new();
            let children = self.global_children(heap, i, units, leads, &mut mine)?;
            gw.own.push(mine);
            self.global_steps(heap, k, path, &children, gw, out)?;
            k += 1;
        }
        Ok(())
    }

    /// The instances one part below a canonical instance `i` that `AInstanceAt` reaches (at its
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
    ) -> Result<Vec<Reached>, Place> {
        let ctx = self.ctx;
        let def = instance_definition(heap, i);
        let path = instance_path(heap, i);
        let one = zero_to_one(heap, path);
        let site = ctx.site(heap, one);
        self.own_sizes(heap, i, site, units, mine);
        let s = Reached {
            instance: i,
            reads: IdSet::new(),
        };
        let mut children: Vec<Reached> = Vec::new();
        // AInstanceAt.app
        self.global_apps(heap, def, &s, leads, &mut children)?;
        // UnitReads.list and AInstanceAt.row
        let rows = self.global_member_rows(heap, i, def, site.is_some(), leads, mine)?;
        push_reached(&mut children, &rows);
        Ok(children)
    }

    /// The rows of the members of the definition `def` of a canonical instance `i`
    /// (`global_rows`).
    fn global_member_rows(
        &mut self,
        heap: &mut Heap,
        i: usize,
        def: usize,
        at_site: bool,
        leads: &[bool],
        mine: &mut IdSet,
    ) -> Result<Vec<Reached>, Place> {
        let mut children: Vec<Reached> = Vec::new();
        let count = member_count(self.ctx, def);
        let mut mi = 0;
        while mi < count {
            let c = self.global_rows(heap, i, mi, at_site, leads, mine)?;
            push_reached(&mut children, &c);
            mi += 1;
        }
        Ok(children)
    }

    /// The instances at the applications of the definition `def` of a canonical instance `s`
    /// (`AInstanceAt.app`) whose applied definition leads to a unit (`leads`), added to
    /// `children`. The place of an application whose definition leads to no unit is not read.
    fn global_apps(
        &mut self,
        heap: &mut Heap,
        def: usize,
        s: &Reached,
        leads: &[bool],
        children: &mut Vec<Reached>,
    ) -> Result<(), Place> {
        let ctx = self.ctx;
        let entries_len = ctx.tables.application_of.entries.len();
        let mut a = 0;
        while a < entries_len {
            let key = ctx.tables.application_of.entries[a].key;
            if key.0 == def && applies_lead(ctx, def, key.1, leads) {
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
    ) {
        let mut u = 0;
        while u < units.len() {
            if units[u].0 == sd {
                self.insert_size(heap, i, units[u].1, units[u].2, mine);
            }
            u += 1;
        }
    }

    /// The size place of the unit `(m, u)` at the instance `i`, in `mine`.
    fn insert_size(&mut self, heap: &mut Heap, i: usize, m: usize, u: usize, mine: &mut IdSet) {
        let frame = make_frame(heap, i, None);
        let expr = self.ctx.size_of_expr(m, u);
        self.insert_id(Place { frame, expr }, mine);
    }

    /// In `mine`, the size places of the units of `units` at the instance `i`, when it is at a
    /// site.
    fn own_sizes(
        &mut self,
        heap: &mut Heap,
        i: usize,
        site: Option<usize>,
        units: &[(usize, usize, usize)],
        mine: &mut IdSet,
    ) {
        if let Some(sd) = site {
            self.site_sizes(heap, i, sd, units, mine);
        }
    }

    /// The rows of the member at the index `mi` of the definition of a canonical instance `i`,
    /// when it is the first of its label, `i` is at a site, a way leads from the definition of its
    /// rows to a unit and reading a unit reads its list; in `mine` that list.
    fn global_rows(
        &mut self,
        heap: &mut Heap,
        i: usize,
        mi: usize,
        at_site: bool,
        leads: &[bool],
        mine: &mut IdSet,
    ) -> Result<Vec<Reached>, Place> {
        let def = instance_definition(heap, i);
        let (label, leads_here, first) = member_at(self.ctx, def, mi, leads);
        if first {
            self.first_rows(heap, i, label, at_site && leads_here, mine)
        } else {
            Ok(Vec::new())
        }
    }

    /// The rows of the list of the label `label` of a canonical instance `i`, when `lead` and it
    /// is a list of rows; in `mine` that list (`global_rows`). The list of a label that does not
    /// lead to a unit is not read.
    fn first_rows(
        &mut self,
        heap: &mut Heap,
        i: usize,
        label: usize,
        lead: bool,
        mine: &mut IdSet,
    ) -> Result<Vec<Reached>, Place> {
        if lead {
            match self.rows_place(heap, i, label) {
                Some(lp) => self.lead_rows(heap, i, label, lp, mine),
                None => Ok(Vec::new()),
            }
        } else {
            Ok(Vec::new())
        }
    }

    /// The rows of the list `lp` of the label `label` of a canonical instance `i`; in `mine` the
    /// list (`global_rows`).
    fn lead_rows(
        &mut self,
        heap: &mut Heap,
        i: usize,
        label: usize,
        lp: Place,
        mine: &mut IdSet,
    ) -> Result<Vec<Reached>, Place> {
        self.insert_id(lp, mine);
        let s = Reached {
            instance: i,
            reads: IdSet::new(),
        };
        self.row_children(heap, &s, label, None)
    }

    /// The steps from the instance `k` of a global walk, at `path`, to its children: each child
    /// canonical, added once, with the edge of `Globals` when it makes a root, and the places the
    /// step reads.
    fn global_steps(
        &mut self,
        heap: &mut Heap,
        k: usize,
        path: usize,
        children: &[Reached],
        gw: &mut GlobalWalk,
        out: &mut Globals,
    ) -> Result<(), Place> {
        let mut need = None;
        let mut c = 0;
        while need.is_none() && c < children.len() {
            match self.canonical_child(heap, path, children[c].instance) {
                Ok((ci, edge)) => {
                    if let Some(e) = edge {
                        if gw.made.insert(e, 0) {
                            out.edges.push(e);
                        }
                    }
                    let x = match gw.index.get((ci, 0, 0)) {
                        Some(x) => x,
                        None => {
                            let x = gw.insts.len();
                            gw.index.insert((ci, 0, 0), x);
                            gw.insts.push(ci);
                            x
                        }
                    };
                    let reads = self.canonical_ids(&children[c].reads);
                    gw.steps.push((k, x, reads));
                }
                Err(q) => need = Some(q),
            }
            c += 1;
        }
        match need {
            Some(q) => Err(q),
            None => Ok(()),
        }
    }

    /// The canonical ids of place ids whose records are known.
    fn canonical_ids(&mut self, ids: &IdSet) -> IdSet {
        let mut out = IdSet::new();
        let mut r = 0;
        while r < ids.items.len() {
            out.insert(self.canonical_id(ids.items[r]));
            r += 1;
        }
        out
    }

    /// Every place that the global reads of a member stand for (`Globals`): exponential in the
    /// rows limit in general, so for tests only.
    #[cfg(test)]
    pub fn global_places(&mut self, heap: &mut Heap, d: usize, l: usize) -> IdSet {
        let g = self.global_reads(heap, d, l);
        // the roots each first root stands for, from the empty path
        let mut roots: Vec<(usize, usize)> = vec![(0, 0)];
        let mut k = 0;
        while k < roots.len() {
            let (rep, concrete) = roots[k];
            let mut e = 0;
            while e < g.edges.len() {
                let (from, rel, to) = g.edges[e];
                if from == rep {
                    let mut segs = path_segments(heap, concrete);
                    segs.extend(path_segments(heap, rel));
                    let r = path_of(heap, &segs);
                    if !roots.contains(&(to, r)) {
                        roots.push((to, r));
                    }
                }
                e += 1;
            }
            k += 1;
        }
        let mut out = IdSet::new();
        let mut i = 0;
        while i < g.places.items.len() {
            let p = self.table.place(g.places.items[i]);
            let segs = path_segments(heap, instance_path(heap, frame_instance(heap, p.frame)));
            let len = innermost_root(&segs);
            let base = path_of(heap, &segs[..len]);
            let mut met = false;
            let mut k = 0;
            while k < roots.len() {
                if roots[k].0 == base {
                    met = true;
                    let q = if roots[k].1 == base {
                        p
                    } else {
                        self.renamer.place(
                            heap,
                            Swap {
                                a: base,
                                b: roots[k].1,
                            },
                            p,
                        )
                    };
                    out.insert(self.id(q));
                }
                k += 1;
            }
            if !met {
                panic!("BUG: the root of a global read is spelled by the edges");
            }
            i += 1;
        }
        out
    }

    // ---------------------------------------------------------------------------------------
    // The record of a canonical place

    /// The abstract step at a place, with the sets of outcomes of the places it reads.
    fn astep(&mut self, heap: &mut Heap, pi: Place) -> Result<AResult, Place> {
        let id = self.id(pi);
        let mut reps = ReadReps::new();
        // what the earlier runs needed: `ensure` computed every one of them before this run
        let asked = self.asked[id].to_vec();
        let mut i = 0;
        while i < asked.len() {
            match self.rep(heap, asked[i]) {
                Ok(r) => {
                    reps.give(asked[i], r);
                    self.gives = self.gives.saturating_add(1);
                }
                Err(x) => panic!(
                    "BUG: a place that an earlier run of an abstract step needed has its record \
                     when the step runs again, not ({}, {})",
                    x.frame, x.expr
                ),
            }
            i += 1;
        }
        let mut out = None;
        let mut need = None;
        while out.is_none() && need.is_none() {
            let mut more = Vec::new();
            self.runs = self.runs.saturating_add(1);
            #[cfg(test)]
            {
                self.runs_at[id] += 1;
            }
            match abstract_step(
                self.ctx,
                heap,
                &mut self.depths,
                self.depth_limit,
                &reps,
                pi,
                &mut more,
            ) {
                Ok(r) => out = Some(r),
                Err(q) => {
                    let mut needed = Vec::new();
                    needed.push(q);
                    needed.extend_from_slice(&more);
                    let mut missing = Vec::new();
                    let mut j = 0;
                    while j < needed.len() {
                        #[cfg(test)]
                        if self.asked[id]
                            .iter()
                            .any(|a| a.frame == needed[j].frame && a.expr == needed[j].expr)
                        {
                            self.asked_twice = true;
                        }
                        self.asked[id].push(needed[j]);
                        #[cfg(test)]
                        if self.asked[id].len() > self.asked_peak[id] {
                            self.asked_peak[id] = self.asked[id].len();
                        }
                        match self.rep(heap, needed[j]) {
                            Ok(r) => {
                                reps.give(needed[j], r);
                                self.gives = self.gives.saturating_add(1);
                            }
                            Err(x) => missing.push(x),
                        }
                        j += 1;
                    }
                    if !missing.is_empty() {
                        need = Some(missing[0]);
                        self.wanted = missing[1..].to_vec();
                    }
                }
            }
        }
        if let Some(x) = need {
            return Err(x);
        }
        match out {
            Some(r) => Ok(r),
            None => panic!("BUG: the abstract step ends"),
        }
    }

    /// What forcing a thunk may give (`ForceOut`), and the place it reads.
    fn force_rep(&mut self, heap: &mut Heap, t: usize) -> Result<(Rep, Option<Place>), Place> {
        match heap.cells[t] {
            Cell::Ready(v) => Ok((Rep::of_outcome(heap, Outcome::Val(v)), None)),
            Cell::Pending(e, f) => {
                let p = Place { frame: f, expr: e };
                Ok((self.rep(heap, p)?, Some(p)))
            }
            _ => panic!("BUG: a thunk id is a ready or a pending thunk"),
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
    ) -> Result<(), Place> {
        let mut i = 0;
        while i < list.elems.items.len() {
            let (r, p) = self.force_rep(heap, list.elems.items[i])?;
            *rep = Rep::join(rep, &r);
            if let Some(p) = p {
                reads.insert(self.id(p));
            }
            i += 1;
        }
        Ok(())
    }

    /// The record of a canonical place: the union of every rule of the world (see the module).
    fn compute(&mut self, heap: &mut Heap, pi: Place) -> Result<Record, Place> {
        let a = self.astep(heap, pi)?;
        let mut rep = a.rep.copy();
        let mut reads = IdSet::new();
        let mut i = 0;
        while i < a.reads.len() {
            reads.insert(self.id(a.reads[i]));
            i += 1;
        }
        let mut el = Elems {
            elems: IdSet::new(),
            families: IdSet::new(),
        };
        let global = self.given_rules(heap, pi, &a.rep, &mut rep, &mut reads, &mut el)?;
        self.element_rules(heap, pi, &mut rep, &mut reads)?;
        self.pick_rules(heap, pi, &mut rep, &mut reads)?;
        self.body_rules(heap, pi, &mut rep, &mut reads, &mut el)?;
        self.key_rules(heap, pi, &mut reads)?;
        self.elements(heap, pi, &rep, &reads, &mut el)?;
        if rep.is_top() && !self.rows_given(heap, pi) {
            el.families.insert(self.id(pi));
        }
        Ok(Record {
            rep,
            elems: el.elems,
            families: el.families,
            reads,
            global,
        })
    }

    /// The rules of a `given` that no argument binds: `supplied`, `opened`, `GivenRows`,
    /// `MayRead'.supplied`, `ElemFrom.fallback`; whether it has global reads (`OpenGiven`). `step`
    /// is the set of outcomes of the abstract step.
    fn given_rules(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        step: &Rep,
        rep: &mut Rep,
        reads: &mut IdSet,
        el: &mut Elems,
    ) -> Result<bool, Place> {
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
        if self.unsettled_given(heap, pi.frame, d, l) {
            self.supplied_rules(heap, pi, rep, el);
        }
        let m = match ctx.member(d, l) {
            Some(m) => m,
            None => panic!("BUG: a given is of a member of the definition of its frame"),
        };
        let global = self.supplies(heap, pi.frame, l);
        let path = instance_path(heap, instance);
        let key = path_push(heap, path, Seg::Label(l));
        let supplied = ctx.request.lookup(key);
        given_rows(ctx, heap, supplied, &m.ty, step, el);
        let at = GivenAt {
            frame: pi.frame,
            l,
            fb,
        };
        self.given_reads(heap, at, &m.ty, supplied, reads, el)?;
        Ok(global)
    }

    /// What the `given` `at` of the type `ty` reads: of the value `supplied` for it
    /// (`request_reads`), or else of its fallback (`fallback_elements`).
    fn given_reads(
        &mut self,
        heap: &mut Heap,
        at: GivenAt,
        ty: &Ty,
        supplied: Option<usize>,
        reads: &mut IdSet,
        el: &mut Elems,
    ) -> Result<(), Place> {
        match supplied {
            Some(rv) => self.request_reads(heap, at, ty, rv, reads),
            None => self.fallback_elements(heap, at.frame, at.fb, el),
        }
    }

    /// What the `given` `at` of the type `ty` reads of the request value `rv` supplied for it:
    /// what reading the units it names reads, when it has the shape of the member
    /// (`MayRead'.supplied`).
    fn request_reads(
        &mut self,
        heap: &mut Heap,
        at: GivenAt,
        ty: &Ty,
        rv: usize,
        reads: &mut IdSet,
    ) -> Result<(), Place> {
        let ctx = self.ctx;
        let fs = if shape_of_member(ctx, heap, at.frame, at.l, ty, rv) {
            named(ctx, rv)
        } else {
            Vec::new()
        };
        self.unit_reads_all(heap, &fs, reads)
    }

    /// The elements of the fallback `fb` of a `given` in `frame` that no request value supplies
    /// (`ElemFrom.fallback`), in `el`.
    fn fallback_elements(
        &mut self,
        heap: &mut Heap,
        frame: usize,
        fb: Option<usize>,
        el: &mut Elems,
    ) -> Result<(), Place> {
        if let Some(e) = fb {
            let r = self.recall(heap, Place { frame, expr: e })?;
            if !r.rep.is_empty() {
                el.add(&r);
            }
        }
        Ok(())
    }

    /// Whether the `given` of the member `l` of the definition `d` in a frame may yet change.
    fn unsettled_given(&mut self, heap: &mut Heap, frame: usize, d: usize, l: usize) -> bool {
        let ctx = self.ctx;
        match ctx.member(d, l) {
            Some(m) => self.unsettled(heap, frame, l, &m.ty),
            None => panic!("BUG: a given is of a member of the definition of its frame"),
        }
    }

    /// `supplied`, `opened`: the outcomes a request that may yet change the place may supply, with
    /// their elements, and `Top`.
    fn supplied_rules(&mut self, heap: &mut Heap, pi: Place, rep: &mut Rep, el: &mut Elems) {
        let outs = supplied_outcomes(self.ctx, heap, pi, self.rows_limit);
        let mut k = 0;
        while k < outs.len() {
            *rep = Rep::add(heap, rep, outs[k]);
            if let Outcome::Val(v) = outs[k] {
                add_elements(heap, v, el);
            }
            k += 1;
        }
        *rep = Rep::join(rep, &Rep::Top(Parts::empty()));
    }

    /// The places that reading each named unit may read (`MayRead'.supplied`), added.
    fn unit_reads_all(
        &mut self,
        heap: &mut Heap,
        fs: &[(usize, usize, usize)],
        reads: &mut IdSet,
    ) -> Result<(), Place> {
        let mut k = 0;
        while k < fs.len() {
            let r = self.unit_reads_of(heap, fs[k].0, fs[k].1, fs[k].2)?;
            reads.insert_all(&r);
            k += 1;
        }
        Ok(())
    }

    /// `MayOut.unknown`, `element`; `MayRead'.element`: the unknown element of a list.
    fn element_rules(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        rep: &mut Rep,
        reads: &mut IdSet,
    ) -> Result<(), Place> {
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
                let lr = self.recall(heap, lp)?;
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
    ) -> Result<(), Place> {
        let ctx = self.ctx;
        let l = match picks_from(&ctx.program.exprs.nodes[pi.expr]) {
            Some(l) => l,
            None => return Ok(()),
        };
        let lp = Place {
            frame: pi.frame,
            expr: l,
        };
        let lr = self.recall(heap, lp)?;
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
    ) -> Result<(), Place> {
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
        if !self.rep(heap, lp)?.is_top() {
            return Ok(());
        }
        reads.insert(self.id(lp));
        let lt = thunk_pending(heap, l, pi.frame);
        let bf = frame_extend(heap, pi.frame, pi.expr, lt, 0);
        let bp = Place { frame: bf, expr: b };
        reads.insert(self.id(bp));
        if product {
            let br = self.rep(heap, bp)?;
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
    /// element and the key places of every instance it may force to.
    fn key_rules(&mut self, heap: &mut Heap, pi: Place, reads: &mut IdSet) -> Result<(), Place> {
        let ctx = self.ctx;
        let l = match &ctx.program.exprs.nodes[pi.expr] {
            Node::Unique(l) | Node::Index(l) => *l,
            _ => return Ok(()),
        };
        let lp = Place {
            frame: pi.frame,
            expr: l,
        };
        let lr = self.recall(heap, lp)?;
        if !lr.rep.is_top() {
            return Ok(());
        }
        let mut k = 0;
        while k < lr.elems.items.len() {
            self.key_reads(heap, lr.elems.items[k], reads)?;
            k += 1;
        }
        Ok(())
    }

    /// The reads of `keyElem` and `keyPlace` at one element of a `Top` list.
    fn key_reads(&mut self, heap: &mut Heap, t: usize, reads: &mut IdSet) -> Result<(), Place> {
        let ctx = self.ctx;
        let fs = self.forced_insts(heap, t)?;
        if let Some(p) = pending_place(heap, t) {
            reads.insert(self.id(p));
        }
        let mut j = 0;
        while j < fs.len() {
            let n = key_len(ctx, heap, fs[j].0);
            let mut q = 0;
            while q < n {
                let kp = key_place(ctx, heap, fs[j].0, q);
                reads.insert(self.id(kp));
                q += 1;
            }
            j += 1;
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
    ) -> Result<(), Place> {
        // list: the one list of a place that is not Top
        add_list_elements(heap, rep, el);
        self.pass_elements(heap, pi, reads, el)?;
        self.member_elements(heap, pi, reads, el)?;
        self.picked_elements(heap, pi, el)?;
        self.end_elements(heap, pi, el)?;
        self.find_elements(heap, pi, el)
    }

    /// `ElemFromE.pass`: the elements of every place read that the place passes on.
    fn pass_elements(
        &mut self,
        heap: &mut Heap,
        pi: Place,
        reads: &IdSet,
        el: &mut Elems,
    ) -> Result<(), Place> {
        let ctx = self.ctx;
        let mut k = 0;
        while k < reads.items.len() {
            let rho = self.table.place(reads.items[k]);
            if flows(ctx, heap, pi, rho) {
                let r = self.recall(heap, rho)?;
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
    ) -> Result<(), Place> {
        let ctx = self.ctx;
        let (e, l) = match &ctx.program.exprs.nodes[pi.expr] {
            Node::Project(e, l, _, _) => (*e, *l),
            _ => return Ok(()),
        };
        let op = Place {
            frame: pi.frame,
            expr: e,
        };
        let orep = self.rep(heap, op)?;
        let js = insts_of(heap, &orep);
        let mut k = 0;
        while k < js.len() {
            let d = instance_definition(heap, js[k]);
            if let Some(m) = ctx.member(d, l) {
                let p = member_place(heap, js[k], l, m.expr);
                let pid = self.id(p);
                if reads.contains(pid) {
                    let r = self.recall(heap, p)?;
                    el.add(&r);
                }
            }
            k += 1;
        }
        Ok(())
    }

    /// `ElemFromE.picked`: the elements of every pending element of a `Top` list picked from.
    fn picked_elements(&mut self, heap: &mut Heap, pi: Place, el: &mut Elems) -> Result<(), Place> {
        let ctx = self.ctx;
        let l = match picks_from(&ctx.program.exprs.nodes[pi.expr]) {
            Some(l) => l,
            None => return Ok(()),
        };
        let lp = Place {
            frame: pi.frame,
            expr: l,
        };
        let lr = self.recall(heap, lp)?;
        if !lr.rep.is_top() {
            return Ok(());
        }
        let mut k = 0;
        while k < lr.elems.items.len() {
            if let Some(p) = pending_place(heap, lr.elems.items[k]) {
                let r = self.recall(heap, p)?;
                el.add(&r);
            }
            k += 1;
        }
        Ok(())
    }

    /// `ElemFromE.head`, `tail`: the elements of the first or last element of each list, when
    /// pending and its place has an outcome.
    fn end_elements(&mut self, heap: &mut Heap, pi: Place, el: &mut Elems) -> Result<(), Place> {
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
        let lrep = self.rep(heap, lp)?;
        let ls = lists_of(&lrep);
        let mut k = 0;
        while k < ls.len() {
            let n = list_len(heap, ls[k])
                .expect("BUG: the lists of a set of outcomes are lists or tables");
            if n > 0 {
                let t = element(heap, ls[k], if first { 0 } else { n - 1 });
                if let Some(p) = pending_place(heap, t) {
                    let r = self.recall(heap, p)?;
                    if !r.rep.is_empty() {
                        el.add(&r);
                    }
                }
            }
            k += 1;
        }
        Ok(())
    }

    /// `ElemFromE.found` of `find` over each of its lists.
    fn find_elements(&mut self, heap: &mut Heap, pi: Place, el: &mut Elems) -> Result<(), Place> {
        let ctx = self.ctx;
        let (l, c) = match &ctx.program.exprs.nodes[pi.expr] {
            Node::Find(l, c) => (*l, *c),
            _ => return Ok(()),
        };
        let lp = Place {
            frame: pi.frame,
            expr: l,
        };
        let lrep = self.rep(heap, lp)?;
        let ls = lists_of(&lrep);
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
    ) -> Result<(), Place> {
        let cs = self.conditions(heap, pi, list, cond)?;
        let mut k = 0;
        while k < cs.reps.len() {
            if let Some(p) = pending_place(heap, cs.ts[k]) {
                if found_at(heap, &cs.reps, &cs.forced, k) {
                    let r = self.recall(heap, p)?;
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
    ) -> Result<Conditions, Place> {
        let n =
            list_len(heap, list).expect("BUG: the lists of a set of outcomes are lists or tables");
        let mut ts = Vec::new();
        let mut reps: Vec<Rep> = Vec::new();
        let mut forced = Vec::new();
        let mut go = true;
        while go && reps.len() < n {
            let k = reps.len();
            let t = element(heap, list, k);
            let cp = element_place(heap, pi.expr, pi.frame, t, k + 1, cond);
            let r = self.rep(heap, cp)?;
            go = may_bool(heap, false, &r);
            // whether the element may be forced is read only where its condition may be `true`
            // (`found_at`, `find_completes`): elsewhere `find` does not read the element
            let f = match pending_place(heap, t) {
                Some(p) if may_bool(heap, true, &r) => !self.rep(heap, p)?.is_empty(),
                _ => true,
            };
            ts.push(t);
            reps.push(r);
            forced.push(f);
        }
        Ok(Conditions { ts, reps, forced })
    }
}

/// The places of a set of place ids, in its order.
fn places_in(table: &PlaceTable, set: &IdSet) -> Vec<Place> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < set.items.len() {
        out.push(table.place(set.items[i]));
        i += 1;
    }
    out
}

#[cfg(test)]
mod tests;
