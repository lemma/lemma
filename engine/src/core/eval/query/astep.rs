//! The abstract step: what the rule of a place may give in a world, from the records
//! of the places it reads (Lean `AStep`).
//!
//! `AStep.step` is the concrete `step` over every memo whose entries are outcomes that the places
//! read may have. A set of outcomes is a `Rep`, which may stand for infinitely many outcomes, so the
//! search branches over witnesses, one per class of outcome that the rule can tell apart: the rule
//! reads each place once and the memo holds one outcome per place (Lean `Memo` is a function), so a
//! place read twice, or a thunk forced twice, has one outcome in each branch. `Memo::pop` restores
//! the memo when a branch is done.
//!
//! The witnesses of a `Rep`, by how the rule reads the place (`Mode`):
//!
//! - a violation with a `present` source when the set is `Top`: every violation and every rigid
//!   value of a `Top` place gives a set that is `Top` again wherever the rule passes the outcome on
//!   or reads it as a strict operand, as a `present` source is passed on by `strict`, `junction`,
//!   `choose`, `projectNone` and every rule that passes a read on;
//! - a violation whose sources are all final when the set is `Plain(true, _)`: only that flag of a
//!   set without a `present` source is seen;
//! - the rigid value of `Single`, and the instances, lists and other values of the parts;
//! - for a condition of `choose` (`Mode::Cond`), also `true` and `false` when the set is `Top`: a
//!   condition reads only booleans and violations (`Chooses`).
//!
//! `and` and `or` are not searched: a junction is a left-to-right scan over the distinct places of
//! its operands (`lists::junction`), as `any` and `all` over one list. A memo gives one
//! outcome per place, so a junction over operands with a place repeated is the junction over their
//! first occurrences.
//!
//! A rigid value of a `Top` place read otherwise is no other class: a projection, an instance of a
//! path and a unit read instances only (`Step.project`, `InstanceAt.app`, `unitOut`), so it has no
//! rule there, and a size gives any number, already in `Top`.
//!
//! The strict makers (`prim`, `range`, `lower`, `upper`, `member`, `violate`, `sizeOf`) are folded
//! per operand: `Top` when an operand is `Top`, the `final` flag when an operand may be
//! a final violation, and the values from the product of the values of the operands by the concrete
//! `step` (one step when every operand is `Single`).
//!
//! The list operators are in the module `lists`.

use crate::eval::cells::{
    frame_binding, frame_instance, instance_argument, instance_definition, instance_of_value,
    list_len, path_push, FrameBuffer, OperandBuffer, RowBuffer,
};
use crate::eval::context::Ctx;
use crate::eval::copies::copy_ty;
use crate::eval::given::{step_given, try_row};
use crate::eval::heap::{Heap, Requirement, Seg};
use crate::eval::outcome::{Entry, Memo, Outcome, Place, Stepped};
use crate::eval::outcomes::{raise, try_raise_empty, try_raise_present, try_raise_shape};
use crate::eval::paths::Followed;
use crate::eval::query::table::{room, rule_room, step_room, Halt, Parts, Rep};
use crate::eval::reads::fill_places;
use crate::eval::steps::{step, ApplicationBuffer, ListBuffer};
use crate::eval::steps_lists::FindBuffer;
use crate::eval::storage::{Stop, Storage};
use crate::eval::table::{IndexBuffer, KeyTable};
use crate::eval::units::is_size_frame;
use crate::ir::program::Node;
use crate::ir::syntax::Ty;
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;
use crate::plan::types::copied;
use crate::plan::typing::Slot;

/// The sets of outcomes of the places that the abstract step reads, given by the caller: a place
/// to its `Rep`, in the order given.
pub struct ReadReps {
    pub places: Vec<Place>,
    pub reps: Vec<Rep>,
    pub index: KeyTable,
    /// For a `given` with a supplied value: what following the paths that the value names gives. The
    /// places read on them have one outcome each, whatever the request of the world supplies more.
    pub followed: Followed,
}

impl ReadReps {
    pub fn new() -> ReadReps {
        ReadReps::with_followed(Followed::new())
    }

    pub fn with_followed(followed: Followed) -> ReadReps {
        copied(Self::try_with_followed(followed, &mut Direct))
    }

    pub(super) fn try_with_followed<M: IndexBuffer>(
        followed: Followed,
        host: &mut M,
    ) -> Result<Self, Stop> {
        Ok(ReadReps {
            places: Vec::new(),
            reps: Vec::new(),
            index: host.index()?,
            followed,
        })
    }

    /// Give the set of outcomes of a place that has none yet.
    pub fn give(&mut self, place: Place, rep: Rep) {
        copied(self.try_give(place, rep, &mut Direct));
    }

    /// The caller drops this read table if any of the three buffers refuses growth.
    pub(super) fn try_give<M: IndexBuffer + Slot<Place> + Slot<Rep>>(
        &mut self,
        place: Place,
        rep: Rep,
        host: &mut M,
    ) -> Result<(), Stop> {
        if !host.remember(
            &mut self.index,
            (place.frame, place.expr, 0),
            self.places.len(),
        )? {
            panic!("BUG: a place is given one set of outcomes");
        }
        host.store(&mut self.places, place)?;
        host.store(&mut self.reps, rep)
    }

    /// Whether a place was given its set of outcomes.
    pub fn has(&self, place: Place) -> bool {
        self.index.get((place.frame, place.expr, 0)).is_some()
    }

    /// The set of outcomes of a place, when it was given.
    pub fn rep(&self, place: Place) -> Option<&Rep> {
        match self.index.get((place.frame, place.expr, 0)) {
            Some(i) => Some(&self.reps[i]),
            None => None,
        }
    }
}

impl Default for ReadReps {
    fn default() -> ReadReps {
        ReadReps::new()
    }
}

/// The first missing place travels in the halt. Keep its tail in discovery order.
fn remaining_needs<M: Slot<Place>>(
    missing: &[Place],
    more: &mut Vec<Place>,
    host: &mut M,
) -> Result<(), Stop> {
    let mut i = 1;
    loop {
        if i >= missing.len() {
            return Ok(());
        }
        host.store(more, missing[i])?;
        i += 1;
    }
}

/// Every place of `ps` has a set given; else the first that has none is the error, and the others
/// that have none go to `more` (`abstract_step`). For places a rule reads whatever their sets are.
fn try_need_all<M: Slot<Place>>(
    reps: &ReadReps,
    ps: &[Place],
    more: &mut Vec<Place>,
    host: &mut M,
) -> Result<(), Halt> {
    let mut first = None;
    let mut k = 0;
    loop {
        if k >= ps.len() {
            return match first {
                Some(p) => Err(Halt::Need(p)),
                None => Ok(()),
            };
        }
        let p = ps[k];
        if !reps.has(p) {
            if first.is_none() {
                first = Some(p);
            } else {
                lists::allocated(host.store(more, p))?;
            }
        }
        k += 1;
    }
}

/// Whether the set given of a place is empty, when it was given.
fn given_empty(reps: &ReadReps, place: Place) -> Option<bool> {
    if let Some(rep) = reps.rep(place) {
        return Some(rep.is_empty());
    }
    None
}

/// The places of `ps`, read in order by a strict rule: `Ok(true)` when every one has a set given
/// and none is empty; `Ok(false)` when one has an empty set and every one before it has a set (no
/// run reads past it, so the places after it are not read); else the first that has no set is the
/// error, and the later ones that have none, up to the first empty set, go to `more`
/// (`abstract_step`).
fn try_need_in_order<M: Slot<Place>>(
    reps: &ReadReps,
    ps: &[Place],
    more: &mut Vec<Place>,
    host: &mut M,
) -> Result<bool, Halt> {
    let mut first = ps.len();
    let mut empty = false;
    let mut k = 0;
    loop {
        if empty || k >= ps.len() {
            break;
        }
        if let Some(e) = given_empty(reps, ps[k]) {
            empty = e;
        } else if first == ps.len() {
            first = k;
        } else {
            lists::allocated(host.store(more, ps[k]))?;
        }
        k += 1;
    }
    if first < ps.len() {
        Err(Halt::Need(ps[first]))
    } else {
        Ok(!empty)
    }
}

/// The places of a list, each once, in the order of their first occurrences.
fn try_distinct<M: IndexBuffer + Slot<Place>>(
    ps: &[Place],
    host: &mut M,
) -> Result<Vec<Place>, Stop> {
    let mut out = Vec::new();
    let mut seen = host.index()?;
    let mut i = 0;
    loop {
        if i >= ps.len() {
            return Ok(out);
        }
        if host.remember(&mut seen, (ps[i].frame, ps[i].expr, 0), out.len())? {
            host.store(&mut out, ps[i])?;
        }
        i += 1;
    }
}

/// What an abstract rule gives: its outcomes and the places it may read, each once, in the order
/// first read.
pub struct AResult {
    pub rep: Rep,
    pub reads: Vec<Place>,
}

/// How a rule reads a place, which says its witnesses.
#[derive(Clone, Copy)]
enum Mode {
    /// Passed on, an instance looked into, or a strict operand.
    Pass,
    /// A condition of `choose`.
    Cond,
    /// The values only: an operand of a folded strict maker.
    Values,
}

/// The outcomes and the reads gathered over the branches of a search.
struct Gathered {
    rep: Rep,
    reads: Vec<Place>,
    seen: KeyTable,
    any: bool,
}

impl Gathered {
    fn try_new<M: IndexBuffer>(host: &mut M) -> Result<Self, Stop> {
        Self::try_initial(false, false, host)
    }

    fn try_initial<M: IndexBuffer>(
        top: bool,
        final_source: bool,
        host: &mut M,
    ) -> Result<Self, Stop> {
        let parts = Parts::try_empty(host)?;
        let rep = if top {
            Rep::Top(parts)
        } else {
            Rep::Plain(final_source, parts)
        };
        Ok(Gathered {
            rep,
            reads: Vec::new(),
            seen: host.index()?,
            any: top || final_source,
        })
    }

    /// Discard the unfinished search on refusal. The index is updated first.
    fn try_read<M: IndexBuffer + Slot<Place>>(
        &mut self,
        p: Place,
        host: &mut M,
    ) -> Result<(), Stop> {
        if host.remember(&mut self.seen, (p.frame, p.expr, 0), self.reads.len())? {
            host.store(&mut self.reads, p)?;
        }
        Ok(())
    }

    /// A branch that gives an outcome from the places it read.
    fn add(&mut self, heap: &Heap, reads: &[Place], o: Outcome) {
        copied(self.try_add(heap, reads, o, &mut Direct))
    }

    fn try_add<M: IndexBuffer + Slot<Place>>(
        &mut self,
        heap: &Heap,
        reads: &[Place],
        o: Outcome,
        host: &mut M,
    ) -> Result<(), Stop> {
        self.rep = Rep::try_add(heap, &self.rep, o, host)?;
        lists::try_read_places(self, reads, host)?;
        self.any = true;
        Ok(())
    }

    /// Add the outcomes and the reads of another rule of the place.
    fn try_join<M: IndexBuffer + Slot<Place>>(
        &mut self,
        other: &AResult,
        host: &mut M,
    ) -> Result<(), Stop> {
        self.rep = Rep::try_join(&self.rep, &other.rep, host)?;
        lists::try_read_places(self, &other.reads, host)
    }

    /// Add a set of outcomes that a run gives.
    fn try_join_rep<M: IndexBuffer>(&mut self, rep: &Rep, host: &mut M) -> Result<(), Stop> {
        self.rep = Rep::try_join(&self.rep, rep, host)?;
        self.any = true;
        Ok(())
    }

    fn into_result(self) -> AResult {
        AResult {
            rep: self.rep,
            reads: self.reads,
        }
    }
}

/// A violation with a `present` source, raised in the frame of a place: a witness of `Top`.
fn present_witness(ctx: Ctx, heap: &mut Heap, p: Place) -> Outcome {
    raise(ctx, heap, p.frame, Requirement::Present)
}

/// A violation whose source is final, raised in the frame of a place: a witness of `final`.
fn final_witness(ctx: Ctx, heap: &mut Heap, p: Place) -> Outcome {
    raise(ctx, heap, p.frame, Requirement::ListNotEmpty)
}

trait WitnessBuffer: OperandBuffer + Slot<Outcome> {
    fn missing(&mut self, ctx: Ctx, heap: &mut Heap, p: Place) -> Result<Outcome, Stop>;
    fn failure(&mut self, ctx: Ctx, heap: &mut Heap, p: Place) -> Result<Outcome, Stop>;
}

impl WitnessBuffer for Direct {
    fn missing(&mut self, ctx: Ctx, heap: &mut Heap, p: Place) -> Result<Outcome, Stop> {
        Ok(present_witness(ctx, heap, p))
    }

    fn failure(&mut self, ctx: Ctx, heap: &mut Heap, p: Place) -> Result<Outcome, Stop> {
        Ok(final_witness(ctx, heap, p))
    }
}

impl<M: Storage> WitnessBuffer for M {
    fn missing(&mut self, ctx: Ctx, heap: &mut Heap, p: Place) -> Result<Outcome, Stop> {
        try_raise_present(ctx, heap, p.frame, self)
    }

    fn failure(&mut self, ctx: Ctx, heap: &mut Heap, p: Place) -> Result<Outcome, Stop> {
        try_raise_empty(ctx, heap, p.frame, self)
    }
}

/// The witnesses of the set of outcomes of a place, read in a mode (see the module).
fn try_witnesses<M: WitnessBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    p: Place,
    rep: &Rep,
    mode: Mode,
    host: &mut M,
) -> Result<Vec<Outcome>, Stop> {
    let mut ws = Vec::new();
    push_witnesses(ctx, heap, p, rep, mode, &mut ws, host)?;
    Ok(ws)
}

fn push_witnesses<M: WitnessBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    p: Place,
    rep: &Rep,
    mode: Mode,
    ws: &mut Vec<Outcome>,
    host: &mut M,
) -> Result<(), Stop> {
    match rep {
        Rep::Top(parts) => {
            match mode {
                Mode::Values => panic!("BUG: a folded strict operand that is Top is not searched"),
                Mode::Pass => {
                    let missing = host.missing(ctx, heap, p)?;
                    host.store(ws, missing)?;
                }
                Mode::Cond => {
                    let missing = host.missing(ctx, heap, p)?;
                    host.store(ws, missing)?;
                    let yes = host.boolean(heap, true)?;
                    host.store(ws, Outcome::Val(yes))?;
                    let no = host.boolean(heap, false)?;
                    host.store(ws, Outcome::Val(no))?;
                }
            }
            push_values(ws, parts, host)
        }
        Rep::Single(r) => host.store(ws, Outcome::Val(*r)),
        Rep::Plain(f, parts) => {
            let values_only = matches!(mode, Mode::Values);
            if *f && !values_only {
                let failure = host.failure(ctx, heap, p)?;
                host.store(ws, failure)?;
            }
            push_values(ws, parts, host)
        }
    }
}

/// Instances precede lists, then all remaining values, in encounter order.
fn push_values<M: Slot<Outcome>>(
    ws: &mut Vec<Outcome>,
    parts: &Parts,
    host: &mut M,
) -> Result<(), Stop> {
    push_items(ws, &parts.insts.items, host)?;
    push_items(ws, &parts.lists.items, host)?;
    push_items(ws, &parts.other.items, host)
}

fn push_items<M: Slot<Outcome>>(
    ws: &mut Vec<Outcome>,
    items: &[usize],
    host: &mut M,
) -> Result<(), Stop> {
    let mut i = 0;
    loop {
        if i >= items.len() {
            return Ok(());
        }
        host.store(ws, Outcome::Val(items[i]))?;
        i += 1;
    }
}

trait ChoiceBuffer {
    fn begin(&mut self) -> Result<Memo, Stop>;
    fn publish(&mut self, memo: &mut Memo, entry: Entry) -> Result<(), Stop>;
}

impl ChoiceBuffer for Direct {
    fn begin(&mut self) -> Result<Memo, Stop> {
        Ok(Memo::new())
    }

    fn publish(&mut self, memo: &mut Memo, entry: Entry) -> Result<(), Stop> {
        memo.push(entry);
        Ok(())
    }
}

impl<M: Storage> ChoiceBuffer for M {
    fn begin(&mut self) -> Result<Memo, Stop> {
        Memo::try_with_capacity(0, self)
    }

    fn publish(&mut self, memo: &mut Memo, entry: Entry) -> Result<(), Stop> {
        memo.try_push(entry, self)
    }
}

/// The fixed entries precede every choice. Only a complete memo is returned.
fn search_memo<M: ChoiceBuffer>(fixed: &[Entry], host: &mut M) -> Result<Memo, Stop> {
    let mut memo = host.begin()?;
    let mut i = 0;
    loop {
        if i >= fixed.len() {
            return Ok(memo);
        }
        host.publish(&mut memo, fixed[i])?;
        i += 1;
    }
}

/// The stack of the choices of a search: for each place read, in order, its witnesses (a span of
/// `pool`) and the one taken. Kept as plain vectors and shortened with `resize` (Aeneas has no
/// model of `Vec::pop`).
struct Choices {
    places: Vec<Place>,
    starts: Vec<usize>,
    ends: Vec<usize>,
    taken: Vec<usize>,
    pool: Vec<Outcome>,
}

impl Choices {
    fn new() -> Choices {
        Choices {
            places: Vec::new(),
            starts: Vec::new(),
            ends: Vec::new(),
            taken: Vec::new(),
            pool: Vec::new(),
        }
    }

    /// Choose the first witness of a place: it is pushed on the memo.
    fn open(&mut self, memo: &mut Memo, p: Place, ws: &[Outcome]) {
        copied(self.try_open(memo, p, ws, &mut Direct));
    }

    fn try_open<M: ChoiceBuffer + Slot<Outcome> + Slot<Place> + Slot<usize>>(
        &mut self,
        memo: &mut Memo,
        p: Place,
        ws: &[Outcome],
        host: &mut M,
    ) -> Result<(), Stop> {
        let start = self.pool.len();
        let mut i = 0;
        loop {
            if i >= ws.len() {
                break;
            }
            host.store(&mut self.pool, ws[i])?;
            i += 1;
        }
        host.store(&mut self.places, p)?;
        host.store(&mut self.starts, start)?;
        host.store(&mut self.ends, self.pool.len())?;
        host.store(&mut self.taken, start)?;
        host.publish(
            memo,
            Entry {
                place: p,
                outcome: ws[0],
            },
        )
    }

    /// Take the next witness of the last place that has one left, after popping the entries of
    /// the places whose witnesses are all taken. Whether there was one.
    fn advance(&mut self, memo: &mut Memo) -> bool {
        let mut moved = false;
        while !moved && !self.places.is_empty() {
            let n = self.places.len();
            let next = self.taken[n - 1] + 1;
            if next < self.ends[n - 1] {
                self.taken[n - 1] = next;
                let last = memo.entries.len() - 1;
                memo.entries[last].outcome = self.pool[next];
                moved = true;
            } else {
                memo.pop();
                let p = self.places[n - 1];
                let start = self.starts[n - 1];
                self.places.resize(n - 1, p);
                self.starts.resize(n - 1, 0);
                self.ends.resize(n - 1, 0);
                self.taken.resize(n - 1, 0);
                self.pool.resize(start, Outcome::Val(0));
            }
        }
        moved
    }
}

/// What the abstract rules look at besides the heap: the context and the given sets of outcomes.
#[derive(Clone, Copy)]
struct Look<'c, 'r> {
    ctx: Ctx<'c>,
    reps: &'r ReadReps,
}

/// The concrete rule of a place from a cursor that its `Need` gave (or 0), with room for it before and
/// for the next one after.
fn concrete_step(
    look: Look,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    cursor: usize,
) -> Result<Stepped, Halt> {
    rule_room(look.ctx, heap, memo, place)?;
    let stepped = match &look.ctx.program.exprs.nodes[place.expr] {
        Node::Given(l, fallback) => {
            let known = &look.reps.followed.known;
            step_given(look.ctx, heap, memo, place, (*l, *fallback), cursor, known)
        }
        _ => step(look.ctx, heap, memo, place, cursor),
    };
    room(heap.cells.len())?;
    Ok(stepped)
}

/// A branch evaluates against its own fixed entries and choices.
trait SearchStep {
    fn resume(
        &mut self,
        look: Look,
        heap: &mut Heap,
        memo: &Memo,
        place: Place,
        cursor: usize,
    ) -> Result<Stepped, Halt>;
}

impl SearchStep for Direct {
    fn resume(
        &mut self,
        look: Look,
        heap: &mut Heap,
        memo: &Memo,
        place: Place,
        cursor: usize,
    ) -> Result<Stepped, Halt> {
        concrete_step(look, heap, memo, place, cursor)
    }
}

impl<M: Storage> SearchStep for M {
    fn resume(
        &mut self,
        look: Look,
        heap: &mut Heap,
        memo: &Memo,
        place: Place,
        cursor: usize,
    ) -> Result<Stepped, Halt> {
        rule_room(look.ctx, heap, memo, place)?;
        let pending = crate::eval::stacks::Pending { place, cursor };
        let result = match &look.ctx.program.exprs.nodes[place.expr] {
            Node::Given(l, fallback) => crate::eval::paths::try_known_given(
                look.ctx,
                heap,
                memo,
                pending,
                (*l, *fallback),
                &look.reps.followed.known,
                self,
            ),
            _ => crate::eval::stacks::try_operation(look.ctx, heap, memo, pending, true, self),
        };
        let stepped = lists::allocated(result)?;
        room(heap.cells.len())?;
        Ok(stepped)
    }
}

/// Search storage is shared across branches, including discarded witnesses.
trait SearchBuffer: ChoiceBuffer + IndexBuffer + Slot<Place> + WitnessBuffer {
    fn collect_leaf(
        &mut self,
        gathered: &mut Gathered,
        heap: &Heap,
        reads: &[Place],
        o: Outcome,
    ) -> Result<(), Stop>;
    fn choose_first(
        &mut self,
        choices: &mut Choices,
        memo: &mut Memo,
        p: Place,
        ws: &[Outcome],
    ) -> Result<(), Stop>;
}

impl SearchBuffer for Direct {
    fn collect_leaf(
        &mut self,
        gathered: &mut Gathered,
        heap: &Heap,
        reads: &[Place],
        o: Outcome,
    ) -> Result<(), Stop> {
        gathered.add(heap, reads, o);
        Ok(())
    }

    fn choose_first(
        &mut self,
        choices: &mut Choices,
        memo: &mut Memo,
        p: Place,
        ws: &[Outcome],
    ) -> Result<(), Stop> {
        choices.open(memo, p, ws);
        Ok(())
    }
}

impl<M: Storage> SearchBuffer for M {
    fn collect_leaf(
        &mut self,
        gathered: &mut Gathered,
        heap: &Heap,
        reads: &[Place],
        o: Outcome,
    ) -> Result<(), Stop> {
        gathered.try_add(heap, reads, o, self)
    }

    fn choose_first(
        &mut self,
        choices: &mut Choices,
        memo: &mut Memo,
        p: Place,
        ws: &[Outcome],
    ) -> Result<(), Stop> {
        choices.try_open(memo, p, ws, self)
    }
}

/// The search over the concrete `step` of a place: every branch of witnesses, the outcomes of the
/// complete branches, and their reads. The `fixed` entries are in the memo in every branch (chosen
/// by the caller). The rule goes on at the cursor of its `Need` while the memo only grows, and
/// starts at 0 again when an outcome in it changed (`Choices::advance`). A branch that needs a place
/// with no set given ends there; the branches are apart, so the others still run, and every place
/// they need with no set is read whatever the sets of the others are: the first is the error, and
/// the others go to `more` (`abstract_step`).
fn try_search<M: SearchBuffer + SearchStep>(
    heap: &mut Heap,
    look: Look,
    place: Place,
    mode: Mode,
    fixed: &[Entry],
    more: &mut Vec<Place>,
    host: &mut M,
) -> Result<Gathered, Halt> {
    let ctx = look.ctx;
    let reps = look.reps;
    let mut memo = lists::allocated(search_memo(fixed, host))?;
    let mut choices = Choices::new();
    let mut gathered = lists::allocated(Gathered::try_new(host))?;
    let mut missing: Vec<Place> = Vec::new();
    let mut seen = lists::allocated(host.index())?;
    let mut searching = true;
    let mut cursor = 0;
    loop {
        if !searching {
            if !missing.is_empty() {
                lists::allocated(remaining_needs(&missing, more, host))?;
                return Err(Halt::Need(missing[0]));
            }
            return Ok(gathered);
        }
        let mut leaf = false;
        room(gathered.reads.len())?;
        room(missing.len())?;
        room(choices.pool.len())?;
        match host.resume(look, heap, &memo, place, cursor)? {
            Stepped::Done(reads, o) => {
                if let Outcome::Val(v) = o {
                    if let Some(n) = list_len(heap, v) {
                        step_room(n)?;
                    }
                }
                lists::allocated(host.collect_leaf(&mut gathered, heap, &reads, o))?;
                leaf = true;
            }
            Stepped::Need(p, at) => match reps.rep(p) {
                None => {
                    if lists::allocated(host.remember(
                        &mut seen,
                        (p.frame, p.expr, 0),
                        missing.len(),
                    ))? {
                        lists::allocated(host.store(&mut missing, p))?;
                    }
                    leaf = true;
                }
                Some(rep) => {
                    let ws = lists::allocated(try_witnesses(ctx, heap, p, rep, mode, host))?;
                    if ws.is_empty() {
                        leaf = true;
                    } else {
                        lists::allocated(host.choose_first(&mut choices, &mut memo, p, &ws))?;
                        cursor = at;
                    }
                }
            },
        }
        if leaf {
            searching = choices.advance(&mut memo);
            cursor = 0;
        }
    }
}

/// Whether a place is the unknown element of a list: a binder bound at the position `0` (Lean
/// `Place.IsElement`).
pub fn is_element(ctx: Ctx, heap: &Heap, place: Place) -> bool {
    match &ctx.program.exprs.nodes[place.expr] {
        Node::Binder(k) => match frame_binding(heap, place.frame, *k) {
            Some(binding) => binding.position == 0,
            None => false,
        },
        _ => false,
    }
}

/// A strict maker folded per operand: the places of its operands, in order, and whether it is
/// `violate`, whose values give a final violation.
struct Fold {
    operands: Vec<Place>,
    violate: bool,
}

fn fold_places<M: TableBuffer<Place>>(
    frame: usize,
    exprs: &[usize],
    host: &mut M,
) -> Result<Option<Vec<Place>>, Stop> {
    let places = host.fresh(exprs.len())?;
    Ok(Some(fill_places(frame, exprs, places)))
}

fn try_fold_operands<M: TableBuffer<Place>>(
    ctx: Ctx,
    heap: &Heap,
    place: Place,
    node: &Node,
    host: &mut M,
) -> Result<Option<Vec<Place>>, Stop> {
    match node {
        Node::Prim(_, es) | Node::Violate(_, es, _) => fold_places(place.frame, es, host),
        Node::Range(a, b) | Node::Member(a, b) => fold_places(place.frame, &[*a, *b], host),
        Node::Lower(e) | Node::Upper(e) => fold_places(place.frame, &[*e], host),
        Node::SizeOf(m, u) => {
            if !is_size_frame(heap, place.frame) {
                panic!("BUG: a size is read in the size frame of its instance");
            }
            let d = instance_definition(heap, frame_instance(heap, place.frame));
            match ctx.size_row(d, *m, *u) {
                None => panic!("BUG: the table of the definition has the unit"),
                Some(e) => fold_places(place.frame, &[e], host),
            }
        }
        _ => Ok(None),
    }
}

/// What a fold reads of the set of an operand: whether it is empty, `Top`, may be a final violation,
/// and, when not `Top`, whether it may be a value.
struct OperandKind {
    empty: bool,
    top: bool,
    fin: bool,
    values: bool,
}

/// What a fold reads of the set of an operand, when the caller gave it.
fn operand_kind(reps: &ReadReps, q: Place) -> Option<OperandKind> {
    match reps.rep(q) {
        None => None,
        Some(rep) => {
            let kind = match rep {
                Rep::Top(_) => OperandKind {
                    empty: rep.is_empty(),
                    top: true,
                    fin: false,
                    values: true,
                },
                Rep::Single(_) => OperandKind {
                    empty: rep.is_empty(),
                    top: false,
                    fin: false,
                    values: true,
                },
                Rep::Plain(f, parts) => OperandKind {
                    empty: rep.is_empty(),
                    top: false,
                    fin: *f,
                    values: !parts.is_empty(),
                },
            };
            Some(kind)
        }
    }
}

/// The rule of a strict maker folded per operand (see the module).
fn try_strict_fold<M: SearchBuffer + SearchStep>(
    ctx: Ctx,
    heap: &mut Heap,
    reps: &ReadReps,
    place: Place,
    fold: &Fold,
    host: &mut M,
) -> Result<AResult, Halt> {
    let operands = &fold.operands;
    let mut any_empty = false;
    let mut any_top = false;
    let mut any_final = false;
    let mut all_values = true;
    let mut need = None;
    let mut i = 0;
    while need.is_none() && !any_empty && i < operands.len() {
        match operand_kind(reps, operands[i]) {
            None => need = Some(operands[i]),
            Some(kind) => {
                any_empty = any_empty || kind.empty;
                any_top = any_top || kind.top;
                any_final = any_final || kind.fin;
                all_values = all_values && kind.values;
            }
        }
        i += 1;
    }
    if let Some(q) = need {
        return Err(Halt::Need(q));
    }
    let top = !any_empty && any_top;
    let final_source = !any_empty && (any_final || (all_values && fold.violate));
    let mut gathered = lists::allocated(Gathered::try_initial(top, final_source, host))?;
    if !any_empty && !any_top && all_values && !fold.violate {
        let look = Look { ctx, reps };
        match try_search(heap, look, place, Mode::Values, &[], &mut Vec::new(), host) {
            Err(Halt::Stop(s)) => return Err(Halt::Stop(s)),
            Err(Halt::Need(p)) => panic!(
                "BUG: a folded strict maker reads only its operands, given ({}, {})",
                p.frame, p.expr
            ),
            Ok(values) => {
                gathered.rep = lists::allocated(Rep::try_join(&gathered.rep, &values.rep, host))?;
                gathered.any = gathered.any || values.any;
            }
        }
    }
    finish_fold(gathered, operands, host)
}

fn finish_fold<M: IndexBuffer + Slot<Place>>(
    mut gathered: Gathered,
    operands: &[Place],
    host: &mut M,
) -> Result<AResult, Halt> {
    if gathered.any {
        lists::allocated(lists::try_read_places(&mut gathered, operands, host))?;
    }
    Ok(gathered.into_result())
}

/// Collect the operand places in first-occurrence order before scanning for a decisive value.
fn try_and_or<M: TableBuffer<Place> + IndexBuffer + Slot<Place> + Slot<Rep> + OperandBuffer>(
    heap: &mut Heap,
    look: Look,
    frame: usize,
    exprs: &[usize],
    absorbing: bool,
    host: &mut M,
) -> Result<AResult, Halt> {
    step_room(exprs.len())?;
    let places = lists::allocated(host.fresh(exprs.len()))?;
    let operands = fill_places(frame, exprs, places);
    let ps = lists::allocated(try_distinct(&operands, host))?;
    let mut g = lists::allocated(Gathered::try_new(host))?;
    lists::try_junction(heap, look, None, &ps, absorbing, &mut g, host)?;
    Ok(g.into_result())
}

/// The rules of `AStep` at a place, but `supplied` and `openReads` (whose premises are facts of the
/// world: `supplied_outcomes`, `open_reads_outcome`): `step`, the concrete `step` over the outcomes
/// that the places it reads may have, and nothing at the unknown
/// element of a list; and the rules that read through a value on their own, `member` at a
/// projection, `head` and `tail` at `first` and `last`, `found` at `find`, `keys` at `unique` and
/// `index` (module `lists`). The outcomes and reads are those of all of them together.
///
/// `Halt::Need(q)` when a place `q` has no set given; then `more` gets the other places without a set
/// that the step reads after `q` whatever the sets of `q` and of them are (the element places of
/// `filter`, `sort`, `sum` and `product`, the member places of `AStep.member`, those of the other
/// branches of the search), in the order read, so that the caller gives them all before the step
/// runs again.
///
/// A `given` with a supplied value reads the places on the paths that the value names with the one
/// outcome that each has (`ReadReps::followed`).
pub fn abstract_step(
    ctx: Ctx,
    heap: &mut Heap,
    reps: &ReadReps,
    place: Place,
    more: &mut Vec<Place>,
) -> Result<AResult, Halt> {
    try_abstract_step(ctx, heap, reps, place, more, &mut Direct)
}

pub(super) trait DispatchBuffer {
    fn dispatch(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        reps: &ReadReps,
        place: Place,
        more: &mut Vec<Place>,
    ) -> Result<AResult, Halt>;
}

impl DispatchBuffer for Direct {
    fn dispatch(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        reps: &ReadReps,
        place: Place,
        more: &mut Vec<Place>,
    ) -> Result<AResult, Halt> {
        abstract_step(ctx, heap, reps, place, more)
    }
}

impl<M: Storage> DispatchBuffer for M {
    fn dispatch(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        reps: &ReadReps,
        place: Place,
        more: &mut Vec<Place>,
    ) -> Result<AResult, Halt> {
        try_abstract_step(ctx, heap, reps, place, more, self)
    }
}

fn try_abstract_step<
    M: SearchBuffer
        + SearchStep
        + FrameBuffer
        + RowBuffer
        + FindBuffer
        + TableBuffer<Place>
        + TableBuffer<u32>
        + Slot<Rep>
        + Slot<bool>
        + Slot<lists::Found>
        + Slot<Entry>,
>(
    ctx: Ctx,
    heap: &mut Heap,
    reps: &ReadReps,
    place: Place,
    more: &mut Vec<Place>,
    host: &mut M,
) -> Result<AResult, Halt> {
    if is_element(ctx, heap, place) {
        return Ok(lists::allocated(Gathered::try_new(host))?.into_result());
    }
    let node = &ctx.program.exprs.nodes[place.expr];
    let folded = lists::allocated(try_fold_operands(ctx, heap, place, node, host))?;
    let violate = matches!(node, Node::Violate(_, _, _));
    let look = Look { ctx, reps };
    if let Some(operands) = folded {
        let fold = Fold { operands, violate };
        return try_strict_fold(ctx, heap, reps, place, &fold, host);
    }
    match node {
        Node::Map(l, _)
        | Node::Filter(l, _)
        | Node::Sort(l, _, _)
        | Node::Find(l, _)
        | Node::Any(l, _)
        | Node::All(l, _)
        | Node::Sum(l, _, _)
        | Node::Product(l, _) => lists::try_body_operator(ctx, heap, look, place, *l, more, host),
        Node::First(l) | Node::Last(l) => lists::try_end(ctx, heap, look, place, *l, more, host),
        Node::Unique(l) | Node::Index(l) => lists::try_keyed(heap, look, place, *l, more, host),
        Node::Lookup(_, _) => lists::try_lookup(ctx, heap, look, place, more, host),
        Node::Project(_, _, _, _) => {
            let mut gathered = try_search(heap, look, place, Mode::Pass, &[], more, host)?;
            let member = try_abstract_member(ctx, heap, reps, place, more, host)?;
            lists::allocated(gathered.try_join(&member, host))?;
            Ok(gathered.into_result())
        }
        Node::Choose(_, _, _) => {
            Ok(try_search(heap, look, place, Mode::Cond, &[], more, host)?.into_result())
        }
        Node::And(es) | Node::Or(es) => {
            let absorbing = matches!(node, Node::Or(_));
            try_and_or(heap, look, place.frame, es, absorbing, host)
        }
        Node::Given(_, _) => {
            let met = &reps.followed.met;
            Ok(try_search(heap, look, place, Mode::Pass, met, more, host)?.into_result())
        }
        _ => Ok(try_search(heap, look, place, Mode::Pass, &[], more, host)?.into_result()),
    }
}

/// `AStep.member`: a projection reads the member of an instance that its operand may be, on its
/// own: every outcome that the member's place may have, with the operand and that place read.
/// Every member place is read whatever the sets of the others are, so when some have no set given,
/// the first is the error and the others go to `more` (`abstract_step`).
fn try_abstract_member<M: FrameBuffer + TableBuffer<Place> + IndexBuffer + Slot<Place>>(
    ctx: Ctx,
    heap: &mut Heap,
    reps: &ReadReps,
    place: Place,
    more: &mut Vec<Place>,
    host: &mut M,
) -> Result<AResult, Halt> {
    let (e, l) = match &ctx.program.exprs.nodes[place.expr] {
        Node::Project(e, l, _, _) => (*e, *l),
        _ => panic!("BUG: AStep.member is of a projection"),
    };
    let operand = Place {
        frame: place.frame,
        expr: e,
    };
    let insts = match reps.rep(operand) {
        None => return Err(Halt::Need(operand)),
        Some(rep) => rep.instances(),
    };
    let ps = lists::allocated(project_places(ctx, heap, l, insts, host))?;
    room(heap.cells.len())?;
    try_need_all(reps, &ps, more, host)?;
    lists::allocated(project_results(reps, operand, &ps, host))
}

fn project_places<M: FrameBuffer + TableBuffer<Place>>(
    ctx: Ctx,
    heap: &mut Heap,
    l: usize,
    insts: &[usize],
    host: &mut M,
) -> Result<Vec<Place>, Stop> {
    let mut ps = host.fresh(insts.len())?;
    let mut i = 0;
    loop {
        if i >= insts.len() {
            return Ok(ps);
        }
        let j = match instance_of_value(heap, insts[i]) {
            Some(j) => j,
            None => panic!("BUG: an instance of a set of outcomes is an instance value"),
        };
        let d = instance_definition(heap, j);
        let m = match ctx.member(d, l) {
            Some(m) => m,
            None => panic!("BUG: a projected member is of the definition of the instance"),
        };
        let frame = host.frame(heap, j, Some(l))?;
        ps.push(Place {
            frame,
            expr: m.expr,
        });
        i += 1;
    }
}

fn project_results<M: IndexBuffer + Slot<Place>>(
    reps: &ReadReps,
    operand: Place,
    ps: &[Place],
    host: &mut M,
) -> Result<AResult, Stop> {
    let mut gathered = Gathered::try_new(host)?;
    let mut k = 0;
    loop {
        if k >= ps.len() {
            return Ok(gathered.into_result());
        }
        let p = ps[k];
        let rep = match reps.rep(p) {
            None => panic!("BUG: every projected member has a set after try_need_all"),
            Some(rep) => rep,
        };
        if !rep.is_empty() {
            gathered.try_join_rep(rep, host)?;
            gathered.try_read(operand, host)?;
            gathered.try_read(p, host)?;
        }
        k += 1;
    }
}

/// The type of the member of a `given` place that no argument binds, or none when an
/// argument binds it (the premise `hb` of `AStep.supplied` and `AStep.openReads`).
fn unbound_given<'a>(ctx: Ctx<'a>, heap: &Heap, place: Place) -> Option<&'a Ty> {
    let l = match &ctx.program.exprs.nodes[place.expr] {
        Node::Given(l, _) => *l,
        _ => panic!("BUG: AStep.supplied and AStep.openReads are of a given"),
    };
    let instance = frame_instance(heap, place.frame);
    if instance_argument(heap, instance, l).is_some() {
        return None;
    }
    let d = instance_definition(heap, instance);
    match ctx.member(d, l) {
        Some(m) => Some(&m.ty),
        None => panic!("BUG: a given is of a member of the definition of its frame"),
    }
}

/// The path of the rows that a request may yet give: the position `0` alone, which is the path of no
/// instance that a request makes, as a position of a request is at least 1 and follows a label. One
/// instance for each definition stands for all its possible rows (Lean `World.row`).
pub fn row_path(heap: &mut Heap) -> usize {
    path_push(heap, 0, Seg::Position(0))
}

pub(super) trait SupplyBuffer: ApplicationBuffer + ListBuffer + Slot<Outcome> {
    fn shape_failure(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        frame: usize,
        ty: &Ty,
    ) -> Result<Outcome, Stop>;
}

impl SupplyBuffer for Direct {
    fn shape_failure(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        frame: usize,
        ty: &Ty,
    ) -> Result<Outcome, Stop> {
        Ok(raise(ctx, heap, frame, Requirement::Shape(copy_ty(ty))))
    }
}

impl<M: Storage> SupplyBuffer for M {
    fn shape_failure(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        frame: usize,
        ty: &Ty,
    ) -> Result<Outcome, Stop> {
        try_raise_shape(ctx, heap, frame, ty, self)
    }
}

/// `AStep.supplied`: the outcomes `Supplied` of a `given` whose value may still change (the caller
/// decides `World.Unsettled`): the violation `shape`, and for a list of rows of one definition the
/// list of its possible row (`row_path`), when the world has possible rows (`rows`). None when an
/// argument binds the `given`.
pub(super) fn supplied_outcomes<M: SupplyBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    place: Place,
    rows: bool,
    host: &mut M,
) -> Result<Vec<Outcome>, Stop> {
    let mut out = Vec::new();
    let ty = match unbound_given(ctx, heap, place) {
        None => return Ok(out),
        Some(x) => x,
    };
    let rejected = host.shape_failure(ctx, heap, place.frame, ty)?;
    host.store(&mut out, rejected)?;
    let dd = Ctx::row_definition(ty);
    if let Some(dd) = dd {
        if !rows {
            panic!("BUG: a list of rows that a request may supply has a fallback");
        }
        let t = try_row(heap, dd, 0, 0, Vec::new(), host)?;
        let list = host.list(heap, &[t])?;
        host.store(&mut out, Outcome::Val(list))?;
    }
    Ok(out)
}

/// `AStep.openReads`: the outcome of a `given` that a request of the world may yet supply (the
/// caller decides `World.Supplies` and gives the reads, `UnitReads`): the violation `shape`. None
/// when an argument binds the `given`.
pub fn open_reads_outcome(ctx: Ctx, heap: &mut Heap, place: Place) -> Option<Outcome> {
    match unbound_given(ctx, heap, place) {
        Some(ty) => {
            let o = raise(ctx, heap, place.frame, Requirement::Shape(copy_ty(ty)));
            Some(o)
        }
        None => None,
    }
}

mod lists;
pub(super) use lists::allocated;

#[cfg(test)]
mod tests;
