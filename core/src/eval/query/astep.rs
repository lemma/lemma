//! The abstract step (design B.2): what the rule of a place may give in a world, from the records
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
//!   set without a `present` source is seen (design A.2);
//! - the rigid value of `Single`, and the instances, lists and other values of the parts;
//! - for a condition of `choose` (`Mode::Cond`), also `true` and `false` when the set is `Top`: a
//!   condition reads only booleans and violations (`Chooses`).
//!
//! `and` and `or` are not searched: a junction is a left-to-right scan over the distinct places of
//! its operands (design B.2, `lists::junction`), as `any` and `all` over one list. A memo gives one
//! outcome per place, so a junction over operands with a place repeated is the junction over their
//! first occurrences.
//!
//! A rigid value of a `Top` place read otherwise is no other class: a projection, an instance of a
//! path and a unit read instances only (`Step.project`, `InstanceAt.app`, `unitOut`), so it has no
//! rule there, and a size gives any number, already in `Top`.
//!
//! The strict makers (`prim`, `range`, `lower`, `upper`, `member`, `violate`, `sizeOf`) are folded
//! per operand (design B.2): `Top` when an operand is `Top`, the `final` flag when an operand may be
//! a final violation, and the values from the product of the values of the operands by the concrete
//! `step` (one step when every operand is `Single`).
//!
//! The list operators are in the module `lists` (design L.2 to L.5, revision 3).

use crate::eval::cells::{
    frame_instance, frame_positions, instance_argument, instance_definition, instance_of_value,
    instance_path, make_instance, member_place, path_push, path_segments, thunk_ready, value_bool,
    value_inst, value_list,
};
use crate::eval::context::Ctx;
use crate::eval::copies::{copy_ty, one_id, two_ids};
use crate::eval::heap::{Heap, Requirement, Seg};
use crate::eval::outcome::{Entry, Memo, Outcome, Place, Stepped};
use crate::eval::outcomes::raise;
use crate::eval::query::table::{DepthTable, Parts, Rep};
use crate::eval::reads::places_of;
use crate::eval::steps::step;
use crate::eval::table::KeyTable;
use crate::eval::units::is_size_frame;
use crate::ir::program::Node;
use crate::ir::syntax::{Elem, Ty};

/// The sets of outcomes of the places that the abstract step reads, given by the caller: a place
/// to its `Rep`, in the order given.
pub struct ReadReps {
    pub places: Vec<Place>,
    pub reps: Vec<Rep>,
    pub index: KeyTable,
}

impl ReadReps {
    pub fn new() -> ReadReps {
        ReadReps {
            places: Vec::new(),
            reps: Vec::new(),
            index: KeyTable::new(),
        }
    }

    /// Give the set of outcomes of a place that has none yet.
    pub fn give(&mut self, place: Place, rep: Rep) {
        if !self
            .index
            .insert((place.frame, place.expr, 0), self.places.len())
        {
            panic!("BUG: a place is given one set of outcomes");
        }
        self.places.push(place);
        self.reps.push(rep);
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

/// Every place of `ps` has a set given; else the first that has none is the error, and the others
/// that have none go to `more` (`abstract_step`). For places a rule reads whatever their sets are.
fn need_all(reps: &ReadReps, ps: &[Place], more: &mut Vec<Place>) -> Result<(), Place> {
    let mut missing: Vec<Place> = Vec::new();
    let mut k = 0;
    while k < ps.len() {
        if !reps.has(ps[k]) {
            missing.push(ps[k]);
        }
        k += 1;
    }
    if missing.is_empty() {
        return Ok(());
    }
    let mut j = 1;
    while j < missing.len() {
        more.push(missing[j]);
        j += 1;
    }
    Err(missing[0])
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
fn need_in_order(reps: &ReadReps, ps: &[Place], more: &mut Vec<Place>) -> Result<bool, Place> {
    let mut first = ps.len();
    let mut empty = false;
    let mut k = 0;
    while !empty && k < ps.len() {
        if let Some(e) = given_empty(reps, ps[k]) {
            empty = e;
        } else if first == ps.len() {
            first = k;
        } else {
            more.push(ps[k]);
        }
        k += 1;
    }
    if first < ps.len() {
        Err(ps[first])
    } else {
        Ok(!empty)
    }
}

/// The places of a list, each once, in the order of their first occurrences.
fn distinct(ps: &[Place]) -> Vec<Place> {
    let mut out = Vec::new();
    let mut seen = KeyTable::new();
    let mut i = 0;
    while i < ps.len() {
        if seen.insert((ps[i].frame, ps[i].expr, 0), out.len()) {
            out.push(ps[i]);
        }
        i += 1;
    }
    out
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
    fn new() -> Gathered {
        Gathered {
            rep: Rep::empty(),
            reads: Vec::new(),
            seen: KeyTable::new(),
            any: false,
        }
    }

    fn read(&mut self, p: Place) {
        if self.seen.insert((p.frame, p.expr, 0), self.reads.len()) {
            self.reads.push(p);
        }
    }

    /// A branch that gives an outcome from the places it read.
    fn add(&mut self, heap: &Heap, reads: &[Place], o: Outcome) {
        self.rep = Rep::add(heap, &self.rep, o);
        let mut i = 0;
        while i < reads.len() {
            self.read(reads[i]);
            i += 1;
        }
        self.any = true;
    }

    /// Add the outcomes and the reads of another rule of the place.
    fn join(&mut self, other: &AResult) {
        self.rep = Rep::join(&self.rep, &other.rep);
        let mut i = 0;
        while i < other.reads.len() {
            self.read(other.reads[i]);
            i += 1;
        }
    }

    /// Add a set of outcomes that a run gives.
    fn join_rep(&mut self, rep: &Rep) {
        self.rep = Rep::join(&self.rep, rep);
        self.any = true;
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

/// The witnesses of the set of outcomes of a place, read in a mode (see the module).
fn witnesses(ctx: Ctx, heap: &mut Heap, p: Place, rep: &Rep, mode: Mode) -> Vec<Outcome> {
    let mut ws = Vec::new();
    push_witnesses(ctx, heap, p, rep, mode, &mut ws);
    ws
}

/// The witnesses of a set of outcomes, pushed.
fn push_witnesses(
    ctx: Ctx,
    heap: &mut Heap,
    p: Place,
    rep: &Rep,
    mode: Mode,
    ws: &mut Vec<Outcome>,
) {
    match rep {
        Rep::Top(parts) => {
            match mode {
                Mode::Values => panic!("BUG: a folded strict operand that is Top is not searched"),
                Mode::Pass => ws.push(present_witness(ctx, heap, p)),
                Mode::Cond => {
                    ws.push(present_witness(ctx, heap, p));
                    ws.push(Outcome::Val(value_bool(heap, true)));
                    ws.push(Outcome::Val(value_bool(heap, false)));
                }
            }
            push_values(ws, parts);
        }
        Rep::Single(r) => ws.push(Outcome::Val(*r)),
        Rep::Plain(f, parts) => {
            let values_only = matches!(mode, Mode::Values);
            if *f && !values_only {
                ws.push(final_witness(ctx, heap, p));
            }
            push_values(ws, parts);
        }
    }
}

/// The values of the parts of a set as witnesses: its instances, lists and other values.
fn push_values(ws: &mut Vec<Outcome>, parts: &Parts) {
    let mut i = 0;
    while i < parts.insts.items.len() {
        ws.push(Outcome::Val(parts.insts.items[i]));
        i += 1;
    }
    let mut i = 0;
    while i < parts.lists.items.len() {
        ws.push(Outcome::Val(parts.lists.items[i]));
        i += 1;
    }
    let mut i = 0;
    while i < parts.other.items.len() {
        ws.push(Outcome::Val(parts.other.items[i]));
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
        let start = self.pool.len();
        let mut i = 0;
        while i < ws.len() {
            self.pool.push(ws[i]);
            i += 1;
        }
        self.places.push(p);
        self.starts.push(start);
        self.ends.push(self.pool.len());
        self.taken.push(start);
        memo.push(Entry {
            place: p,
            outcome: ws[0],
        });
    }

    /// Take the next witness of the last place that has one left, after popping the entries of
    /// the places whose witnesses are all taken. Whether there was one.
    fn advance(&mut self, memo: &mut Memo) -> bool {
        let mut moved = false;
        while !moved && !self.places.is_empty() {
            let n = self.places.len();
            memo.pop();
            let next = self.taken[n - 1] + 1;
            if next < self.ends[n - 1] {
                self.taken[n - 1] = next;
                memo.push(Entry {
                    place: self.places[n - 1],
                    outcome: self.pool[next],
                });
                moved = true;
            } else {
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

/// What the abstract rules look at besides the heap: the context, the given sets of outcomes and
/// the depth limit of the world.
#[derive(Clone, Copy)]
struct Look<'c, 'r> {
    ctx: Ctx<'c>,
    reps: &'r ReadReps,
    limit: usize,
}

/// The search over the concrete `step` of a place: every branch of witnesses, the outcomes of the
/// complete branches within the depth limit, and their reads. The `fixed` entries are in the memo
/// in every branch (the one list of a list operator, chosen by the caller). A branch that needs a
/// place with no set given ends there; the branches are apart, so the others still run, and every
/// place they need with no set is read whatever the sets of the others are: the first is the
/// error, and the others go to `more` (`abstract_step`).
fn search(
    heap: &mut Heap,
    depths: &mut DepthTable,
    look: Look,
    place: Place,
    mode: Mode,
    fixed: &[Entry],
    more: &mut Vec<Place>,
) -> Result<Gathered, Place> {
    let ctx = look.ctx;
    let reps = look.reps;
    let limit = look.limit;
    let mut memo = Memo::new();
    let mut f = 0;
    while f < fixed.len() {
        memo.push(fixed[f]);
        f += 1;
    }
    let mut choices = Choices::new();
    let mut gathered = Gathered::new();
    let mut missing: Vec<Place> = Vec::new();
    let mut seen = KeyTable::new();
    let mut searching = true;
    while searching {
        let mut leaf = false;
        match step(ctx, heap, &memo, place, 0) {
            Stepped::Done(reads, o) => {
                if depths.within(heap, o, limit) {
                    gathered.add(heap, &reads, o);
                }
                leaf = true;
            }
            Stepped::Need(p, _) => match reps.rep(p) {
                None => {
                    if seen.insert((p.frame, p.expr, 0), missing.len()) {
                        missing.push(p);
                    }
                    leaf = true;
                }
                Some(rep) => {
                    let ws = witnesses(ctx, heap, p, rep, mode);
                    if ws.is_empty() {
                        leaf = true;
                    } else {
                        choices.open(&mut memo, p, &ws);
                    }
                }
            },
        }
        if leaf {
            searching = choices.advance(&mut memo);
        }
    }
    if !missing.is_empty() {
        let mut k = 1;
        while k < missing.len() {
            more.push(missing[k]);
            k += 1;
        }
        return Err(missing[0]);
    }
    Ok(gathered)
}

/// Whether a place is the unknown element of a list: a binder bound at the position `0` (Lean
/// `Place.IsElement`).
pub fn is_element(ctx: Ctx, heap: &Heap, place: Place) -> bool {
    match &ctx.program.exprs.nodes[place.expr] {
        Node::Binder(k) => {
            let positions = frame_positions(heap, place.frame);
            *k < positions.len() && positions[*k] == 0
        }
        _ => false,
    }
}

/// A strict maker folded per operand: the places of its operands, in order, and whether it is
/// `violate`, whose values give a final violation.
struct Fold {
    operands: Vec<Place>,
    violate: bool,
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
fn strict_fold(
    ctx: Ctx,
    heap: &mut Heap,
    depths: &mut DepthTable,
    limit: usize,
    reps: &ReadReps,
    place: Place,
    fold: &Fold,
) -> Result<AResult, Place> {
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
        return Err(q);
    }
    let mut gathered = Gathered::new();
    if any_empty {
        return Ok(gathered.into_result());
    }
    if any_top {
        gathered.rep = Rep::Top(crate::eval::query::table::Parts::empty());
        gathered.any = true;
    } else {
        if any_final {
            gathered.rep = Rep::Plain(true, crate::eval::query::table::Parts::empty());
            gathered.any = true;
        }
        if all_values {
            if fold.violate {
                gathered.rep = Rep::Plain(true, crate::eval::query::table::Parts::empty());
                gathered.any = true;
            } else {
                let look = Look { ctx, reps, limit };
                match search(
                    heap,
                    depths,
                    look,
                    place,
                    Mode::Values,
                    &[],
                    &mut Vec::new(),
                ) {
                    Err(p) => panic!(
                        "BUG: a folded strict maker reads only its operands, given ({}, {})",
                        p.frame, p.expr
                    ),
                    Ok(values) => {
                        gathered.rep = Rep::join(&gathered.rep, &values.rep);
                        gathered.any = gathered.any || values.any;
                    }
                }
            }
        }
    }
    if gathered.any {
        let mut i = 0;
        while i < operands.len() {
            gathered.read(operands[i]);
            i += 1;
        }
    }
    Ok(gathered.into_result())
}

/// The rules of `AStep` at a place, but `supplied` and `openReads` (whose premises are facts of the
/// world: `supplied_outcomes`, `open_reads_outcome`): `step`, the concrete `step` over the outcomes
/// that the places it reads may have, within the depth limit of the world and nothing at the unknown
/// element of a list; and the rules that read through a value on their own, `member` at a
/// projection, `head` and `tail` at `first` and `last`, `found` at `find`, `keys` at `unique` and
/// `index` (module `lists`). The outcomes and reads are those of all of them together.
///
/// `Err(q)` when a place `q` has no set given; then `more` gets the other places without a set
/// that the step reads after `q` whatever the sets of `q` and of them are (the element places of
/// `filter`, `sort`, `sum` and `product`, the member places of `AStep.member`, those of the other
/// branches of the search), in the order read, so that the caller gives them all before the step
/// runs again.
pub fn abstract_step(
    ctx: Ctx,
    heap: &mut Heap,
    depths: &mut DepthTable,
    limit: usize,
    reps: &ReadReps,
    place: Place,
    more: &mut Vec<Place>,
) -> Result<AResult, Place> {
    if is_element(ctx, heap, place) {
        return Ok(Gathered::new().into_result());
    }
    let node = &ctx.program.exprs.nodes[place.expr];
    let folded = match node {
        Node::Prim(_, es) | Node::Violate(_, es, _) => Some(places_of(place.frame, es)),
        Node::Range(a, b) | Node::Member(a, b) => Some(places_of(place.frame, &two_ids(*a, *b))),
        Node::Lower(e) | Node::Upper(e) => Some(places_of(place.frame, &one_id(*e))),
        Node::SizeOf(m, u) => {
            if !is_size_frame(heap, place.frame) {
                panic!("BUG: a size is read in the size frame of its instance");
            }
            let d = instance_definition(heap, frame_instance(heap, place.frame));
            match ctx.size_row(d, *m, *u) {
                None => panic!("BUG: the table of the definition has the unit"),
                Some(e) => Some(places_of(place.frame, &one_id(e))),
            }
        }
        _ => None,
    };
    let violate = matches!(node, Node::Violate(_, _, _));
    let look = Look { ctx, reps, limit };
    if let Some(operands) = folded {
        let fold = Fold { operands, violate };
        return strict_fold(ctx, heap, depths, limit, reps, place, &fold);
    }
    match node {
        Node::Map(l, _)
        | Node::Filter(l, _)
        | Node::Sort(l, _, _)
        | Node::Find(l, _)
        | Node::Any(l, _)
        | Node::All(l, _)
        | Node::Sum(l, _, _)
        | Node::Product(l, _) => lists::body_operator(ctx, heap, depths, look, place, *l, more),
        Node::First(l) | Node::Last(l) => lists::end(ctx, heap, depths, look, place, *l, more),
        Node::Unique(l) | Node::Index(l) => lists::keyed(ctx, heap, look, place, *l),
        Node::Lookup(_, _) => lists::lookup(ctx, heap, depths, look, place, more),
        Node::Project(_, _, _, _) => {
            let mut gathered = search(heap, depths, look, place, Mode::Pass, &[], more)?;
            let member = abstract_member(ctx, heap, reps, place, more)?;
            gathered.join(&member);
            Ok(gathered.into_result())
        }
        Node::Choose(_, _, _) => {
            Ok(search(heap, depths, look, place, Mode::Cond, &[], more)?.into_result())
        }
        Node::And(es) | Node::Or(es) => {
            let absorbing = matches!(node, Node::Or(_));
            let ps = distinct(&places_of(place.frame, es));
            let mut g = Gathered::new();
            lists::junction(heap, look, None, &ps, absorbing, &mut g)?;
            Ok(g.into_result())
        }
        _ => Ok(search(heap, depths, look, place, Mode::Pass, &[], more)?.into_result()),
    }
}

/// `AStep.member`: a projection reads the member of an instance that its operand may be, on its
/// own: every outcome that the member's place may have, with the operand and that place read.
/// Every member place is read whatever the sets of the others are, so when some have no set given,
/// the first is the error and the others go to `more` (`abstract_step`).
pub fn abstract_member(
    ctx: Ctx,
    heap: &mut Heap,
    reps: &ReadReps,
    place: Place,
    more: &mut Vec<Place>,
) -> Result<AResult, Place> {
    let (e, l) = match &ctx.program.exprs.nodes[place.expr] {
        Node::Project(e, l, _, _) => (*e, *l),
        _ => panic!("BUG: AStep.member is of a projection"),
    };
    let operand = Place {
        frame: place.frame,
        expr: e,
    };
    let insts = match reps.rep(operand) {
        None => return Err(operand),
        Some(Rep::Single(_)) => Vec::new(),
        Some(Rep::Top(parts)) | Some(Rep::Plain(_, parts)) => {
            let mut v = Vec::new();
            let mut i = 0;
            while i < parts.insts.items.len() {
                v.push(parts.insts.items[i]);
                i += 1;
            }
            v
        }
    };
    let mut ps: Vec<Place> = Vec::new();
    let mut i = 0;
    while i < insts.len() {
        let j = match instance_of_value(heap, insts[i]) {
            Some(j) => j,
            None => panic!("BUG: an instance of a set of outcomes is an instance value"),
        };
        let d = instance_definition(heap, j);
        let m = match ctx.member(d, l) {
            Some(m) => m,
            None => panic!("BUG: a projected member is of the definition of the instance"),
        };
        ps.push(member_place(heap, j, l, m.expr));
        i += 1;
    }
    need_all(reps, &ps, more)?;
    let mut gathered = Gathered::new();
    let mut k = 0;
    while k < ps.len() {
        match reps.rep(ps[k]) {
            None => panic!("BUG: every member place has its set once need_all holds"),
            Some(rep) => {
                if !rep.is_empty() {
                    gathered.rep = Rep::join(&gathered.rep, rep);
                    gathered.read(operand);
                    gathered.read(ps[k]);
                }
            }
        }
        k += 1;
    }
    Ok(gathered.into_result())
}

/// The number of rows that a path passes through: its positions right after a label (Lean
/// `Key.rows`).
pub fn key_rows(heap: &Heap, path: usize) -> usize {
    let segs = path_segments(heap, path);
    let mut rows = 0;
    let mut i = 1;
    while i < segs.len() {
        if matches!(segs[i], Seg::Position(_)) && matches!(segs[i - 1], Seg::Label(_)) {
            rows += 1;
        }
        i += 1;
    }
    rows
}

/// The member of a `given` place that no argument binds: its label and its type, or none when an
/// argument binds it (the premise `hb` of `AStep.supplied` and `AStep.openReads`).
fn unbound_given(ctx: Ctx, heap: &Heap, place: Place) -> Option<(usize, Ty)> {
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
        Some(m) => Some((l, copy_ty(&m.ty))),
        None => panic!("BUG: a given is of a member of the definition of its frame"),
    }
}

/// `AStep.supplied`: the outcomes `Supplied` of a `given` whose value may still change (the caller
/// decides `World.Unsettled`): the violation `shape`, and for a list of rows of one definition the
/// list of the row at the position `0` when its path passes through at most `rows_limit` rows.
/// None when an argument binds the `given`.
pub fn supplied_outcomes(
    ctx: Ctx,
    heap: &mut Heap,
    place: Place,
    rows_limit: usize,
) -> Vec<Outcome> {
    let mut out = Vec::new();
    let (l, ty) = match unbound_given(ctx, heap, place) {
        None => return out,
        Some(x) => x,
    };
    out.push(raise(
        ctx,
        heap,
        place.frame,
        Requirement::Shape(copy_ty(&ty)),
    ));
    let dd = match &ty {
        Ty::List(Elem::Inst(ds)) if ds.len() == 1 => Some(ds[0]),
        Ty::List(Elem::Row(d)) => Some(*d),
        _ => None,
    };
    if let Some(dd) = dd {
        let instance = frame_instance(heap, place.frame);
        let base = instance_path(heap, instance);
        let key = path_push(heap, base, Seg::Label(l));
        let path = path_push(heap, key, Seg::Position(0));
        if key_rows(heap, path) <= rows_limit {
            let row = make_instance(heap, dd, path, Vec::new());
            let v = value_inst(heap, row);
            let t = thunk_ready(heap, v);
            out.push(Outcome::Val(value_list(heap, one_id(t))));
        }
    }
    out
}

/// `AStep.openReads`: the outcome of a `given` that a request of the world may yet supply (the
/// caller decides `World.Supplies` and gives the reads, `UnitReads`): the violation `shape`. None
/// when an argument binds the `given`.
pub fn open_reads_outcome(ctx: Ctx, heap: &mut Heap, place: Place) -> Option<Outcome> {
    match unbound_given(ctx, heap, place) {
        Some((_, ty)) => {
            let o = raise(ctx, heap, place.frame, Requirement::Shape(ty));
            Some(o)
        }
        None => None,
    }
}

mod lists;

#[cfg(test)]
mod tests;
