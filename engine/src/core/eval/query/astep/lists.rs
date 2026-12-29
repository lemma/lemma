//! The list operators of the abstract step.
//!
//! A place that is not `Top` has at most one outcome in a world (L.1), so each list of its set is
//! one concrete list, looked at on its own; a `Top` place holds no list (its lists are its family,
//! L.3), and no rule looks into it (L.2, `FamilyUnobserved`):
//!
//! - `blocked`: `map`, `filter`, `sort`, `find`, `any`, `all`, `sum` and `product` of a list whose
//!   place is `Top` have no rule. The premise `hc` of `AStep.step` (and `hch` of `AStep.found`) is
//!   `¬ w.Changes ⟨Φ, l⟩`, and a good place changes exactly when it may have a `present` source
//!   (`FamilyUnobserved.changes`), so `hc` is decided by the set of the list.
//! - `head`: `first` and `last` of a `Top` list are `Top` and read the list (a `present` source
//!   passed on); what they give from an element is `MayOut.pick`, outside the abstract step.
//! - `keys`, `keysRead`: `unique` and `index` of a `Top` list are `Top` and read the list; what
//!   they read of its elements is `MayRead'`, outside the abstract step.
//! - `lookup`: with a `Top` table, `Top`, reading the table and the keys in every run.
//!
//! Over the one list of a place that is not `Top`, the rules read every element place (`filter`,
//! `sort`, `sum`, `product`, `unique`, `index`) or a prefix of them (`any`, `all`, `find`, decided by
//! `decide`, L.5). A rule reads only in a run that completes: every place it reads has an outcome.
//! The element places of one list differ by position, so each is its own place.

use super::{try_distinct, try_search, try_witnesses, AResult, Gathered, Look, Mode};
use crate::eval::cells::{
    instance_of_value, list_len, try_element, FrameBuffer, OperandBuffer, RowBuffer,
};
use crate::eval::context::Ctx;
use crate::eval::heap::{Cell, Draft, Heap, Span};
use crate::eval::keyed::{key_len, try_key_place};
use crate::eval::outcome::{Entry, Outcome, Place};
use crate::eval::query::decide::{
    find_reads, found_at, junction_reads, lookup_row, may_bool, may_not, may_violation,
};
use crate::eval::query::table::{room, step_room, Halt, IdSet, Parts, Rep};
use crate::eval::reads::thunk_read;
use crate::eval::steps_lists::{FindBuffer, MapBuffer};
use crate::eval::storage::{self, Stop};
use crate::eval::table::IndexBuffer;
use crate::ir::program::Node;
use crate::plan::premises::TableBuffer;
use crate::plan::typing::Slot;

/// A list operator at its place, with the place of its list.
#[derive(Clone, Copy)]
pub(super) struct At<'c, 'r> {
    pub(super) ctx: Ctx<'c>,
    pub(super) look: Look<'c, 'r>,
    pub(super) place: Place,
    pub(super) rho: Place,
}

/// The set of outcomes of a place that the caller gave, or the place, needed.
fn rep_of<'r>(look: Look<'_, 'r>, p: Place) -> Result<&'r Rep, Halt> {
    match look.reps.rep(p) {
        Some(rep) => Ok(rep),
        None => Err(Halt::Need(p)),
    }
}

/// The set of outcomes of a place that the caller gave, which `need_in_order` made sure of.
fn given<'r>(look: Look<'_, 'r>, p: Place) -> &'r Rep {
    match look.reps.rep(p) {
        Some(rep) => rep,
        None => panic!("BUG: a place read has its set once need_in_order holds"),
    }
}

/// A `Plain` set whose violations may be final.
fn final_flag(rep: &Rep) -> bool {
    match rep {
        Rep::Plain(f, _) => *f,
        _ => false,
    }
}

/// A `Plain` set with no values.
fn no_values(rep: &Rep) -> bool {
    match rep {
        Rep::Plain(_, p) => p.is_empty(),
        _ => false,
    }
}

/// A copy of the set of outcomes of a place that the caller gave, or the place, needed.
fn rep_copy<M: IndexBuffer>(look: Look, p: Place, host: &mut M) -> Result<Rep, Halt> {
    let rep = rep_of(look, p)?;
    match rep.try_copy(host) {
        Ok(copy) => Ok(copy),
        Err(reason) => Err(Halt::Stop(reason)),
    }
}

/// Copies of the sets of outcomes of places read in order, up to and with the first empty one
/// (no run reads past it); or the first place before it whose set was not given, needed.
fn reps_in_order<M: IndexBuffer + Slot<Rep>>(
    look: Look,
    ps: &[Place],
    host: &mut M,
) -> Result<Vec<Rep>, Halt> {
    let mut out: Vec<Rep> = Vec::new();
    let mut empty = false;
    let mut k = 0;
    loop {
        if empty || k >= ps.len() {
            return Ok(out);
        }
        let rep = rep_copy(look, ps[k], host)?;
        empty = rep.is_empty();
        if let Err(reason) = host.store(&mut out, rep) {
            return Err(Halt::Stop(reason));
        }
        k += 1;
    }
}

/// A violation can propagate a missing source at Top. Otherwise it is final.
fn violation_rep<M: IndexBuffer>(top: bool, host: &mut M) -> Result<Rep, Stop> {
    let parts = Parts::try_empty(host)?;
    if top {
        Ok(Rep::Top(parts))
    } else {
        Ok(Rep::Plain(true, parts))
    }
}

fn length(heap: &Heap, list: usize) -> usize {
    match list_len(heap, list) {
        Some(n) => n,
        None => panic!("BUG: the list of a list operator is a list or a table"),
    }
}

/// The places of an expression in the frames of the elements of a list, in order (Lean
/// `elementPlaces`), with the thunks of the elements.
pub(super) fn try_element_places<M: MapBuffer>(
    heap: &mut Heap,
    place: Place,
    list: usize,
    expr: usize,
    host: &mut M,
) -> Result<(Vec<usize>, Vec<Place>), Stop> {
    let n = length(heap, list);
    let mut ts = host.fresh(n)?;
    let mut ps = host.fresh(n)?;
    let mut k = 0;
    loop {
        if k >= n {
            return Ok((ts, ps));
        }
        let t = try_element(heap, list, k, host)?;
        let position = k + 1;
        let frame = host.bind(heap, place, t, position)?;
        ts.push(t);
        ps.push(Place { frame, expr });
        k = position;
    }
}

fn is_map(node: &Node) -> bool {
    matches!(node, Node::Map(_, _))
}

/// The list operators with a body: no rule over a `Top` list (`hc`); `map` by the search; over a
/// list that may be a violation, that violation (`*None`); over each list, the rule of the operator.
pub(super) fn try_body_operator<
    M: FindBuffer + super::SearchBuffer + super::SearchStep + Slot<Rep> + Slot<bool> + Slot<Found>,
>(
    ctx: Ctx,
    heap: &mut Heap,
    look: Look,
    place: Place,
    l: usize,
    more: &mut Vec<Place>,
    host: &mut M,
) -> Result<AResult, Halt> {
    let rho = Place {
        frame: place.frame,
        expr: l,
    };
    let rep = rep_of(look, rho)?;
    let mut g = allocated(Gathered::try_new(host))?;
    if rep.is_top() {
        return Ok(g.into_result());
    }
    if is_map(&ctx.program.exprs.nodes[place.expr]) {
        return Ok(try_search(heap, look, place, Mode::Pass, &[], more, host)?.into_result());
    }
    if may_violation(rep) {
        let violation = allocated(violation_rep(false, host))?;
        allocated(g.try_join_rep(&violation, host))?;
        allocated(g.try_read(rho, host))?;
    }
    let at = At {
        ctx,
        look,
        place,
        rho,
    };
    over_lists(heap, at, rep.lists(), &mut g, more, host)?;
    Ok(g.into_result())
}

/// The step of a list operator over each of the lists it may be over.
fn over_lists<
    M: FindBuffer + super::SearchBuffer + super::SearchStep + Slot<Rep> + Slot<bool> + Slot<Found>,
>(
    heap: &mut Heap,
    at: At,
    lists: &[usize],
    g: &mut Gathered,
    more: &mut Vec<Place>,
    host: &mut M,
) -> Result<(), Halt> {
    let mut i = 0;
    while i < lists.len() {
        room(heap.cells.len())?;
        room(g.reads.len())?;
        over_list(heap, at, lists[i], g, more, host)?;
        i += 1;
    }
    Ok(())
}

/// The rule of a list operator with a body (not `map`) over one list; `more` as in
/// `abstract_step`.
fn over_list<
    M: FindBuffer + super::SearchBuffer + super::SearchStep + Slot<Rep> + Slot<bool> + Slot<Found>,
>(
    heap: &mut Heap,
    at: At,
    v: usize,
    g: &mut Gathered,
    more: &mut Vec<Place>,
    host: &mut M,
) -> Result<(), Halt> {
    match &at.ctx.program.exprs.nodes[at.place.expr] {
        Node::Filter(_, e) | Node::Sort(_, e, _) | Node::Sum(_, e, _) | Node::Product(_, e) => {
            try_elementwise(heap, at, v, *e, g, more, host)
        }
        Node::Any(_, e) => try_quantifier(heap, at, v, *e, true, g, host),
        Node::All(_, e) => try_quantifier(heap, at, v, *e, false, g, host),
        Node::Find(_, e) => try_find(heap, at, v, *e, g, host),
        _ => panic!("BUG: a list operator with a body"),
    }
}

/// `filter`, `sort`, `sum` and `product` over one list (`strict` over every element): `Top` when
/// an element place is `Top`; else a final violation when one may be one, and the values of the
/// concrete `step` over the values of the elements. The list and every element place are read
/// when the step gives an outcome (a run reads only when it completes), as
/// `strict_fold` does. The element places are read in order, so an empty set gives nothing and the
/// places after it are not read (`need_in_order`).
pub(super) fn try_elementwise<M: MapBuffer + super::SearchBuffer + super::SearchStep>(
    heap: &mut Heap,
    at: At,
    v: usize,
    expr: usize,
    g: &mut Gathered,
    more: &mut Vec<Place>,
    host: &mut M,
) -> Result<(), Halt> {
    let (_, ps) = allocated(try_element_places(heap, at.place, v, expr, host))?;
    if !super::try_need_in_order(at.look.reps, &ps, more, host)? {
        return Ok(());
    }
    let mut any_empty = false;
    let mut any_top = false;
    let mut any_final = false;
    let mut all_values = true;
    let mut k = 0;
    while k < ps.len() {
        let r = given(at.look, ps[k]);
        any_empty = any_empty || r.is_empty();
        any_top = any_top || r.is_top();
        any_final = any_final || final_flag(r);
        all_values = all_values && !no_values(r);
        k += 1;
    }
    if any_empty {
        return Ok(());
    }
    let mut gives = false;
    if any_top {
        let top = allocated(violation_rep(true, host))?;
        allocated(g.try_join_rep(&top, host))?;
        gives = true;
    } else {
        if any_final {
            let violation = allocated(violation_rep(false, host))?;
            allocated(g.try_join_rep(&violation, host))?;
            gives = true;
        }
        if all_values {
            let fixed = [Entry {
                place: at.rho,
                outcome: Outcome::Val(v),
            }];
            match super::try_search(
                heap,
                at.look,
                at.place,
                Mode::Values,
                &fixed,
                &mut Vec::new(),
                host,
            ) {
                Err(Halt::Stop(s)) => return Err(Halt::Stop(s)),
                Err(Halt::Need(p)) => panic!(
                    "BUG: a list operator over a list reads only its list and its element places, \
                     not ({}, {})",
                    p.frame, p.expr
                ),
                Ok(values) => {
                    if values.any {
                        allocated(g.try_join_rep(&values.rep, host))?;
                        gives = true;
                    }
                }
            }
        }
    }
    if gives {
        allocated(g.try_read(at.rho, host))?;
        allocated(try_read_places(g, &ps, host))?;
    }
    Ok(())
}

/// Build the row frames and scan their predicates with the same allocation history.
fn try_quantifier<M: MapBuffer + OperandBuffer + IndexBuffer + Slot<Rep> + Slot<Place>>(
    heap: &mut Heap,
    at: At,
    v: usize,
    expr: usize,
    absorbing: bool,
    g: &mut Gathered,
    host: &mut M,
) -> Result<(), Halt> {
    let (_, ps) = allocated(try_element_places(heap, at.place, v, expr, host))?;
    try_junction(heap, at.look, Some(at.rho), &ps, absorbing, g, host)
}

/// Stop at the first operand that cannot pass control to the next one.
/// A missing set after that point cannot suspend this junction.
fn junction_operands<M: IndexBuffer + Slot<Rep>>(
    heap: &Heap,
    look: Look,
    ps: &[Place],
    absorbing: bool,
    host: &mut M,
) -> Result<Vec<Rep>, Halt> {
    let mut reps = Vec::new();
    let mut go = true;
    loop {
        if !go || reps.len() >= ps.len() {
            return Ok(reps);
        }
        let rep = rep_copy(look, ps[reps.len()], host)?;
        go = may_not(heap, absorbing, &rep);
        allocated(host.store(&mut reps, rep))?;
    }
}

/// A junction (`GetJunction`, `junction`), absorbing `true` (`or`, `any`) or `false` (`and`,
/// `all`), over distinct places `ps` in order: the operands of `and` and `or` (their first
/// occurrences, `abstract_step`), or the conditions of the elements of one list of `any` and `all`
/// after that list, `list`, read first. A left-to-right scan: the places read while
/// every earlier one may be another outcome and the run completes (`junction_reads`); the
/// absorbing boolean when one read may be it; after every place, each another outcome, the other
/// boolean when each may be a value, and a violation when one may be one. `Halt::Need(q)` for the first
/// place `q` a run may reach that has no set given: no run reads a place after it.
pub(super) fn try_junction<M: OperandBuffer + IndexBuffer + Slot<Rep> + Slot<Place>>(
    heap: &mut Heap,
    look: Look,
    list: Option<Place>,
    ps: &[Place],
    absorbing: bool,
    g: &mut Gathered,
    host: &mut M,
) -> Result<(), Halt> {
    let reps = junction_operands(heap, look, ps, absorbing, host)?;
    let m = junction_reads(heap, absorbing, &reps);
    if !ps.is_empty() && m == 0 {
        return Ok(());
    }
    if let Some(rho) = list {
        allocated(g.try_read(rho, host))?;
    }
    allocated(junction_results(heap, ps, &reps, m, absorbing, g, host))
}

fn junction_results<M: OperandBuffer + IndexBuffer + Slot<Place>>(
    heap: &mut Heap,
    ps: &[Place],
    reps: &[Rep],
    m: usize,
    absorbing: bool,
    g: &mut Gathered,
    host: &mut M,
) -> Result<(), Stop> {
    let mut k = 0;
    let mut hit = false;
    let mut every = m == ps.len();
    let mut values = true;
    let mut violation = false;
    let mut present = false;
    loop {
        if k >= m {
            break;
        }
        g.try_read(ps[k], host)?;
        let rep = &reps[k];
        hit = hit || may_bool(heap, absorbing, rep);
        every = every && may_not(heap, absorbing, rep);
        values = values && may_other_value(heap, absorbing, rep);
        violation = violation || may_violation(rep);
        present = present || rep.is_top();
        k += 1;
    }
    junction_boolean(heap, g, hit, absorbing, host)?;
    junction_boolean(heap, g, every && values, !absorbing, host)?;
    if every && violation {
        let parts = Parts::try_empty(host)?;
        let rep = if present {
            Rep::Top(parts)
        } else {
            Rep::Plain(true, parts)
        };
        g.try_join_rep(&rep, host)?;
    }
    Ok(())
}

fn junction_boolean<M: OperandBuffer + IndexBuffer>(
    heap: &mut Heap,
    g: &mut Gathered,
    possible: bool,
    value: bool,
    host: &mut M,
) -> Result<(), Stop> {
    if possible {
        let b = host.boolean(heap, value)?;
        g.try_join_rep(&Rep::Single(b), host)?;
    }
    Ok(())
}

/// A set may be a value that is not the boolean `b`.
fn may_other_value(heap: &Heap, b: bool, rep: &Rep) -> bool {
    match rep {
        Rep::Top(_) => true,
        Rep::Single(r) => !is_bool(heap, *r, b),
        Rep::Plain(_, p) => !p.is_empty(),
    }
}

/// A value is the boolean `b`.
fn is_bool(heap: &Heap, v: usize, b: bool) -> bool {
    match &heap.cells[v] {
        Cell::Bool(x) => *x == b,
        _ => false,
    }
}

pub(super) type Found = Option<(Rep, Option<Place>)>;

/// Only a false outcome reaches the next condition. A violation ends that path.
fn find_conditions<M: IndexBuffer + Slot<Rep>>(
    heap: &Heap,
    look: Look,
    ps: &[Place],
    host: &mut M,
) -> Result<Vec<Rep>, Halt> {
    let mut reps = Vec::new();
    let mut go = true;
    loop {
        if !go || reps.len() >= ps.len() {
            return Ok(reps);
        }
        let rep = rep_copy(look, ps[reps.len()], host)?;
        go = may_bool(heap, false, &rep);
        allocated(host.store(&mut reps, rep))?;
    }
}

/// Force candidates in order, preserving positions for predicates that cannot be true.
fn find_candidates<M: IndexBuffer + Slot<bool> + Slot<Found>>(
    heap: &Heap,
    look: Look,
    ts: &[usize],
    reps: &[Rep],
    host: &mut M,
) -> Result<(Vec<bool>, Vec<Found>), Halt> {
    let mut forced = Vec::new();
    let mut found = Vec::new();
    loop {
        let k = found.len();
        if k >= reps.len() {
            return Ok((forced, found));
        }
        if may_bool(heap, true, &reps[k]) {
            let out = try_forced_of(heap, look, ts[k], host)?;
            allocated(host.store(&mut forced, out.is_some()))?;
            allocated(host.store(&mut found, out))?;
        } else {
            allocated(host.store(&mut forced, false))?;
            allocated(host.store(&mut found, None))?;
        }
    }
}

/// Merge the completed prefix without touching a later predicate.
fn find_results<M: IndexBuffer + Slot<Place>>(
    heap: &Heap,
    ps: &[Place],
    reps: &[Rep],
    matches: (&[bool], &[Found]),
    m: usize,
    g: &mut Gathered,
    host: &mut M,
) -> Result<(), Halt> {
    let (forced, found) = matches;
    let mut k = 0;
    loop {
        if k >= m {
            return Ok(());
        }
        allocated(g.try_read(ps[k], host))?;
        if found_at(heap, reps, forced, m, k) {
            match &found[k] {
                Some((r, e)) => {
                    allocated(g.try_join_rep(r, host))?;
                    if let Some(e) = e {
                        allocated(g.try_read(*e, host))?;
                    }
                }
                None => panic!("BUG: an element that may be found may be forced"),
            }
        }
        if may_violation(&reps[k]) {
            let violation = allocated(violation_rep(reps[k].is_top(), host))?;
            allocated(g.try_join_rep(&violation, host))?;
        }
        k += 1;
    }
}

/// `find` over one list (`Finds`) and `AStep.found`: the conditions read while every earlier one
/// may be `false` and the run completes (`find_reads`); an element that may be found (`found_at`)
/// gives every outcome it may have, read on its own; a condition that may be a violation gives it;
/// a list whose conditions may all be `false` gives the violation that nothing matches.
pub(super) fn try_find<
    M: FindBuffer + IndexBuffer + Slot<Place> + Slot<Rep> + Slot<bool> + Slot<Found>,
>(
    heap: &mut Heap,
    at: At,
    v: usize,
    cond: usize,
    g: &mut Gathered,
    host: &mut M,
) -> Result<(), Halt> {
    let (ts, ps) = allocated(try_element_places(heap, at.place, v, cond, host))?;
    let n = ps.len();
    let reps = find_conditions(heap, at.look, &ps, host)?;
    let (forced, found) = find_candidates(heap, at.look, &ts, &reps, host)?;
    let m = find_reads(heap, &reps, &forced);
    if n > 0 && m == 0 {
        return Ok(());
    }
    allocated(g.try_read(at.rho, host))?;
    find_results(heap, &ps, &reps, (&forced, &found), m, g, host)?;
    let none_matches = m == n && (n == 0 || may_bool(heap, false, &reps[n - 1]));
    if none_matches {
        let o = allocated(host.no_match(at.ctx, heap, at.place.frame))?;
        let r = allocated(Rep::try_of_outcome(heap, o, host))?;
        allocated(g.try_join_rep(&r, host))?;
    }
    Ok(())
}

/// What forcing the thunk of an element may give, and the place it reads (none for a ready
/// thunk); none when its place has no outcome.
fn try_forced_of<M: IndexBuffer>(
    heap: &Heap,
    look: Look,
    t: usize,
    host: &mut M,
) -> Result<Option<(Rep, Option<Place>)>, Halt> {
    match thunk_read(heap, t) {
        Ok(x) => {
            let r = allocated(Rep::try_of_outcome(heap, Outcome::Val(x), host))?;
            Ok(Some((r, None)))
        }
        Err(e) => {
            let r = rep_of(look, e)?;
            if r.is_empty() {
                Ok(None)
            } else {
                Ok(Some((allocated(r.try_copy(host))?, Some(e))))
            }
        }
    }
}

/// `first` and `last` (`Step.first`, `last`, `*Empty`, `*None`) and `AStep.head`, `tail`: the step
/// by the search, and the first or last element of each list read on its own (every outcome its
/// place may have). Over a `Top` list the search gives `Top` and reads the list.
pub(super) fn try_end<M: super::SearchBuffer + super::SearchStep + RowBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    look: Look,
    place: Place,
    l: usize,
    more: &mut Vec<Place>,
    host: &mut M,
) -> Result<AResult, Halt> {
    let rho = Place {
        frame: place.frame,
        expr: l,
    };
    let rep = rep_of(look, rho)?;
    let first = matches!(&ctx.program.exprs.nodes[place.expr], Node::First(_));
    let lists = rep.lists();
    let mut g = super::try_search(heap, look, place, Mode::Pass, &[], more, host)?;
    let at = At {
        ctx,
        look,
        place,
        rho,
    };
    ends_of(heap, at, lists, first, &mut g, host)?;
    Ok(g.into_result())
}

/// The first or last element of each list.
fn ends_of<M: RowBuffer + IndexBuffer + Slot<Place>>(
    heap: &mut Heap,
    at: At,
    lists: &[usize],
    first: bool,
    g: &mut Gathered,
    host: &mut M,
) -> Result<(), Halt> {
    let mut i = 0;
    while i < lists.len() {
        room(heap.cells.len())?;
        room(g.reads.len())?;
        end_of(heap, at, lists[i], first, g, host)?;
        i += 1;
    }
    Ok(())
}

/// The first or last element of the list `v`, when it has one.
fn end_of<M: RowBuffer + IndexBuffer + Slot<Place>>(
    heap: &mut Heap,
    at: At,
    v: usize,
    first: bool,
    g: &mut Gathered,
    host: &mut M,
) -> Result<(), Halt> {
    let n = length(heap, v);
    if n == 0 {
        return Ok(());
    }
    let t = allocated(try_element(heap, v, if first { 0 } else { n - 1 }, host))?;
    if let Some((r, e)) = try_forced_of(heap, at.look, t, host)? {
        allocated(g.try_join_rep(&r, host))?;
        allocated(g.try_read(at.rho, host))?;
        if let Some(e) = e {
            allocated(g.try_read(e, host))?;
        }
    }
    Ok(())
}

/// What `unique` and `index` read of their list, element by element.
struct KeyRun {
    /// The places read: that of each element, and of each key part of an instance it may be.
    reads: Vec<Place>,
    /// A place read is `Top`.
    any_top: bool,
    /// Every element may be a violation, or an instance whose key places all have an outcome.
    every: bool,
}

/// `unique` and `index` (`Step.unique`, `index`, `*None`, `AStep.keys`). No run when an element can
/// not be keyed. `Top` when a place read is `Top`: the list alone, or else the list, its elements and
/// their keys. Else every place read has one outcome, so `AStep.keys`, which reads each element and
/// each key place on its own, gives what the concrete rule gives, with those outcomes in its memo.
pub(super) fn try_keyed<
    M: super::SearchBuffer + super::SearchStep + RowBuffer + FrameBuffer + Slot<Rep> + Slot<Entry>,
>(
    heap: &mut Heap,
    look: Look,
    place: Place,
    l: usize,
    more: &mut Vec<Place>,
    host: &mut M,
) -> Result<AResult, Halt> {
    let rho = Place {
        frame: place.frame,
        expr: l,
    };
    let rep = rep_of(look, rho)?;
    let mut run = KeyRun {
        reads: Vec::new(),
        any_top: rep.is_top(),
        every: true,
    };
    match keys_of_lists(heap, look, rep.lists(), &mut run, host) {
        Ok(()) => (),
        Err(Halt::Stop(reason)) => return Err(Halt::Stop(reason)),
        Err(Halt::Need(first)) => {
            let lists = rep.lists();
            if lists.len() == 1 {
                request_row_keys(heap, look, lists[0], first, more, host)?;
            }
            return Err(Halt::Need(first));
        }
    }
    step_room(run.reads.len())?;
    if !run.every {
        return Ok(allocated(Gathered::try_new(host))?.into_result());
    }
    if run.any_top {
        return top_reading(rho, &run.reads, host);
    }
    let reads = allocated(try_distinct(&run.reads, host))?;
    let fixed = first_outcomes(heap, look, &reads, host)?;
    Ok(super::try_search(heap, look, place, Mode::Pass, &fixed, more, host)?.into_result())
}

/// `Top`, reading a list and the places `ps`.
fn top_reading<M: IndexBuffer + Slot<Place>>(
    list: Place,
    ps: &[Place],
    host: &mut M,
) -> Result<AResult, Halt> {
    let mut g = allocated(Gathered::try_new(host))?;
    let rep = allocated(violation_rep(true, host))?;
    allocated(g.try_join_rep(&rep, host))?;
    allocated(g.try_read(list, host))?;
    allocated(try_read_places(&mut g, ps, host))?;
    Ok(g.into_result())
}

pub(super) fn try_read_places<M: IndexBuffer + Slot<Place>>(
    g: &mut Gathered,
    ps: &[Place],
    host: &mut M,
) -> Result<(), Stop> {
    let mut i = 0;
    loop {
        if i >= ps.len() {
            return Ok(());
        }
        g.try_read(ps[i], host)?;
        i += 1;
    }
}

/// The entries of places whose sets were given and are not empty, each with the first witness of its
/// set: the one witness of a place with one outcome.
fn first_outcomes<M: super::WitnessBuffer + Slot<Entry>>(
    heap: &mut Heap,
    look: Look,
    ps: &[Place],
    host: &mut M,
) -> Result<Vec<Entry>, Halt> {
    let mut entries = Vec::new();
    let mut i = 0;
    while i < ps.len() {
        room(heap.cells.len())?;
        let ws = allocated(try_witnesses(
            look.ctx,
            heap,
            ps[i],
            given(look, ps[i]),
            Mode::Pass,
            host,
        ))?;
        let first = Entry {
            place: ps[i],
            outcome: ws[0],
        };
        allocated(host.store(&mut entries, first))?;
        i += 1;
    }
    Ok(entries)
}

/// Collect missing keys of ready rows in order. A pending element can
/// change which instances are possible, so leave it to the ordinary walk.
fn request_row_keys<M: FrameBuffer + IndexBuffer + Slot<Place>>(
    heap: &mut Heap,
    look: Look,
    v: usize,
    first: Place,
    more: &mut Vec<Place>,
    host: &mut M,
) -> Result<(), Halt> {
    let span = match heap.cells[v] {
        Cell::List(span) => span,
        _ => return Ok(()),
    };
    let mut keys = allocated(Gathered::try_new(host))?;
    allocated(keys.try_read(first, host))?;
    // A suspension can enqueue one additional place per list element.
    // Remaining keys are discovered when the ordinary walk resumes.
    let mut remaining = span.len;
    let mut i = 0;
    while i < span.len {
        let thunk = heap.ids_of(span)[i];
        let value = match thunk_read(heap, thunk) {
            Ok(x) => x,
            Err(_) => break,
        };
        let instance = match instance_of_value(heap, value) {
            Some(x) => x,
            None => break,
        };
        let places = key_places(look.ctx, heap, instance, host)?;
        if places.len() > remaining {
            break;
        }
        remaining -= places.len();
        allocated(try_read_places(&mut keys, &places, host))?;
        i += 1;
    }
    super::try_need_all(look.reps, &keys.reads, more, host)
}

/// The elements and the keys of each list.
fn keys_of_lists<M: RowBuffer + FrameBuffer + IndexBuffer + Slot<Place> + Slot<Rep>>(
    heap: &mut Heap,
    look: Look,
    lists: &[usize],
    run: &mut KeyRun,
    host: &mut M,
) -> Result<(), Halt> {
    let mut i = 0;
    while i < lists.len() {
        keys_of_list(heap, look, lists[i], run, host)?;
        i += 1;
    }
    Ok(())
}

/// The elements of a list and their keys, up to the first element that can not be keyed.
fn keys_of_list<M: RowBuffer + FrameBuffer + IndexBuffer + Slot<Place> + Slot<Rep>>(
    heap: &mut Heap,
    look: Look,
    v: usize,
    run: &mut KeyRun,
    host: &mut M,
) -> Result<(), Halt> {
    let n = length(heap, v);
    let mut k = 0;
    while run.every && k < n {
        element_keys(heap, look, v, k, run, host)?;
        k += 1;
    }
    Ok(())
}

/// The element `k` of the list `v` of `unique` or `index`: the instances it may be (a ready thunk
/// its value, a pending one every instance its place may have), each with its key places when all
/// have an outcome.
fn element_keys<M: RowBuffer + FrameBuffer + IndexBuffer + Slot<Place> + Slot<Rep>>(
    heap: &mut Heap,
    look: Look,
    v: usize,
    k: usize,
    run: &mut KeyRun,
    host: &mut M,
) -> Result<(), Halt> {
    let t = allocated(try_element(heap, v, k, host))?;
    room(run.reads.len())?;
    match thunk_read(heap, t) {
        Ok(x) => instance_candidates(heap, look, &[x], false, run, host),
        Err(p) => {
            let r = rep_of(look, p)?;
            allocated(host.store(&mut run.reads, p))?;
            run.any_top = run.any_top || r.is_top();
            let keyed = may_violation(r);
            instance_candidates(heap, look, r.instances(), keyed, run, host)
        }
    }
}

/// A pending element may yield several instances. Read every candidate in order,
/// even if an earlier one already has a usable key.
fn instance_candidates<M: FrameBuffer + IndexBuffer + Slot<Place> + Slot<Rep>>(
    heap: &mut Heap,
    look: Look,
    insts: &[usize],
    mut keyed: bool,
    run: &mut KeyRun,
    host: &mut M,
) -> Result<(), Halt> {
    let mut j = 0;
    while j < insts.len() {
        let all = instance_keys(heap, look, insts[j], run, host)?;
        keyed = keyed || all;
        j += 1;
    }
    run.every = run.every && keyed;
    Ok(())
}

/// Whether the value `x` of an element is an instance whose key places all have an outcome; then
/// they are read.
fn instance_keys<M: FrameBuffer + IndexBuffer + Slot<Place> + Slot<Rep>>(
    heap: &mut Heap,
    look: Look,
    x: usize,
    run: &mut KeyRun,
    host: &mut M,
) -> Result<bool, Halt> {
    let instance = match instance_of_value(heap, x) {
        Some(i) => i,
        None => return Ok(false),
    };
    let keys = key_places(look.ctx, heap, instance, host)?;
    room(keys.len())?;
    room(run.reads.len())?;
    let reps = reps_in_order(look, &keys, host)?;
    let mut all = true;
    let mut top = false;
    let mut m = 0;
    while m < reps.len() {
        all = all && !reps[m].is_empty();
        top = top || reps[m].is_top();
        m += 1;
    }
    if all {
        run.any_top = run.any_top || top;
        let mut m = 0;
        while m < keys.len() {
            allocated(host.store(&mut run.reads, keys[m]))?;
            m += 1;
        }
    }
    Ok(all)
}

/// The places of the key of an instance, in order.
fn key_places<M: FrameBuffer + Slot<Place>>(
    ctx: Ctx,
    heap: &mut Heap,
    instance: usize,
    host: &mut M,
) -> Result<Vec<Place>, Halt> {
    let len = key_len(ctx, heap, instance);
    let mut keys = Vec::new();
    let mut m = 0;
    while m < len {
        room(heap.cells.len())?;
        let key = allocated(try_key_place(ctx, heap, instance, m, host))?;
        allocated(host.store(&mut keys, key))?;
        m += 1;
    }
    Ok(keys)
}

/// The keyed table already owns the value cell for every row instance.
/// Matching only needs a shared view of the heap, including the row's key.
fn matching_rows<M: IndexBuffer + TableBuffer<u32>>(
    heap: &Heap,
    keys: &[usize],
    places: &[Rep],
    rows: Span,
    values: Span,
    matches: &mut IdSet,
    host: &mut M,
) -> Result<(), Stop> {
    let mut r = 0;
    loop {
        if r >= rows.len {
            return Ok(());
        }
        let row = heap.rows_of(rows)[r];
        let parts = &heap.ids_of(values)[row.key_start..row.key_start + row.key_len];
        if lookup_row(heap, places, keys, parts, host)? {
            let id = heap
                .find(Draft::Inst(row.instance))
                .expect("BUG: a keyed row has an instance value");
            matches.try_insert(id, host)?;
        }
        r += 1;
    }
}

pub(super) fn lookup_candidates<M: IndexBuffer + TableBuffer<u32>>(
    heap: &Heap,
    keys: &[usize],
    places: &[Rep],
    tables: &[usize],
    host: &mut M,
) -> Result<Rep, Stop> {
    let mut insts = IdSet::try_new(host)?;
    let mut i = 0;
    loop {
        if i >= tables.len() {
            return Ok(Rep::Top(Parts {
                lists: IdSet::try_new(host)?,
                insts,
                other: IdSet::try_new(host)?,
            }));
        }
        storage::room(heap.cells.len())?;
        let (rows, values) = match &heap.cells[tables[i]] {
            Cell::Keyed(r, v) => (*r, *v),
            _ => panic!("BUG: no rule applies: the table of a lookup is a table with keys"),
        };
        matching_rows(heap, keys, places, rows, values, &mut insts, host)?;
        i += 1;
    }
}

/// The first place for each expression and the position of every operand
/// in that ordered set. Repeated operands must use the same scalar.
pub(super) fn lookup_keys<M: Slot<Place> + Slot<usize>>(
    frame: usize,
    ks: &[usize],
    host: &mut M,
) -> Result<(Vec<Place>, Vec<usize>), Stop> {
    let mut distinct: Vec<Place> = Vec::new();
    let mut keys: Vec<usize> = Vec::new();
    let mut i = 0;
    loop {
        if i >= ks.len() {
            return Ok((distinct, keys));
        }
        let mut d = 0;
        while d < distinct.len() && distinct[d].expr != ks[i] {
            d += 1;
        }
        if d == distinct.len() {
            host.store(&mut distinct, Place { frame, expr: ks[i] })?;
        }
        host.store(&mut keys, d)?;
        i += 1;
    }
}

fn lookup_flags(key_reps: &[Rep]) -> (bool, bool) {
    let mut any_empty = false;
    let mut any_top = false;
    let mut d = 0;
    while d < key_reps.len() {
        any_empty = any_empty || key_reps[d].is_empty();
        any_top = any_top || key_reps[d].is_top();
        d += 1;
    }
    (any_empty, any_top)
}

/// `lookup` (`Step.lookup`): the table and the keys, all read (`strict`). Over a `Top` table,
/// `Top` (`FamilyUnobserved.lookup`: what it gives of the table is `MayOut.pick`). Over a concrete
/// table with a `Top` key place, `Top` and the instance of every row that one scalar per distinct
/// key place may match (`lookup_row`, L.5). Else the search, whose places
/// are not `Top`.
pub(super) fn try_lookup<
    M: super::SearchBuffer + super::SearchStep + Slot<Rep> + TableBuffer<u32>,
>(
    ctx: Ctx,
    heap: &mut Heap,
    look: Look,
    place: Place,
    more: &mut Vec<Place>,
    host: &mut M,
) -> Result<AResult, Halt> {
    match lookup_decision(ctx, heap, look, place, host)? {
        Some(answer) => Ok(answer),
        None => {
            Ok(super::try_search(heap, look, place, Mode::Pass, &[], more, host)?.into_result())
        }
    }
}

pub(in super::super) fn allocated<T>(result: Result<T, Stop>) -> Result<T, Halt> {
    match result {
        Ok(value) => Ok(value),
        Err(reason) => Err(Halt::Stop(reason)),
    }
}

/// A concrete table with concrete keys needs the ordinary search.
/// Every other outcome, including an empty operand, is decided here.
pub(super) fn lookup_decision<M: IndexBuffer + Slot<Place> + Slot<Rep> + TableBuffer<u32>>(
    ctx: Ctx,
    heap: &Heap,
    look: Look,
    place: Place,
    host: &mut M,
) -> Result<Option<AResult>, Halt> {
    let (t, ks) = match &ctx.program.exprs.nodes[place.expr] {
        Node::Lookup(t, ks) => (*t, ks),
        _ => panic!("BUG: a lookup is at the place of a lookup"),
    };
    let tau = Place {
        frame: place.frame,
        expr: t,
    };
    let table = rep_of(look, tau)?;
    if table.is_empty() {
        let empty = allocated(Gathered::try_new(host))?;
        return Ok(Some(empty.into_result()));
    }
    let (distinct, keys) = allocated(lookup_keys(place.frame, ks, host))?;
    let key_reps = reps_in_order(look, &distinct, host)?;
    let (any_empty, any_top) = lookup_flags(&key_reps);
    if !table.is_top() && !any_top {
        return Ok(None);
    }
    let mut g = allocated(Gathered::try_new(host))?;
    if any_empty {
        return Ok(Some(g.into_result()));
    }
    allocated(g.try_read(tau, host))?;
    allocated(try_read_places(&mut g, &distinct, host))?;
    let tables = table.lists();
    let rep = allocated(lookup_candidates(heap, &keys, &key_reps, tables, host))?;
    Ok(Some(AResult {
        rep,
        reads: g.reads,
    }))
}
