//! The list operators of the abstract step (design L.2 to L.5, revision 3).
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

use super::{need_in_order, search, AResult, Gathered, Look, Mode};
use crate::eval::cells::{element, instance_of_value, list_len, value_bool, value_inst};
use crate::eval::context::Ctx;
use crate::eval::heap::{Cell, Heap, Requirement};
use crate::eval::keyed::{key_len, key_place, keyed_out};
use crate::eval::outcome::{Entry, Outcome, Place};
use crate::eval::outcomes::raise;
use crate::eval::query::decide::{
    find_reads, found_at, junction_reads, lookup_row, may_bool, may_not, may_violation,
};
use crate::eval::query::table::{DepthTable, Parts, Rep};
use crate::eval::reads::element_place;
use crate::ir::program::Node;

/// A list operator at its place, with the place of its list.
#[derive(Clone, Copy)]
struct At<'c, 'r> {
    ctx: Ctx<'c>,
    look: Look<'c, 'r>,
    place: Place,
    rho: Place,
}

/// The set of outcomes of a place that the caller gave, or the place, needed.
fn rep_of<'r>(look: Look<'_, 'r>, p: Place) -> Result<&'r Rep, Place> {
    match look.reps.rep(p) {
        Some(rep) => Ok(rep),
        None => Err(p),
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
fn rep_copy(look: Look, p: Place) -> Result<Rep, Place> {
    match look.reps.rep(p) {
        Some(rep) => Ok(rep.copy()),
        None => Err(p),
    }
}

/// Copies of the sets of outcomes of places read in order, up to and with the first empty one
/// (no run reads past it); or the first place before it whose set was not given, needed.
fn reps_in_order(look: Look, ps: &[Place]) -> Result<Vec<Rep>, Place> {
    let mut out: Vec<Rep> = Vec::new();
    let mut empty = false;
    let mut k = 0;
    while !empty && k < ps.len() {
        let rep = rep_copy(look, ps[k])?;
        empty = rep.is_empty();
        out.push(rep);
        k += 1;
    }
    Ok(out)
}

/// What forcing a thunk reads: the value of a ready thunk, or the place of a pending one.
fn thunk_read(heap: &Heap, thunk: usize) -> Result<usize, Place> {
    match &heap.cells[thunk] {
        Cell::Ready(v) => Ok(*v),
        Cell::Pending(expr, frame) => Err(Place {
            frame: *frame,
            expr: *expr,
        }),
        _ => panic!("BUG: a thunk id is a ready or a pending thunk"),
    }
}

/// The lists of a set that is not `Top`.
fn lists_of(rep: &Rep) -> Vec<usize> {
    match rep {
        Rep::Plain(_, p) => p.lists.items.to_vec(),
        _ => Vec::new(),
    }
}

/// A final violation, as a set.
fn final_rep() -> Rep {
    Rep::Plain(true, Parts::empty())
}

/// `Top` with no instance and no other value: a run that passes a `present` source on, or gives a
/// list or a rigid value.
fn top_rep() -> Rep {
    Rep::Top(Parts::empty())
}

/// The violations a run gives from a set that may be one: `Top` for `Top`, else final.
fn violation_rep(rep: &Rep) -> Rep {
    if rep.is_top() {
        top_rep()
    } else {
        final_rep()
    }
}

/// The length of the list of a list operator.
fn length(heap: &Heap, list: usize) -> usize {
    match list_len(heap, list) {
        Some(n) => n,
        None => panic!("BUG: the list of a list operator is a list or a table"),
    }
}

/// The places of an expression in the frames of the elements of a list, in order (Lean
/// `elementPlaces`), with the thunks of the elements.
fn element_places(
    heap: &mut Heap,
    place: Place,
    list: usize,
    expr: usize,
) -> (Vec<usize>, Vec<Place>) {
    let n = length(heap, list);
    let mut ts = Vec::new();
    let mut ps = Vec::new();
    let mut k = 0;
    while k < n {
        let t = element(heap, list, k);
        ts.push(t);
        ps.push(element_place(heap, place.expr, place.frame, t, k + 1, expr));
        k += 1;
    }
    (ts, ps)
}

/// The list operators with a body: no rule over a `Top` list (`hc`); `map` by the search; over a
/// list that may be a violation, that violation (`*None`); over each list, the rule of the operator.
pub(super) fn body_operator(
    ctx: Ctx,
    heap: &mut Heap,
    depths: &mut DepthTable,
    look: Look,
    place: Place,
    l: usize,
    more: &mut Vec<Place>,
) -> Result<AResult, Place> {
    let rho = Place {
        frame: place.frame,
        expr: l,
    };
    let rep = rep_of(look, rho)?;
    let mut g = Gathered::new();
    if rep.is_top() {
        return Ok(g.into_result());
    }
    if let Node::Map(_, _) = &ctx.program.exprs.nodes[place.expr] {
        return Ok(search(heap, depths, look, place, Mode::Pass, &[], more)?.into_result());
    }
    if may_violation(rep) {
        g.join_rep(&final_rep());
        g.read(rho);
    }
    let at = At {
        ctx,
        look,
        place,
        rho,
    };
    let lists = lists_of(rep);
    let mut need = None;
    let mut i = 0;
    while need.is_none() && i < lists.len() {
        if let Err(q) = over_list(heap, depths, at, lists[i], &mut g, more) {
            need = Some(q);
        }
        i += 1;
    }
    match need {
        Some(q) => Err(q),
        None => Ok(g.into_result()),
    }
}

/// The rule of a list operator with a body (not `map`) over one list; `more` as in
/// `abstract_step`.
fn over_list(
    heap: &mut Heap,
    depths: &mut DepthTable,
    at: At,
    v: usize,
    g: &mut Gathered,
    more: &mut Vec<Place>,
) -> Result<(), Place> {
    match &at.ctx.program.exprs.nodes[at.place.expr] {
        Node::Filter(_, e) | Node::Sort(_, e, _) | Node::Sum(_, e, _) | Node::Product(_, e) => {
            elementwise(heap, depths, at, v, *e, g, more)
        }
        Node::Any(_, e) => {
            let (_, ps) = element_places(heap, at.place, v, *e);
            junction(heap, at.look, Some(at.rho), &ps, true, g)
        }
        Node::All(_, e) => {
            let (_, ps) = element_places(heap, at.place, v, *e);
            junction(heap, at.look, Some(at.rho), &ps, false, g)
        }
        Node::Find(_, e) => find(heap, at, v, *e, g),
        _ => panic!("BUG: a list operator with a body"),
    }
}

/// `filter`, `sort`, `sum` and `product` over one list (`strict` over every element): `Top` when
/// an element place is `Top`; else a final violation when one may be one, and the values of the
/// concrete `step` over the values of the elements. The list and every element place are read
/// when the step gives an outcome within the depth limit (a run reads only when it completes), as
/// `strict_fold` does. The element places are read in order, so an empty set gives nothing and the
/// places after it are not read (`need_in_order`).
fn elementwise(
    heap: &mut Heap,
    depths: &mut DepthTable,
    at: At,
    v: usize,
    expr: usize,
    g: &mut Gathered,
    more: &mut Vec<Place>,
) -> Result<(), Place> {
    let (_, ps) = element_places(heap, at.place, v, expr);
    if !need_in_order(at.look.reps, &ps, more)? {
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
        g.join_rep(&top_rep());
        gives = true;
    } else {
        if any_final {
            g.join_rep(&final_rep());
            gives = true;
        }
        if all_values {
            let fixed = [Entry {
                place: at.rho,
                outcome: Outcome::Val(v),
            }];
            match search(
                heap,
                depths,
                at.look,
                at.place,
                Mode::Values,
                &fixed,
                &mut Vec::new(),
            ) {
                Err(p) => panic!(
                    "BUG: a list operator over a list reads only its list and its element places, \
                     not ({}, {})",
                    p.frame, p.expr
                ),
                Ok(values) => {
                    if values.any {
                        g.join_rep(&values.rep);
                        gives = true;
                    }
                }
            }
        }
    }
    if gives {
        g.read(at.rho);
        let mut k = 0;
        while k < ps.len() {
            g.read(ps[k]);
            k += 1;
        }
    }
    Ok(())
}

/// A junction (`GetJunction`, `junction`), absorbing `true` (`or`, `any`) or `false` (`and`,
/// `all`), over distinct places `ps` in order: the operands of `and` and `or` (their first
/// occurrences, `abstract_step`), or the conditions of the elements of one list of `any` and `all`
/// after that list, `list`, read first. A left-to-right scan (design B.2): the places read while
/// every earlier one may be another outcome and the run completes (`junction_reads`); the
/// absorbing boolean when one read may be it; after every place, each another outcome, the other
/// boolean when each may be a value, and a violation when one may be one. `Err(q)` for the first
/// place `q` a run may reach that has no set given: no run reads a place after it.
pub(super) fn junction(
    heap: &mut Heap,
    look: Look,
    list: Option<Place>,
    ps: &[Place],
    absorbing: bool,
    g: &mut Gathered,
) -> Result<(), Place> {
    let n = ps.len();
    // the places a run may reach: each while every earlier one may be another outcome
    let mut reps: Vec<Rep> = Vec::new();
    let mut go = true;
    while go && reps.len() < n {
        let r = rep_of(look, ps[reps.len()])?;
        go = may_not(heap, absorbing, r);
        reps.push(r.copy());
    }
    let m = junction_reads(heap, absorbing, &reps);
    if n > 0 && m == 0 {
        return Ok(());
    }
    if let Some(rho) = list {
        g.read(rho);
    }
    let mut k = 0;
    while k < m {
        g.read(ps[k]);
        if may_bool(heap, absorbing, &reps[k]) {
            let b = value_bool(heap, absorbing);
            g.join_rep(&Rep::Single(b));
        }
        k += 1;
    }
    let mut every = m == n;
    let mut values = true;
    let mut violation: Option<Rep> = None;
    let mut k = 0;
    while every && k < n {
        every = may_not(heap, absorbing, &reps[k]);
        values = values && may_other_value(heap, absorbing, &reps[k]);
        if may_violation(&reps[k]) {
            let r = violation_rep(&reps[k]);
            violation = Some(match violation {
                None => r,
                Some(s) => Rep::join(&s, &r),
            });
        }
        k += 1;
    }
    if every {
        if values {
            let b = value_bool(heap, !absorbing);
            g.join_rep(&Rep::Single(b));
        }
        if let Some(r) = violation {
            g.join_rep(&r);
        }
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

/// `find` over one list (`Finds`) and `AStep.found`: the conditions read while every earlier one
/// may be `false` and the run completes (`find_reads`); an element that may be found (`found_at`)
/// gives every outcome it may have, read on its own; a condition that may be a violation gives it;
/// a list whose conditions may all be `false` gives the violation that nothing matches.
fn find(heap: &mut Heap, at: At, v: usize, cond: usize, g: &mut Gathered) -> Result<(), Place> {
    let (ts, ps) = element_places(heap, at.place, v, cond);
    let n = ps.len();
    // the conditions a run may reach: each while every earlier one may be `false`
    let mut reps: Vec<Rep> = Vec::new();
    let mut need = None;
    let mut go = true;
    while need.is_none() && go && reps.len() < n {
        match rep_of(at.look, ps[reps.len()]) {
            Ok(r) => {
                go = may_bool(heap, false, r);
                reps.push(r.copy());
            }
            Err(q) => need = Some(q),
        }
    }
    if let Some(q) = need {
        return Err(q);
    }
    // each element whose condition may be `true`: what forcing it may give, and the place it reads
    let mut forced = Vec::new();
    let mut found: Vec<Option<(Rep, Option<Place>)>> = Vec::new();
    let mut k = 0;
    while need.is_none() && k < reps.len() {
        if may_bool(heap, true, &reps[k]) {
            match forced_of(heap, at.look, ts[k]) {
                Ok(out) => {
                    forced.push(out.is_some());
                    found.push(out);
                }
                Err(q) => need = Some(q),
            }
        } else {
            forced.push(false);
            found.push(None);
        }
        k += 1;
    }
    if let Some(q) = need {
        return Err(q);
    }
    let m = find_reads(heap, &reps, &forced);
    if n > 0 && m == 0 {
        return Ok(());
    }
    g.read(at.rho);
    let mut k = 0;
    while k < m {
        g.read(ps[k]);
        if found_at(heap, &reps, &forced, k) {
            match &found[k] {
                Some((r, e)) => {
                    g.join_rep(r);
                    if let Some(e) = e {
                        g.read(*e);
                    }
                }
                None => panic!("BUG: an element that may be found may be forced"),
            }
        }
        if may_violation(&reps[k]) {
            g.join_rep(&violation_rep(&reps[k]));
        }
        k += 1;
    }
    let none_matches = m == n && (n == 0 || may_bool(heap, false, &reps[n - 1]));
    if none_matches {
        let o = raise(at.ctx, heap, at.place.frame, Requirement::Match(Vec::new()));
        let r = Rep::of_outcome(heap, o);
        g.join_rep(&r);
    }
    Ok(())
}

/// What forcing the thunk of an element may give, and the place it reads (none for a ready
/// thunk); none when its place has no outcome.
fn forced_of(heap: &mut Heap, look: Look, t: usize) -> Result<Option<(Rep, Option<Place>)>, Place> {
    match thunk_read(heap, t) {
        Ok(x) => Ok(Some((Rep::of_outcome(heap, Outcome::Val(x)), None))),
        Err(e) => {
            let r = rep_of(look, e)?;
            if r.is_empty() {
                Ok(None)
            } else {
                Ok(Some((r.copy(), Some(e))))
            }
        }
    }
}

/// `first` and `last` (`Step.first`, `last`, `*Empty`, `*None`) and `AStep.head`, `tail`: the step
/// by the search, and the first or last element of each list read on its own (every outcome its
/// place may have). Over a `Top` list the search gives `Top` and reads the list.
pub(super) fn end(
    ctx: Ctx,
    heap: &mut Heap,
    depths: &mut DepthTable,
    look: Look,
    place: Place,
    l: usize,
    more: &mut Vec<Place>,
) -> Result<AResult, Place> {
    let rho = Place {
        frame: place.frame,
        expr: l,
    };
    let rep = rep_of(look, rho)?;
    let first = matches!(&ctx.program.exprs.nodes[place.expr], Node::First(_));
    let lists = lists_of(rep);
    let mut g = search(heap, depths, look, place, Mode::Pass, &[], more)?;
    let mut need = None;
    let mut i = 0;
    while need.is_none() && i < lists.len() {
        let n = length(heap, lists[i]);
        if n > 0 {
            let t = element(heap, lists[i], if first { 0 } else { n - 1 });
            match forced_of(heap, look, t) {
                Ok(Some((r, e))) => {
                    g.join_rep(&r);
                    g.read(rho);
                    if let Some(e) = e {
                        g.read(e);
                    }
                }
                Ok(None) => {}
                Err(q) => need = Some(q),
            }
        }
        i += 1;
    }
    match need {
        Some(q) => Err(q),
        None => Ok(g.into_result()),
    }
}

/// An instance that an element of `unique` or `index` may be, with the places of its key, all of
/// which have an outcome.
struct Choice {
    inst: usize,
    keys: Vec<Place>,
    /// Every key place may be a value.
    values: bool,
}

/// `unique` and `index` (`Step.unique`, `index`, `*None`, `AStep.keys`). Over a `Top` list, `Top`;
/// over a list that may be a violation, that violation; both read the list. Every run of `Keys`,
/// which reads each place once, is a run of `KeysW`, which reads each element and each key place on
/// its own, so over each list the rule is `KeysW`'s with `strict`.
pub(super) fn keyed(
    ctx: Ctx,
    heap: &mut Heap,
    look: Look,
    place: Place,
    l: usize,
) -> Result<AResult, Place> {
    let rho = Place {
        frame: place.frame,
        expr: l,
    };
    let rep = rep_of(look, rho)?;
    let index = matches!(&ctx.program.exprs.nodes[place.expr], Node::Index(_));
    let mut g = Gathered::new();
    if may_violation(rep) {
        g.join_rep(&violation_rep(rep));
        g.read(rho);
    }
    let at = At {
        ctx,
        look,
        place,
        rho,
    };
    let lists = lists_of(rep);
    let mut need = None;
    let mut i = 0;
    while need.is_none() && i < lists.len() {
        if let Err(q) = keys_of_list(heap, at, lists[i], index, &mut g) {
            need = Some(q);
        }
        i += 1;
    }
    match need {
        Some(q) => Err(q),
        None => Ok(g.into_result()),
    }
}

/// `KeysW` and `strict` over one list: a run when every element may be an instance whose key places
/// all have an outcome, or a violation; `Top` when a run reads a `Top` place; else a final violation
/// when a run may read one, and the table of every choice of an instance per element and a value
/// per key place.
fn keys_of_list(
    heap: &mut Heap,
    at: At,
    v: usize,
    index: bool,
    g: &mut Gathered,
) -> Result<(), Place> {
    let n = length(heap, v);
    let mut run = KeyRun {
        reads: Vec::new(),
        any_top: false,
        any_violation: false,
        every: true,
        starts: Vec::new(),
        pool: Vec::new(),
    };
    let mut need = None;
    let mut k = 0;
    while need.is_none() && run.every && k < n {
        if let Err(q) = element_keys(heap, at, v, k, &mut run) {
            need = Some(q);
        }
        k += 1;
    }
    if let Some(q) = need {
        return Err(q);
    }
    run.starts.push(run.pool.len());
    if !run.every {
        return Ok(());
    }
    g.read(at.rho);
    let mut i = 0;
    while i < run.reads.len() {
        g.read(run.reads[i]);
        i += 1;
    }
    if run.any_top {
        g.join_rep(&top_rep());
        return Ok(());
    }
    if run.any_violation {
        g.join_rep(&final_rep());
    }
    // per element, the choices whose key places may all be values
    let mut spans: Vec<Vec<usize>> = Vec::new();
    let mut full = true;
    let mut k = 0;
    while full && k < n {
        let mut span = Vec::new();
        let mut j = run.starts[k];
        while j < run.starts[k + 1] {
            if run.pool[j].values {
                span.push(j);
            }
            j += 1;
        }
        if span.is_empty() {
            full = false;
        } else {
            spans.push(span);
        }
        k += 1;
    }
    if !full {
        return Ok(());
    }
    keyed_values(heap, at, &run.pool, &spans, index, g);
    Ok(())
}

/// What `KeysW` over one list gathers, element by element: the places read, whether a run reads a
/// `Top` place or may read a violation, whether every element has a choice or may be a violation,
/// and per element the start of its choices in the pool.
struct KeyRun {
    reads: Vec<Place>,
    any_top: bool,
    any_violation: bool,
    every: bool,
    starts: Vec<usize>,
    pool: Vec<Choice>,
}

/// The element `k` of the list `v` of `unique` or `index`: the instances it may be (a ready thunk
/// its value, a pending one every instance its place may have), each with its key places when all
/// have an outcome.
fn element_keys(
    heap: &mut Heap,
    at: At,
    v: usize,
    k: usize,
    run: &mut KeyRun,
) -> Result<(), Place> {
    let t = element(heap, v, k);
    let mut insts = Vec::new();
    let mut violation = false;
    match thunk_read(heap, t) {
        Ok(x) => insts.push(x),
        Err(p) => {
            let r = rep_of(at.look, p)?;
            run.reads.push(p);
            if may_violation(r) {
                violation = true;
                run.any_top = run.any_top || r.is_top();
            }
            if let Rep::Top(parts) | Rep::Plain(_, parts) = r {
                insts = parts.insts.items.to_vec();
            }
        }
    }
    run.starts.push(run.pool.len());
    let mut need = None;
    let mut j = 0;
    while need.is_none() && j < insts.len() {
        if let Err(q) = choice_of(heap, at, insts[j], run) {
            need = Some(q);
        }
        j += 1;
    }
    if let Some(q) = need {
        return Err(q);
    }
    run.any_violation = run.any_violation || violation;
    run.every = run.every && (violation || run.pool.len() > run.starts[k]);
    Ok(())
}

/// The choice of the instance value `x` of an element: its key places, kept when every one has an
/// outcome, with whether one is `Top`, may be a violation, and whether all may be values.
fn choice_of(heap: &mut Heap, at: At, x: usize, run: &mut KeyRun) -> Result<(), Place> {
    let instance = match instance_of_value(heap, x) {
        Some(i) => i,
        None => return Ok(()),
    };
    let len = key_len(at.ctx, heap, instance);
    let mut keys = Vec::new();
    let mut m = 0;
    while m < len {
        keys.push(key_place(at.ctx, heap, instance, m));
        m += 1;
    }
    let reps = reps_in_order(at.look, &keys)?;
    let mut complete = reps.len() == keys.len();
    let mut top = false;
    let mut fin = false;
    let mut values = true;
    let mut m = 0;
    while m < reps.len() {
        complete = complete && !reps[m].is_empty();
        top = top || reps[m].is_top();
        fin = fin || may_violation(&reps[m]);
        values = values && has_values(&reps[m]);
        m += 1;
    }
    if complete {
        run.any_top = run.any_top || top;
        run.any_violation = run.any_violation || fin;
        let mut m = 0;
        while m < keys.len() {
            run.reads.push(keys[m]);
            m += 1;
        }
        run.pool.push(Choice {
            inst: x,
            keys,
            values,
        });
    }
    Ok(())
}

/// A set may be a value and is not `Top`: `Single`, or a `Plain` with values.
fn has_values(rep: &Rep) -> bool {
    match rep {
        Rep::Single(_) => true,
        Rep::Plain(_, p) => !p.is_empty(),
        Rep::Top(_) => false,
    }
}

/// The values of a set that is not `Top`.
fn values_of(rep: &Rep) -> Vec<usize> {
    match rep {
        Rep::Single(r) => {
            let mut out = Vec::new();
            out.extend_from_slice(&[*r]);
            out
        }
        Rep::Plain(_, p) => {
            let mut out = p.insts.items.to_vec();
            out.extend_from_slice(&p.lists.items);
            out.extend_from_slice(&p.other.items);
            out
        }
        Rep::Top(_) => panic!("BUG: the values of a set that is not Top"),
    }
}

/// Every table of `KeysW` with no violation: per element one of its instances, and per key place
/// of each element one of its values, by an odometer over the choices. Each element reads its key
/// on its own, so two occurrences of one instance choose their key values apart. `spans` has per
/// element the indices in `pool` of the instances whose key places may all be values; `index`
/// is whether the operator is `index` (else `unique`).
fn keyed_values(
    heap: &mut Heap,
    at: At,
    pool: &[Choice],
    spans: &[Vec<usize>],
    index: bool,
    g: &mut Gathered,
) {
    let n = spans.len();
    let mut inst_lens = Vec::new();
    let mut k = 0;
    while k < n {
        inst_lens.push(spans[k].len());
        k += 1;
    }
    let mut inst_pick = vec![0usize; n];
    let mut more = true;
    while more {
        let mut chosen: Vec<usize> = Vec::new();
        let mut key_values: Vec<Vec<usize>> = Vec::new();
        let mut key_lens = Vec::new();
        let mut k = 0;
        while k < n {
            let c = spans[k][inst_pick[k]];
            chosen.push(c);
            let mut m = 0;
            while m < pool[c].keys.len() {
                let vs = key_values_of(at, pool[c].keys[m]);
                key_lens.push(vs.len());
                key_values.push(vs);
                m += 1;
            }
            k += 1;
        }
        let mut key_pick = vec![0usize; key_values.len()];
        let mut inner = true;
        while inner {
            let mut vs = Vec::new();
            let mut at_key = 0;
            let mut k = 0;
            while k < n {
                vs.push(pool[chosen[k]].inst);
                let mut m = 0;
                while m < pool[chosen[k]].keys.len() {
                    vs.push(key_values[at_key][key_pick[at_key]]);
                    at_key += 1;
                    m += 1;
                }
                k += 1;
            }
            match keyed_out(at.ctx, heap, at.place.frame, index, &vs) {
                Some(o) => {
                    let r = Rep::of_outcome(heap, o);
                    g.join_rep(&r);
                }
                None => panic!("BUG: no rule applies: a table of rows"),
            }
            inner = advance(&mut key_pick, &key_lens);
        }
        more = advance(&mut inst_pick, &inst_lens);
    }
}

/// The values of a key place read, which was given.
fn key_values_of(at: At, q: Place) -> Vec<usize> {
    match at.look.reps.rep(q) {
        Some(r) => values_of(r),
        None => panic!("BUG: a key place read was given"),
    }
}

/// The next choice of an odometer whose digit `i` runs below `lens[i]`; whether there is one.
fn advance(pick: &mut [usize], lens: &[usize]) -> bool {
    let mut i = 0;
    while i < pick.len() {
        if pick[i] + 1 < lens[i] {
            pick[i] += 1;
            return true;
        }
        pick[i] = 0;
        i += 1;
    }
    false
}

/// `lookup` (`Step.lookup`): the table and the keys, all read (`strict`). Over a `Top` table,
/// `Top` (`FamilyUnobserved.lookup`: what it gives of the table is `MayOut.pick`). Over a concrete
/// table with a `Top` key place, `Top` and the instance of every row that one scalar per distinct
/// key place may match (`lookup_row`, L.5), within the depth limit. Else the search, whose places
/// are not `Top`.
pub(super) fn lookup(
    ctx: Ctx,
    heap: &mut Heap,
    depths: &mut DepthTable,
    look: Look,
    place: Place,
    more: &mut Vec<Place>,
) -> Result<AResult, Place> {
    let (t, ks) = match &ctx.program.exprs.nodes[place.expr] {
        Node::Lookup(t, ks) => (*t, ks.to_vec()),
        _ => panic!("BUG: a lookup is at the place of a lookup"),
    };
    let tau = Place {
        frame: place.frame,
        expr: t,
    };
    let table = rep_copy(look, tau)?;
    if table.is_empty() {
        return Ok(Gathered::new().into_result());
    }
    // the distinct key places, and for each position of the key the index of its place
    let mut distinct: Vec<Place> = Vec::new();
    let mut keys: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < ks.len() {
        let mut d = 0;
        while d < distinct.len() && distinct[d].expr != ks[i] {
            d += 1;
        }
        if d == distinct.len() {
            distinct.push(Place {
                frame: place.frame,
                expr: ks[i],
            });
        }
        keys.push(d);
        i += 1;
    }
    let key_reps = reps_in_order(look, &distinct)?;
    let mut any_empty = false;
    let mut any_top = false;
    let mut d = 0;
    while d < key_reps.len() {
        any_empty = any_empty || key_reps[d].is_empty();
        any_top = any_top || key_reps[d].is_top();
        d += 1;
    }
    if !table.is_top() && !any_top {
        return Ok(search(heap, depths, look, place, Mode::Pass, &[], more)?.into_result());
    }
    let mut g = Gathered::new();
    if any_empty {
        return Ok(g.into_result());
    }
    g.read(tau);
    let mut d = 0;
    while d < distinct.len() {
        g.read(distinct[d]);
        d += 1;
    }
    let mut rep = top_rep();
    let tables = lists_of(&table);
    let mut i = 0;
    while i < tables.len() {
        let (rows, values) = match &heap.cells[tables[i]] {
            Cell::Keyed(r, v) => (*r, *v),
            _ => panic!("BUG: no rule applies: the table of a lookup is a table with keys"),
        };
        let mut r = 0;
        while r < rows.len {
            let row = heap.rows_of(rows)[r];
            let parts = heap.ids_of(values)[row.key_start..row.key_start + row.key_len].to_vec();
            if lookup_row(heap, &key_reps, &keys, &parts) {
                let o = Outcome::Val(value_inst(heap, row.instance));
                if depths.within(heap, o, look.limit) {
                    rep = Rep::add(heap, &rep, o);
                }
            }
            r += 1;
        }
        i += 1;
    }
    g.join_rep(&rep);
    Ok(g.into_result())
}
