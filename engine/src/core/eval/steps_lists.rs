//! The rules of the list operators (Lean `Step.append` to `Step.lookup`).

use crate::eval::cells::{
    element, frame_extend, frame_parts, instance_of_value, list_len, try_element, value_inst,
    value_list, RowBuffer,
};
use crate::eval::context::Ctx;
use crate::eval::copies::{one_place, two_ids};
use crate::eval::heap::{Cell, Heap, Requirement};
use crate::eval::keyed::{key_len, key_place, keyed_out, lookup_out};
use crate::eval::lists::{
    append_out, keep, product_out, sort_thunks, sum_out, top_out, try_product_out, try_sort_thunks,
    try_sum_out,
};
use crate::eval::outcome::{Memo, Outcome, Place, Stepped};
use crate::eval::outcomes::{
    is_bool, junction, raise, strict, try_junction, try_raise_empty, try_raise_match, try_strict,
    Strict,
};
use crate::eval::reads::{
    element_place, force, gather, get, places_of, thunk_read, Forced, Gathered,
};
use crate::eval::steps::ListBuffer;
use crate::eval::storage::{Stop, Storage};
use crate::ir::program::Node;
use crate::ir::syntax::{Direction, Elem};
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;

/// What the list operand of a rule gives: its place is needed, or it is no value (the rule passes
/// it on), or it is a list: the value and the number of its elements (the elements are taken one
/// at a time, with `element`).
enum ListRead {
    Need(Place),
    Pass(Place, Outcome),
    Elements(Place, usize, usize),
}

/// Read the list operand of a rule at its place.
fn list_operand(heap: &mut Heap, memo: &Memo, frame: usize, l: usize) -> ListRead {
    let p = Place { frame, expr: l };
    match get(memo, p) {
        None => ListRead::Need(p),
        Some(Outcome::Violation(v)) => ListRead::Pass(p, Outcome::Violation(v)),
        Some(Outcome::Val(v)) => match list_len(heap, v) {
            Some(n) => ListRead::Elements(p, v, n),
            None => panic!("BUG: no rule applies: the operand of a list operator is a list"),
        },
    }
}

/// The reads of a rule that reads one place.
fn one_read(p: Place) -> Vec<Place> {
    one_place(p)
}

/// The rule of a list operator. A rule that reads the elements of its list starts at the element
/// `cursor` (`step`).
pub fn step_list_operator(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    cursor: usize,
) -> Stepped {
    match &ctx.program.exprs.nodes[place.expr] {
        Node::Append(a, b) => step_append(heap, memo, place, *a, *b),
        Node::Map(l, body) => step_map(heap, memo, place, *l, *body),
        Node::Filter(l, cond) => {
            let body = Body { l: *l, expr: *cond };
            step_elementwise(ctx, heap, memo, place, body, Kind::Filter, cursor)
        }
        Node::Sort(l, key, dir) => {
            let desc = matches!(dir, Direction::Desc);
            let body = Body { l: *l, expr: *key };
            step_elementwise(ctx, heap, memo, place, body, Kind::Sort(desc), cursor)
        }
        Node::Sum(l, body, ty) => {
            let body = Body { l: *l, expr: *body };
            step_elementwise(ctx, heap, memo, place, body, Kind::Sum(ty), cursor)
        }
        Node::Product(l, body) => {
            let body = Body { l: *l, expr: *body };
            step_elementwise(ctx, heap, memo, place, body, Kind::Product, cursor)
        }
        Node::Find(l, cond) => step_find(ctx, heap, memo, place, *l, *cond, cursor),
        Node::Any(l, cond) => {
            let body = Body { l: *l, expr: *cond };
            step_quantifier(heap, memo, place, body, true, cursor)
        }
        Node::All(l, cond) => {
            let body = Body { l: *l, expr: *cond };
            step_quantifier(heap, memo, place, body, false, cursor)
        }
        Node::Top(l, n) => step_top(ctx, heap, memo, place, *l, *n),
        Node::First(l) => step_end(ctx, heap, memo, place, *l, true),
        Node::Last(l) => step_end(ctx, heap, memo, place, *l, false),
        Node::Unique(l) => step_keyed(ctx, heap, memo, place, *l, false, cursor),
        Node::Index(l) => step_keyed(ctx, heap, memo, place, *l, true, cursor),
        Node::Lookup(t, ks) => step_lookup(ctx, heap, memo, place, *t, ks),
        _ => panic!("BUG: no rule applies: the expression is of no form with a rule"),
    }
}

/// `append` (Lean `Step.append`).
fn step_append(heap: &mut Heap, memo: &Memo, place: Place, a: usize, b: usize) -> Stepped {
    let reads = places_of(place.frame, &two_ids(a, b));
    match gather(memo, &reads) {
        Gathered::Need(p) => Stepped::Need(p, 0),
        Gathered::Got(os) => match strict(heap, &os) {
            Strict::Violation(o) => Stepped::Done(reads, o),
            Strict::Values(vs) => {
                let out = append_out(heap, &vs);
                done_or_bug!(reads, out, "append of two lists")
            }
        },
    }
}

/// `map` and `mapNone`: the elements are thunks of the body in the frame of each element (Lean
/// `Step.map`).
fn step_map(heap: &mut Heap, memo: &Memo, place: Place, l: usize, body: usize) -> Stepped {
    match try_step_map(heap, memo, place, l, body, &mut Direct) {
        Ok(step) => step,
        Err(_) => panic!("BUG: direct map cannot stop"),
    }
}

pub(super) trait MapBuffer: ListBuffer + RowBuffer + TableBuffer<Place> {
    fn bind(
        &mut self,
        heap: &mut Heap,
        place: Place,
        thunk: usize,
        position: usize,
    ) -> Result<usize, Stop>;
}

impl MapBuffer for Direct {
    fn bind(
        &mut self,
        heap: &mut Heap,
        place: Place,
        thunk: usize,
        position: usize,
    ) -> Result<usize, Stop> {
        Ok(frame_extend(heap, place.frame, place.expr, thunk, position))
    }
}

impl<M: Storage> MapBuffer for M {
    fn bind(
        &mut self,
        heap: &mut Heap,
        place: Place,
        thunk: usize,
        position: usize,
    ) -> Result<usize, Stop> {
        let (instance, owner, bind) = frame_parts(heap, place.frame, place.expr, thunk, position);
        heap.try_extended(instance, owner, bind, place.frame, self)
    }
}

pub(super) fn try_one_read<M: TableBuffer<Place>>(
    p: Place,
    host: &mut M,
) -> Result<Vec<Place>, Stop> {
    let mut reads = host.fresh(1)?;
    reads.push(p);
    Ok(reads)
}

pub(super) fn try_step_map<M: MapBuffer>(
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    l: usize,
    body: usize,
    host: &mut M,
) -> Result<Stepped, Stop> {
    match list_operand(heap, memo, place.frame, l) {
        ListRead::Need(p) => Ok(Stepped::Need(p, 0)),
        ListRead::Pass(p, o) => Ok(Stepped::Done(try_one_read(p, host)?, o)),
        ListRead::Elements(p, v, n) => {
            let reads = try_one_read(p, host)?;
            let empty = host.fresh(n)?;
            let thunks = map_items(heap, place, body, v, n, empty, host)?;
            Ok(Stepped::Done(
                reads,
                Outcome::Val(host.list(heap, &thunks)?),
            ))
        }
    }
}

/// Each body is delayed in the frame of its own element, including
/// the position of that element when two rows hold the same value.
fn map_items<M: MapBuffer>(
    heap: &mut Heap,
    place: Place,
    body: usize,
    value: usize,
    count: usize,
    mut thunks: Vec<usize>,
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let mut j = 0;
    loop {
        if j >= count {
            return Ok(thunks);
        }
        let t = try_element(heap, value, j, host)?;
        let position = j + 1;
        let f = host.bind(heap, place, t, position)?;
        thunks.push(host.pending(heap, body, f)?);
        j = position;
    }
}

/// The rules that read the list and a body in the frame of each element, all of them.
#[derive(Clone, Copy)]
pub(super) enum Kind<'a> {
    Filter,
    Sort(bool),
    Sum(&'a Elem),
    Product,
}

/// The list operand and the expression that a rule reads in the frame of each element.
#[derive(Clone, Copy)]
pub(super) struct Body {
    pub(super) l: usize,
    pub(super) expr: usize,
}

/// The value of a list operand and the number of its elements.
#[derive(Clone, Copy)]
struct ListAt {
    v: usize,
    n: usize,
}

/// Every body here has a memo entry. Its frame and thunk already exist.
/// A quantifier keeps only the places and outcomes of the visited rows.
fn fill_elements(
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    list: ListAt,
    expr: usize,
    buffers: (Vec<usize>, Vec<Place>, Vec<Outcome>),
    retain_thunks: bool,
) -> (Vec<usize>, Vec<Place>, Vec<Outcome>) {
    let (mut ts, mut places, mut os) = buffers;
    let mut k = 0;
    while k < list.n {
        let t = element(heap, list.v, k);
        let q = element_place(heap, place.expr, place.frame, t, k + 1, expr);
        match get(memo, q) {
            None => panic!("BUG: an element that a rule reads in its last pass has no outcome"),
            Some(o) => os.push(o),
        }
        if retain_thunks {
            ts.push(t);
        }
        places.push(q);
        k += 1;
    }
    (ts, places, os)
}

fn body_place<M: MapBuffer>(
    heap: &mut Heap,
    place: Place,
    v: usize,
    k: usize,
    expr: usize,
    host: &mut M,
) -> Result<(Place, usize), Stop> {
    let t = try_element(heap, v, k, host)?;
    let position = k + 1;
    let frame = host.bind(heap, place, t, position)?;
    Ok((Place { frame, expr }, position))
}

/// Resume at the first unresolved row. Only a quantifier can finish early.
fn body_stop<M: MapBuffer>(
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    list: ListAt,
    test: (Body, Option<bool>),
    cursor: usize,
    host: &mut M,
) -> Result<Result<usize, (Place, usize)>, Stop> {
    let (body, absorbing) = test;
    let mut k = cursor;
    loop {
        if k >= list.n {
            return Ok(Ok(list.n));
        }
        let (q, position) = body_place(heap, place, list.v, k, body.expr, host)?;
        match get(memo, q) {
            None => return Ok(Err((q, k))),
            Some(o) => {
                if let Some(decision) = absorbing {
                    if is_bool(heap, decision, o) {
                        return Ok(Ok(position));
                    }
                }
            }
        }
        k = position;
    }
}

enum Bodies {
    Return(Stepped),
    Ready(Vec<usize>, Vec<Place>, Vec<Outcome>),
}

/// A scan that suspends needs no read buffers. On completion the
/// list itself precedes the consulted rows, in their original order.
fn read_bodies<M: MapBuffer + TableBuffer<Outcome>>(
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    body: Body,
    absorbing: Option<bool>,
    cursor: usize,
    host: &mut M,
) -> Result<Bodies, Stop> {
    match list_operand(heap, memo, place.frame, body.l) {
        ListRead::Need(p) => Ok(Bodies::Return(Stepped::Need(p, 0))),
        ListRead::Pass(p, o) => Ok(Bodies::Return(Stepped::Done(try_one_read(p, host)?, o))),
        ListRead::Elements(p, v, n) => {
            let stop = match body_stop(
                heap,
                memo,
                place,
                ListAt { v, n },
                (body, absorbing),
                cursor,
                host,
            )? {
                Err((q, k)) => return Ok(Bodies::Return(Stepped::Need(q, k))),
                Ok(stop) => stop,
            };
            let mut reads = host.fresh(stop + 1)?;
            reads.push(p);
            let outcomes = host.fresh(stop)?;
            let retain = absorbing.is_none();
            let thunks = if retain {
                host.fresh(stop)?
            } else {
                Vec::new()
            };
            let (ts, rs, os) = fill_elements(
                heap,
                memo,
                place,
                ListAt { v, n: stop },
                body.expr,
                (thunks, reads, outcomes),
                retain,
            );
            Ok(Bodies::Ready(ts, rs, os))
        }
    }
}

/// `filter`, `sort`, `sum` and `product` (Lean `Step.filter`, `sort`, `sum`, `product`).
fn step_elementwise(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    body: Body,
    kind: Kind,
    cursor: usize,
) -> Stepped {
    match read_bodies(heap, memo, place, body, None, cursor, &mut Direct) {
        Err(_) => panic!("BUG: a direct row scan cannot stop"),
        Ok(Bodies::Return(step)) => step,
        Ok(Bodies::Ready(ts, reads, os)) => match strict(heap, &os) {
            Strict::Violation(o) => Stepped::Done(reads, o),
            Strict::Values(vs) => match kind {
                Kind::Filter => {
                    let kept = keep(heap, &ts, &vs, Vec::new());
                    Stepped::Done(reads, Outcome::Val(value_list(heap, kept)))
                }
                Kind::Sort(desc) => {
                    let sorted = sort_thunks(heap, desc, &ts, &vs);
                    Stepped::Done(reads, Outcome::Val(value_list(heap, sorted)))
                }
                Kind::Sum(ty) => {
                    let out = sum_out(ctx, heap, place.frame, ty, &vs);
                    done_or_bug!(reads, out, "a sum has the zero of its type")
                }
                Kind::Product => {
                    let out = product_out(ctx, heap, place.frame, &vs);
                    done_or_bug!(reads, out, "a product of values")
                }
            },
        },
    }
}

pub(super) fn try_elementwise<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    application: (Body, Kind),
    cursor: usize,
    host: &mut M,
) -> Result<Stepped, Stop> {
    let (body, kind) = application;
    match read_bodies(heap, memo, place, body, None, cursor, host)? {
        Bodies::Return(step) => Ok(step),
        Bodies::Ready(ts, reads, os) => {
            let result = match try_strict(heap, &os, host)? {
                Strict::Violation(o) => o,
                Strict::Values(vs) => match kind {
                    Kind::Filter => {
                        let kept = keep(heap, &ts, &vs, host.fresh(ts.len())?);
                        Outcome::Val(heap.try_list(&kept, host)?)
                    }
                    Kind::Sort(desc) => {
                        let sorted = try_sort_thunks(heap, desc, &ts, &vs, host)?;
                        Outcome::Val(heap.try_list(&sorted, host)?)
                    }
                    Kind::Sum(ty) => {
                        let out = try_sum_out(ctx, heap, place.frame, ty, &vs, host)?;
                        return Ok(done_or_bug!(reads, out, "a sum has the zero of its type"));
                    }
                    Kind::Product => {
                        let out = try_product_out(ctx, heap, place.frame, &vs, host)?;
                        return Ok(done_or_bug!(reads, out, "a product of values"));
                    }
                },
            };
            Ok(Stepped::Done(reads, result))
        }
    }
}

/// Where `find` stops reading conditions: at the first true one, at the first that is no value
/// (with that outcome), or after all of them.
enum FindStop {
    Found(usize),
    NoValue(usize, Outcome),
    Nothing,
}

/// `find`: the conditions are read in order from the first element; the first true one gives the
/// element, and a list with none is the violation that nothing matches (Lean `Step.find`,
/// `Finds`). The conditions are looked at from the element `cursor` on; once the rule stops, the
/// places of all the conditions up to there are its reads.
fn step_find(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    l: usize,
    cond: usize,
    cursor: usize,
) -> Stepped {
    match try_step_find(
        ctx,
        heap,
        memo,
        place,
        Body { l, expr: cond },
        cursor,
        &mut Direct,
    ) {
        Ok(step) => step,
        Err(_) => panic!("BUG: direct find cannot stop"),
    }
}

pub(super) trait FindBuffer: MapBuffer {
    fn no_match(&mut self, ctx: Ctx, heap: &mut Heap, frame: usize) -> Result<Outcome, Stop>;
}

impl FindBuffer for Direct {
    fn no_match(&mut self, ctx: Ctx, heap: &mut Heap, frame: usize) -> Result<Outcome, Stop> {
        Ok(raise(ctx, heap, frame, Requirement::Match(Vec::new())))
    }
}

impl<M: Storage> FindBuffer for M {
    fn no_match(&mut self, ctx: Ctx, heap: &mut Heap, frame: usize) -> Result<Outcome, Stop> {
        try_raise_match(ctx, heap, frame, &[], self)
    }
}

pub(super) fn try_step_find<M: FindBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    body: Body,
    cursor: usize,
    host: &mut M,
) -> Result<Stepped, Stop> {
    let (p, v, n) = match list_operand(heap, memo, place.frame, body.l) {
        ListRead::Need(p) => return Ok(Stepped::Need(p, 0)),
        ListRead::Pass(p, o) => return Ok(Stepped::Done(try_one_read(p, host)?, o)),
        ListRead::Elements(p, v, n) => (p, v, n),
    };
    let mut stop = FindStop::Nothing;
    let mut k = cursor;
    while matches!(stop, FindStop::Nothing) && k < n {
        let (c, position) = body_place(heap, place, v, k, body.expr, host)?;
        match get(memo, c) {
            None => return Ok(Stepped::Need(c, k)),
            Some(o) => {
                if is_bool(heap, true, o) {
                    stop = FindStop::Found(k);
                } else if !is_bool(heap, false, o) {
                    stop = match o {
                        Outcome::Violation(_) => FindStop::NoValue(k, o),
                        Outcome::Val(_) => {
                            panic!("BUG: no rule applies: a condition of a find is a boolean")
                        }
                    };
                }
            }
        }
        k = position;
    }
    match stop {
        FindStop::Found(k) => {
            let t = element(heap, v, k);
            let (tail, answer) = match thunk_read(heap, t) {
                Ok(value) => (None, Outcome::Val(value)),
                Err(q) => match get(memo, q) {
                    None => return Ok(Stepped::Need(q, k)),
                    Some(out) => (Some(q), out),
                },
            };
            let reads = find_reads(heap, memo, place, (p, v), k + 1, (body.expr, tail), host)?;
            Ok(Stepped::Done(reads, answer))
        }
        FindStop::NoValue(k, o) => {
            let reads = find_reads(heap, memo, place, (p, v), k + 1, (body.expr, None), host)?;
            Ok(Stepped::Done(reads, o))
        }
        FindStop::Nothing => {
            let reads = find_reads(heap, memo, place, (p, v), n, (body.expr, None), host)?;
            let o = host.no_match(ctx, heap, place.frame)?;
            Ok(Stepped::Done(reads, o))
        }
    }
}

/// A completed prefix includes the list, each predicate read and, for
/// a selected pending thunk, the single read which forced it.
fn find_reads<M: TableBuffer<Place>>(
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    list: (Place, usize),
    n: usize,
    selection: (usize, Option<Place>),
    host: &mut M,
) -> Result<Vec<Place>, Stop> {
    let (p, v) = list;
    let (cond, tail) = selection;
    let count = if tail.is_some() { n + 2 } else { n + 1 };
    let mut reads = host.fresh(count)?;
    reads.push(p);
    let mut k = 0;
    while k < n {
        let t = element(heap, v, k);
        let q = element_place(heap, place.expr, place.frame, t, k + 1, cond);
        if get(memo, q).is_none() {
            panic!("BUG: a completed find predicate has no outcome")
        }
        reads.push(q);
        k += 1;
    }
    if let Some(q) = tail {
        reads.push(q);
    }
    Ok(reads)
}

/// `any` and `all`: the conditions are read in order up to the first that decides (Lean
/// `Step.any`, `Step.all`).
fn step_quantifier(
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    body: Body,
    absorbing: bool,
    cursor: usize,
) -> Stepped {
    match try_step_quantifier(heap, memo, place, body, absorbing, cursor, &mut Direct) {
        Ok(step) => step,
        Err(_) => panic!("BUG: direct quantification cannot stop"),
    }
}

pub(super) trait QuantifierBuffer: MapBuffer + TableBuffer<Outcome> {
    fn decide(&mut self, heap: &mut Heap, absorbing: bool, os: &[Outcome])
        -> Result<Outcome, Stop>;
}

impl QuantifierBuffer for Direct {
    fn decide(
        &mut self,
        heap: &mut Heap,
        absorbing: bool,
        os: &[Outcome],
    ) -> Result<Outcome, Stop> {
        Ok(junction(heap, absorbing, os))
    }
}

impl<M: Storage> QuantifierBuffer for M {
    fn decide(
        &mut self,
        heap: &mut Heap,
        absorbing: bool,
        os: &[Outcome],
    ) -> Result<Outcome, Stop> {
        try_junction(heap, absorbing, os, self)
    }
}

pub(super) fn try_step_quantifier<M: QuantifierBuffer>(
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    body: Body,
    absorbing: bool,
    cursor: usize,
    host: &mut M,
) -> Result<Stepped, Stop> {
    match read_bodies(heap, memo, place, body, Some(absorbing), cursor, host)? {
        Bodies::Return(step) => Ok(step),
        Bodies::Ready(_, reads, outcomes) => Ok(Stepped::Done(
            reads,
            host.decide(heap, absorbing, &outcomes)?,
        )),
    }
}

/// `top` (Lean `Step.top`).
fn step_top(ctx: Ctx, heap: &mut Heap, memo: &Memo, place: Place, l: usize, n: usize) -> Stepped {
    let reads = places_of(place.frame, &two_ids(l, n));
    match gather(memo, &reads) {
        Gathered::Need(p) => Stepped::Need(p, 0),
        Gathered::Got(os) => match strict(heap, &os) {
            Strict::Violation(o) => Stepped::Done(reads, o),
            Strict::Values(vs) => {
                let out = top_out(ctx, heap, place.frame, &vs);
                done_or_bug!(reads, out, "top of a list and a number")
            }
        },
    }
}

/// `first` and `last` (Lean `Step.first`, `firstEmpty`, `last`, `lastEmpty`).
fn step_end(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    l: usize,
    first: bool,
) -> Stepped {
    match try_step_end(ctx, heap, memo, place, l, first, &mut Direct) {
        Ok(step) => step,
        Err(_) => panic!("BUG: direct end selection cannot stop"),
    }
}

pub(super) trait EndBuffer: RowBuffer + TableBuffer<Place> {
    fn empty_list(&mut self, ctx: Ctx, heap: &mut Heap, frame: usize) -> Result<Outcome, Stop>;
}

impl EndBuffer for Direct {
    fn empty_list(&mut self, ctx: Ctx, heap: &mut Heap, frame: usize) -> Result<Outcome, Stop> {
        Ok(raise(ctx, heap, frame, Requirement::ListNotEmpty))
    }
}

impl<M: Storage> EndBuffer for M {
    fn empty_list(&mut self, ctx: Ctx, heap: &mut Heap, frame: usize) -> Result<Outcome, Stop> {
        try_raise_empty(ctx, heap, frame, self)
    }
}

/// A ready row reads only the list. A pending element also reads its
/// defining place once its outcome is present in the memo.
fn end_force<M: TableBuffer<Place>>(
    heap: &Heap,
    memo: &Memo,
    list: Place,
    thunk: usize,
    host: &mut M,
) -> Result<Stepped, Stop> {
    match thunk_read(heap, thunk) {
        Ok(value) => Ok(Stepped::Done(
            try_one_read(list, host)?,
            Outcome::Val(value),
        )),
        Err(p) => match get(memo, p) {
            None => Ok(Stepped::Need(p, 0)),
            Some(outcome) => {
                let mut reads = host.fresh(2)?;
                reads.push(list);
                reads.push(p);
                Ok(Stepped::Done(reads, outcome))
            }
        },
    }
}

pub(super) fn try_step_end<M: EndBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    l: usize,
    first: bool,
    host: &mut M,
) -> Result<Stepped, Stop> {
    match list_operand(heap, memo, place.frame, l) {
        ListRead::Need(p) => Ok(Stepped::Need(p, 0)),
        ListRead::Pass(p, o) => Ok(Stepped::Done(try_one_read(p, host)?, o)),
        ListRead::Elements(p, v, n) => {
            if n == 0 {
                let reads = try_one_read(p, host)?;
                let o = host.empty_list(ctx, heap, place.frame)?;
                return Ok(Stepped::Done(reads, o));
            }
            let index = if first { 0 } else { n - 1 };
            let t = try_element(heap, v, index, host)?;
            end_force(heap, memo, p, t, host)
        }
    }
}

/// What `unique` and `index` read of an element: the value of an instance and the outcomes of the
/// members of its key, an instance of a table, whose value is made when all is read, with the
/// outcomes of the members of its key, or an outcome that is no value (Lean `Keys`).
enum Item {
    Listed(usize, Vec<Outcome>),
    Row(usize, Vec<Outcome>),
    NoValue(Outcome),
}

/// The outcomes of the members of the key of an instance, in order, or the first place that has
/// none: the places are read as far as they are made, one at a time.
enum KeyRead {
    Need(Place),
    Got(Vec<Place>, Vec<Outcome>),
}

/// Read the key of an instance (Lean `Keys`, `keyPlaces`, `Gets`).
fn key_read(ctx: Ctx, heap: &mut Heap, memo: &Memo, instance: usize) -> KeyRead {
    let n = key_len(ctx, heap, instance);
    let mut places = Vec::new();
    let mut outcomes = Vec::new();
    let mut m = 0;
    while m < n {
        let q = key_place(ctx, heap, instance, m);
        match get(memo, q) {
            None => return KeyRead::Need(q),
            Some(o) => {
                places.push(q);
                outcomes.push(o);
            }
        }
        m += 1;
    }
    KeyRead::Got(places, outcomes)
}

/// The element of a list or a table: the thunk of the list, or the instance of the row.
enum Source {
    Thunk(usize),
    Instance(usize),
}

/// The source of the element `k` of a list or a table value.
fn element_source(heap: &Heap, v: usize, k: usize) -> Source {
    match &heap.cells[v] {
        Cell::List(s) => Source::Thunk(heap.ids_of(*s)[k]),
        Cell::Keyed(r, _) => Source::Instance(heap.rows_of(*r)[k].instance),
        _ => panic!("BUG: the value of a list operand is a list or a table"),
    }
}

/// What reading an element of `unique` and `index` gives: the place it needs, or the places it
/// reads and what it is.
enum ElementRead {
    Need(Place),
    Got(Vec<Place>, Item),
}

/// Read the element `k` of a list or a table: its thunk, and for an instance the members of its
/// key (Lean `Keys`).
fn element_read(ctx: Ctx, heap: &mut Heap, memo: &Memo, v: usize, k: usize) -> ElementRead {
    match element_source(heap, v, k) {
        Source::Instance(instance) => match key_read(ctx, heap, memo, instance) {
            KeyRead::Need(q) => ElementRead::Need(q),
            KeyRead::Got(places, outcomes) => {
                ElementRead::Got(places, Item::Row(instance, outcomes))
            }
        },
        Source::Thunk(t) => match force(heap, memo, t) {
            Forced::Need(q) => ElementRead::Need(q),
            Forced::Got(mut reads, o) => match o {
                Outcome::Violation(_) => ElementRead::Got(reads, Item::NoValue(o)),
                Outcome::Val(x) => {
                    let instance = match instance_of_value(heap, x) {
                        Some(instance) => instance,
                        None => panic!(
                            "BUG: no rule applies: an element of a keyed list is an instance"
                        ),
                    };
                    match key_read(ctx, heap, memo, instance) {
                        KeyRead::Need(q) => ElementRead::Need(q),
                        KeyRead::Got(places, outcomes) => {
                            let mut j = 0;
                            while j < places.len() {
                                reads.push(places[j]);
                                j += 1;
                            }
                            ElementRead::Got(reads, Item::Listed(x, outcomes))
                        }
                    }
                }
            },
        },
    }
}

/// The outcomes that `unique` and `index` read, in order: for every element its instance and the
/// members of its key, or what is no value (the value of the instance of a row is made here).
fn item_outcomes(heap: &mut Heap, items: &[Item]) -> Vec<Outcome> {
    let mut os = Vec::new();
    let mut i = 0;
    while i < items.len() {
        match &items[i] {
            Item::NoValue(o) => os.push(*o),
            Item::Listed(x, outcomes) => {
                os.push(Outcome::Val(*x));
                let mut k = 0;
                while k < outcomes.len() {
                    os.push(outcomes[k]);
                    k += 1;
                }
            }
            Item::Row(instance, outcomes) => {
                os.push(Outcome::Val(value_inst(heap, *instance)));
                let mut k = 0;
                while k < outcomes.len() {
                    os.push(outcomes[k]);
                    k += 1;
                }
            }
        }
        i += 1;
    }
    os
}

/// `unique` and `index`: for every element, in order, its instance and the members of its key,
/// all of them read (Lean `Step.unique`, `Step.index`, `Keys`). An element is taken when it is
/// read, and a table adds no cell for its rows until all is read. The elements are looked at from
/// the element `cursor` on; when none needs a place, all of them are read in one pass.
fn step_keyed(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    l: usize,
    index: bool,
    cursor: usize,
) -> Stepped {
    let (p, v, n) = match list_operand(heap, memo, place.frame, l) {
        ListRead::Need(p) => return Stepped::Need(p, 0),
        ListRead::Pass(p, o) => return Stepped::Done(one_read(p), o),
        ListRead::Elements(p, v, n) => (p, v, n),
    };
    let mut i = cursor;
    while i < n {
        if let ElementRead::Need(q) = element_read(ctx, heap, memo, v, i) {
            return Stepped::Need(q, i);
        }
        i += 1;
    }
    let mut reads = one_read(p);
    let mut items: Vec<Item> = Vec::new();
    let mut i = 0;
    while i < n {
        match element_read(ctx, heap, memo, v, i) {
            ElementRead::Need(_) => {
                panic!("BUG: an element that a rule reads in its last pass needs a place")
            }
            ElementRead::Got(rs, item) => {
                let mut j = 0;
                while j < rs.len() {
                    reads.push(rs[j]);
                    j += 1;
                }
                items.push(item);
            }
        }
        i += 1;
    }
    let os = item_outcomes(heap, &items);
    match strict(heap, &os) {
        Strict::Violation(o) => Stepped::Done(reads, o),
        Strict::Values(vs) => {
            let out = keyed_out(ctx, heap, place.frame, index, &vs);
            done_or_bug!(reads, out, "a table of rows")
        }
    }
}

/// `lookup` (Lean `Step.lookup`).
fn step_lookup(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    t: usize,
    ks: &[usize],
) -> Stepped {
    let mut exprs = Vec::new();
    exprs.push(t);
    let mut i = 0;
    while i < ks.len() {
        exprs.push(ks[i]);
        i += 1;
    }
    let reads = places_of(place.frame, &exprs);
    match gather(memo, &reads) {
        Gathered::Need(p) => Stepped::Need(p, 0),
        Gathered::Got(os) => match strict(heap, &os) {
            Strict::Violation(o) => Stepped::Done(reads, o),
            Strict::Values(vs) => {
                let out = lookup_out(ctx, heap, place.frame, &vs);
                done_or_bug!(reads, out, "a lookup in a table by keys")
            }
        },
    }
}
