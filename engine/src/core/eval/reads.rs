//! What the rules read: the outcomes of places in the memo, in order. A rule reads the memo only
//! through `get`. The helpers say which place a rule needs next (`Stepped::Need`).

use crate::eval::cells::{frame_extend, make_frame};
use crate::eval::copies::one_place;
use crate::eval::heap::{Cell, Heap};
use crate::eval::outcome::{Memo, Outcome, Place, Stepped};
use crate::eval::storage::Stop;
use crate::plan::occurrences::Direct;
use crate::plan::typing::Slot;

/// The outcome of a place, if the memo has one.
#[inline]
pub fn get(memo: &Memo, place: Place) -> Option<Outcome> {
    memo.index_of(place).map(|i| memo.entries[i].outcome)
}

/// The outcomes of places, all of them read, in order (Lean `Gets`), or the first place that has
/// none.
pub enum Gathered {
    Got(Vec<Outcome>),
    Need(Place),
}

/// Read every place of a list, in order.
pub fn gather(memo: &Memo, places: &[Place]) -> Gathered {
    match try_gather(memo, places, &mut Direct) {
        Ok(result) => result,
        Err(_) => panic!("BUG: direct operand collection cannot be refused"),
    }
}

pub(super) fn try_gather<M: Slot<Outcome>>(
    memo: &Memo,
    places: &[Place],
    host: &mut M,
) -> Result<Gathered, Stop> {
    let mut os = Vec::new();
    let mut i = 0;
    loop {
        if i >= places.len() {
            return Ok(Gathered::Got(os));
        }
        match get(memo, places[i]) {
            None => return Ok(Gathered::Need(places[i])),
            Some(o) => host.store(&mut os, o)?,
        }
        i += 1;
    }
}

/// The result of forcing a thunk (Lean `Forces`): the places read and the outcome, or the place
/// that is needed.
pub enum Forced {
    Got(Vec<Place>, Outcome),
    Need(Place),
}

/// What forcing a thunk reads: the value of a ready thunk, or the place of a pending one.
pub(crate) fn thunk_read(heap: &Heap, thunk: usize) -> Result<usize, Place> {
    match &heap.cells[thunk] {
        Cell::Ready(v) => Ok(*v),
        Cell::Pending(expr, frame) => Err(Place {
            frame: *frame,
            expr: *expr,
        }),
        _ => panic!("BUG: a thunk id is a ready or a pending thunk"),
    }
}

/// Force a thunk: a ready value reads nothing, and an expression is read at its place.
pub fn force(heap: &Heap, memo: &Memo, thunk: usize) -> Forced {
    match thunk_read(heap, thunk) {
        Ok(v) => Forced::Got(Vec::new(), Outcome::Val(v)),
        Err(place) => match get(memo, place) {
            None => Forced::Need(place),
            Some(o) => Forced::Got(one_place(place), o),
        },
    }
}

/// A rule that reads one place and gives its outcome.
#[inline]
pub fn pass(memo: &Memo, place: Place) -> Stepped {
    pass_with_reads(memo, place, true)
}

#[inline]
pub(super) fn pass_with_reads(memo: &Memo, place: Place, keep: bool) -> Stepped {
    match get(memo, place) {
        None => Stepped::Need(place, 0),
        Some(o) => Stepped::Done(if keep { one_place(place) } else { Vec::new() }, o),
    }
}

/// The place of an expression in the frame of the element at position `j` (from 1) of a list,
/// whose thunk is given: one element of Lean `elementPlaces`.
pub fn element_place(
    heap: &mut Heap,
    operator: usize,
    frame: usize,
    thunk: usize,
    j: usize,
    expr: usize,
) -> Place {
    let f = frame_extend(heap, frame, operator, thunk, j);
    Place { frame: f, expr }
}

/// The place of an expression in the frame of an instance for a member, or for a size (none).
pub fn place_in_instance(
    heap: &mut Heap,
    instance: usize,
    owner: Option<usize>,
    expr: usize,
) -> Place {
    let frame = make_frame(heap, instance, owner);
    Place { frame, expr }
}

/// A copy of places.
pub fn copy_places(places: &[Place]) -> Vec<Place> {
    let mut copy = Vec::new();
    let mut i = 0;
    while i < places.len() {
        copy.push(places[i]);
        i += 1;
    }
    copy
}

/// The places of expressions in one frame.
pub fn places_of(frame: usize, exprs: &[usize]) -> Vec<Place> {
    fill_places(frame, exprs, Vec::new())
}

pub(super) fn fill_places(frame: usize, exprs: &[usize], mut places: Vec<Place>) -> Vec<Place> {
    let mut i = 0;
    while i < exprs.len() {
        places.push(Place {
            frame,
            expr: exprs[i],
        });
        i += 1;
    }
    places
}
