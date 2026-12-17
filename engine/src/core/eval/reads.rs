//! What the rules read: the outcomes of places in the memo, in order. A rule reads the memo only
//! through `get`. The helpers say which place a rule needs next (`Stepped::Need`).

use crate::eval::cells::{frame_extend, make_frame};
use crate::eval::copies::one_place;
use crate::eval::heap::{Cell, Heap};
use crate::eval::outcome::{Memo, Outcome, Place, Stepped};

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
    let mut os = Vec::new();
    let mut i = 0;
    while i < places.len() {
        match get(memo, places[i]) {
            None => return Gathered::Need(places[i]),
            Some(o) => os.push(o),
        }
        i += 1;
    }
    Gathered::Got(os)
}

/// The result of forcing a thunk (Lean `Forces`): the places read and the outcome, or the place
/// that is needed.
pub enum Forced {
    Got(Vec<Place>, Outcome),
    Need(Place),
}

/// Force a thunk: a ready value reads nothing, and an expression is read at its place.
pub fn force(heap: &Heap, memo: &Memo, thunk: usize) -> Forced {
    match &heap.cells[thunk] {
        Cell::Ready(v) => Forced::Got(Vec::new(), Outcome::Val(*v)),
        Cell::Pending(expr, frame) => {
            let place = Place {
                frame: *frame,
                expr: *expr,
            };
            match get(memo, place) {
                None => Forced::Need(place),
                Some(o) => Forced::Got(one_place(place), o),
            }
        }
        _ => panic!("BUG: a thunk id is a ready or a pending thunk"),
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
    let mut places = Vec::new();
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
