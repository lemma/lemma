//! What the rules read: the outcomes of places in the memo, in order. A rule reads the memo only
//! through `get`. The helpers say which place a rule needs next (`Stepped::Need`).

use crate::eval::cells::{frame_extend, make_frame};
use crate::eval::copies::{copy_outcome, one_place};
use crate::eval::heap::{Cell, Heap};
use crate::eval::outcome::{Memo, Outcome, Place, Stepped};

/// The outcome of a place, if the memo has one.
pub fn get(memo: &Memo, place: Place) -> Option<&Outcome> {
    match memo.index_of(place) {
        Some(i) => Some(&memo.entries[i].outcome),
        None => None,
    }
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
            Some(o) => os.push(copy_outcome(o)),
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
                Some(o) => Forced::Got(one_place(place), copy_outcome(o)),
            }
        }
        _ => panic!("BUG: a thunk id is a ready or a pending thunk"),
    }
}

/// A rule that reads one place and gives its outcome.
pub fn pass(memo: &Memo, place: Place) -> Stepped {
    match get(memo, place) {
        None => Stepped::Need(place),
        Some(o) => Stepped::Done(one_place(place), copy_outcome(o)),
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
