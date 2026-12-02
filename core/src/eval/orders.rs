//! The orders of the operand values of values, and the matching of the parts of keys:
//! Lean `Sc.cmp`, `scOf`, `opCmp`, `orderedRange`, `partMatches`, `Conflict`, `EmptyPart`.

use crate::eval::copies::copy_words;
use crate::eval::heap::{Cell, Heap};
use crate::ir::syntax::Meas;
use crate::math::orders::{compare_words, Order};
use crate::math::rationals;
use crate::primitives::Sc;

/// The order of two texts by code points, a prefix before what it is a prefix of.
fn compare_texts(a: &[u32], b: &[u32]) -> Order {
    let mut order = Order::Equal;
    let mut i = 0;
    while matches!(order, Order::Equal) && i < a.len() && i < b.len() {
        order = compare_words(a[i], b[i]);
        i += 1;
    }
    match order {
        Order::Equal => {
            if a.len() < b.len() {
                Order::Less
            } else if a.len() > b.len() {
                Order::Greater
            } else {
                Order::Equal
            }
        }
        other => other,
    }
}

/// The order of two scalars of one ordered kind, and the key order of two texts and of two
/// booleans: Lean `Sc.cmp`.
pub fn sc_cmp(a: &Sc, b: &Sc) -> Option<Order> {
    match (a, b) {
        (Sc::Num(x), Sc::Num(y)) => Some(rationals::compare(x, y)),
        (Sc::Ratio(x), Sc::Ratio(y)) => Some(rationals::compare(x, y)),
        (Sc::Bool(x), Sc::Bool(y)) => {
            if x == y {
                Some(Order::Equal)
            } else if !*x {
                Some(Order::Less)
            } else {
                Some(Order::Greater)
            }
        }
        (Sc::Text(x), Sc::Text(y)) => Some(compare_texts(x, y)),
        _ => None,
    }
}

/// The scalar of a value: Lean `scOf`.
pub fn sc_of(heap: &Heap, value: usize) -> Option<Sc> {
    match &heap.cells[value] {
        Cell::Bool(b) => Some(Sc::Bool(*b)),
        Cell::Num(q) => Some(Sc::Num(q.clone())),
        Cell::Amount(q, Meas::Ratio) => Some(Sc::Ratio(q.clone())),
        Cell::Amount(q, Meas::Dimension(_)) => Some(Sc::Num(q.clone())),
        Cell::Text(s) => Some(Sc::Text(copy_words(s))),
        _ => None,
    }
}

/// The order of the operand values of two values: Lean `opCmp`.
pub fn op_cmp(heap: &Heap, a: usize, b: usize) -> Option<Order> {
    match (sc_of(heap, a), sc_of(heap, b)) {
        (Some(x), Some(y)) => sc_cmp(&x, &y),
        _ => None,
    }
}

/// A range with its ends in order: Lean `orderedRange`.
pub fn ordered_range(heap: &mut Heap, a: usize, b: usize) -> usize {
    match op_cmp(heap, a, b) {
        Some(Order::Greater) => heap.intern(Cell::Range(b, a)),
        _ => heap.intern(Cell::Range(a, b)),
    }
}

/// Whether the order is `some lt`.
fn is_lt(order: Option<Order>) -> bool {
    matches!(order, Some(Order::Less))
}

/// Whether the order is `some lt` or `some eq`.
fn is_le(order: Option<Order>) -> bool {
    matches!(order, Some(Order::Less) | Some(Order::Equal))
}

/// Whether the order is `some eq`.
fn is_eq(order: Option<Order>) -> bool {
    matches!(order, Some(Order::Equal))
}

/// The ends of a value that is a range.
fn range_ends(heap: &Heap, value: usize) -> Option<(usize, usize)> {
    match &heap.cells[value] {
        Cell::Range(lo, hi) => Some((*lo, *hi)),
        _ => None,
    }
}

/// A part of a key matches a scalar: a range when it contains it, and any other when it is equal
/// to it: Lean `partMatches`.
pub fn part_matches(heap: &Heap, part: usize, x: &Sc) -> bool {
    match range_ends(heap, part) {
        Some((lo, hi)) => match (sc_of(heap, lo), sc_of(heap, hi)) {
            (Some(l), Some(h)) => is_le(sc_cmp(&l, x)) && is_lt(sc_cmp(x, &h)),
            _ => false,
        },
        None => match sc_of(heap, part) {
            Some(y) => is_eq(sc_cmp(&y, x)),
            None => false,
        },
    }
}

/// Whether one scalar matches two parts at once, for the parts at one place of two keys (the
/// body of Lean `Conflict`, which asks it of every place, with its own scalar for each).
fn parts_conflict(heap: &Heap, a: usize, b: usize) -> bool {
    match (range_ends(heap, a), range_ends(heap, b)) {
        (None, None) => match (sc_of(heap, a), sc_of(heap, b)) {
            (Some(x), Some(y)) => is_eq(sc_cmp(&x, &y)),
            _ => false,
        },
        (Some(_), None) => match sc_of(heap, b) {
            Some(x) => part_matches(heap, a, &x),
            None => false,
        },
        (None, Some(_)) => match sc_of(heap, a) {
            Some(x) => part_matches(heap, b, &x),
            None => false,
        },
        (Some((l1, h1)), Some((l2, h2))) => {
            match (
                sc_of(heap, l1),
                sc_of(heap, h1),
                sc_of(heap, l2),
                sc_of(heap, h2),
            ) {
                (Some(a1), Some(b1), Some(a2), Some(b2)) => ranges_overlap(&a1, &b1, &a2, &b2),
                _ => false,
            }
        }
    }
}

/// Whether some scalar x has `l1 <= x < h1` and `l2 <= x < h2`, every comparison being of one
/// kind: the four are of one kind and the greater start is below the lesser end.
fn ranges_overlap(l1: &Sc, h1: &Sc, l2: &Sc, h2: &Sc) -> bool {
    if sc_cmp(l1, h1).is_none() || sc_cmp(l1, l2).is_none() || sc_cmp(l1, h2).is_none() {
        false
    } else {
        let start = if is_le(sc_cmp(l1, l2)) { l2 } else { l1 };
        let end = if is_le(sc_cmp(h1, h2)) { h1 } else { h2 };
        is_lt(sc_cmp(start, end))
    }
}

/// Two keys conflict when there are values that match both: Lean `Conflict`.
pub fn conflict(heap: &Heap, a: &[usize], b: &[usize]) -> bool {
    let mut conflicting = a.len() == b.len();
    let mut i = 0;
    while conflicting && i < a.len() {
        conflicting = parts_conflict(heap, a[i], b[i]);
        i += 1;
    }
    conflicting
}

/// A part that is a range contains no value: Lean `EmptyPart`.
pub fn empty_part(heap: &Heap, part: usize) -> bool {
    match range_ends(heap, part) {
        Some((lo, hi)) => match (sc_of(heap, lo), sc_of(heap, hi)) {
            (Some(l), Some(h)) => !is_lt(sc_cmp(&l, &h)),
            _ => false,
        },
        None => false,
    }
}
