//! The orders of the operand values of values, and the matching of the parts of keys:
//! Lean `Sc.cmp`, `scOf`, `opCmp`, `orderedRange`, `partMatches`, `Conflict`, `EmptyPart`.

use crate::eval::copies::copy_words;
use crate::eval::heap::{
    mix, mix_number, mix_words, number_draft, number_view, Cell, Draft, Heap, Measure,
};
use crate::math::orders::{compare_words, Order};
use crate::math::rationals::{self, Rational};
use crate::math::{biquadratic::Biquadratic, radical_order};
use crate::primitives::{numeric_order, Sc};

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
        (Sc::Radical(_) | Sc::Pair(_), _) | (_, Sc::Radical(_) | Sc::Pair(_)) => {
            numeric_order(a, b)
        }
        (Sc::Num(x), Sc::Num(y)) => Some(rationals::compare(x, y)),
        (Sc::Ratio(x), Sc::Ratio(y)) => Some(rationals::compare(x, y)),
        (Sc::Bool(x), Sc::Bool(y)) => {
            if *x == *y {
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
        Cell::Radical(id, _) => Some(Sc::Radical(Box::new(super::exact::read(heap, *id)))),
        Cell::Pair(id, _) => Some(Sc::Pair(Box::new(super::exact::read_pair(heap, *id)))),
        Cell::Num(x) => Some(Sc::Num(heap.rational(*x))),
        Cell::Amount(x, Measure::Ratio) => Some(Sc::Ratio(heap.rational(*x))),
        Cell::Amount(x, Measure::Dimension(_)) => Some(Sc::Num(heap.rational(*x))),
        Cell::Text(s) => Some(Sc::Text(copy_words(heap.words_of(*s)))),
        _ => None,
    }
}

/// The kind of the scalar of a value: two values of one kind are ordered (`sc_cmp` is some), and
/// two of different kinds are not. None for a value that has no scalar.
pub fn sc_kind(heap: &Heap, value: usize) -> Option<usize> {
    match &heap.cells[value] {
        Cell::Bool(_) => Some(0),
        Cell::Num(_) | Cell::Radical(_, _) | Cell::Pair(_, _) => Some(1),
        Cell::Amount(_, Measure::Dimension(_)) => Some(1),
        Cell::Amount(_, Measure::Ratio) => Some(2),
        Cell::Text(_) => Some(3),
        _ => None,
    }
}

/// The number of a value that is a number or an amount of a dimension (`Sc.num`), or of an
/// amount of the ratio (`Sc.ratio`).
fn number_of(heap: &Heap, value: usize, ratio: bool) -> Option<Rational> {
    match &heap.cells[value] {
        Cell::Num(x) => {
            if ratio {
                None
            } else {
                Some(heap.rational(*x))
            }
        }
        Cell::Amount(x, Measure::Dimension(_)) => {
            if ratio {
                None
            } else {
                Some(heap.rational(*x))
            }
        }
        Cell::Amount(x, Measure::Ratio) => {
            if ratio {
                Some(heap.rational(*x))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn compare_numbers(heap: &Heap, a: usize, b: usize) -> Option<Order> {
    let ratio = matches!(&heap.cells[a], Cell::Amount(_, Measure::Ratio));
    match (number_of(heap, a, ratio), number_of(heap, b, ratio)) {
        (Some(x), Some(y)) => Some(rationals::compare(&x, &y)),
        _ => None,
    }
}

fn compare_symbolic(heap: &Heap, a: usize, b: usize) -> Option<Order> {
    match (sc_of(heap, a), sc_of(heap, b)) {
        (Some(x), Some(y)) => sc_cmp(&x, &y),
        _ => None,
    }
}

/// The order of the operand values of two values, read in place (a text is not copied): Lean
/// `opCmp`.
pub fn op_cmp(heap: &Heap, a: usize, b: usize) -> Option<Order> {
    match (&heap.cells[a], &heap.cells[b]) {
        (Cell::Radical(_, _) | Cell::Pair(_, _), _)
        | (_, Cell::Radical(_, _) | Cell::Pair(_, _)) => compare_symbolic(heap, a, b),
        (Cell::Bool(x), Cell::Bool(y)) => {
            if *x == *y {
                Some(Order::Equal)
            } else if !*x {
                Some(Order::Less)
            } else {
                Some(Order::Greater)
            }
        }
        (Cell::Text(s), Cell::Text(t)) => Some(compare_texts(heap.words_of(*s), heap.words_of(*t))),
        _ => compare_numbers(heap, a, b),
    }
}

/// A range with its ends in order: Lean `orderedRange`.
pub fn ordered_range(heap: &mut Heap, a: usize, b: usize) -> usize {
    match op_cmp(heap, a, b) {
        Some(Order::Greater) => heap.intern(Draft::Range(b, a)),
        _ => heap.intern(Draft::Range(a, b)),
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

/// Whether the values are all of one kind of scalar (`sc_kind`), so that any two are ordered by
/// `op_cmp` and the order is total. The empty list is of one kind.
pub fn of_one_kind(heap: &Heap, vs: &[usize]) -> bool {
    let first = if vs.is_empty() {
        None
    } else {
        sc_kind(heap, vs[0])
    };
    match first {
        None => vs.is_empty(),
        Some(k) => {
            let mut same = true;
            let mut i = 1;
            while same && i < vs.len() {
                same = match sc_kind(heap, vs[i]) {
                    Some(j) => j == k,
                    None => false,
                };
                i += 1;
            }
            same
        }
    }
}

/// Whether the value `a` goes after the value `b` in an order ascending or descending by their
/// scalars.
fn goes_after(heap: &Heap, descending: bool, a: usize, b: usize) -> bool {
    let order = op_cmp(heap, a, b);
    if descending {
        matches!(order, Some(Order::Less))
    } else {
        matches!(order, Some(Order::Greater))
    }
}

/// The positions of values of one kind (`of_one_kind`), ordered ascending or descending by their
/// scalars, equal ones keeping their order: a stable merge sort from runs of one, without
/// recursion. A run is merged with the run after it by taking the position of the later run only
/// when the value of the earlier one goes after it.
pub fn sorted_positions(heap: &Heap, descending: bool, vs: &[usize]) -> Vec<usize> {
    let n = vs.len();
    let mut order = Vec::new();
    let mut i = 0;
    while i < n {
        order.push(i);
        i += 1;
    }
    let mut width = 1;
    while width < n {
        let mut merged = Vec::new();
        let mut start = 0;
        while start < n {
            let mid = if n - start > width { start + width } else { n };
            let end = if n - mid > width { mid + width } else { n };
            let mut a = start;
            let mut b = mid;
            while a < mid || b < end {
                if b == end
                    || (a < mid && !goes_after(heap, descending, vs[order[a]], vs[order[b]]))
                {
                    merged.push(order[a]);
                    a += 1;
                } else {
                    merged.push(order[b]);
                    b += 1;
                }
            }
            start = end;
        }
        order = merged;
        width = if width <= n / 2 { width * 2 } else { n };
    }
    order
}

fn mix_symbolic(h: usize, x: &Biquadratic) -> usize {
    let (constant, spread) = radical_order::key(x);
    let hash = mix_number(mix(h, 2), number_draft(&constant));
    if rationals::is_zero(&spread) {
        hash
    } else {
        mix_number(hash, number_draft(&spread))
    }
}

/// The hash of the scalar of a value that has one, read in place: values whose scalars are equal
/// (`sc_cmp` is `eq`) share it.
pub fn mix_scalar(heap: &Heap, h: usize, value: usize) -> usize {
    match &heap.cells[value] {
        Cell::Bool(b) => mix(mix(h, 1), *b as usize),
        Cell::Radical(x, _) => {
            mix_symbolic(h, &radical_order::single(&super::exact::read(heap, *x)))
        }
        Cell::Pair(x, _) => mix_symbolic(h, &super::exact::read_pair(heap, *x)),
        Cell::Num(x) => mix_number(mix(h, 2), number_view(heap, *x)),
        Cell::Amount(x, Measure::Dimension(_)) => mix_number(mix(h, 2), number_view(heap, *x)),
        Cell::Amount(x, Measure::Ratio) => mix_number(mix(h, 3), number_view(heap, *x)),
        Cell::Text(s) => mix_words(mix(h, 4), heap.words_of(*s)),
        _ => mix(h, 5),
    }
}
