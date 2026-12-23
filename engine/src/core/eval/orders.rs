//! The orders of the operand values of values, and the matching of the parts of keys:
//! Lean `Sc.cmp`, `scOf`, `opCmp`, `orderedRange`, `partMatches`, `Conflict`, `EmptyPart`.

use crate::eval::copies::copy_words;
use crate::eval::heap::Number;
use crate::eval::heap::{mix, mix_number, mix_words, number_view, Cell, Draft, Heap, Measure};
use crate::eval::storage::{Stop, Storage};
use crate::math::orders::{compare_words, Order};
use crate::math::rationals;
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;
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
        Cell::Num(_) => Some(1),
        Cell::Amount(_, Measure::Dimension(_)) => Some(1),
        Cell::Amount(_, Measure::Ratio) => Some(2),
        Cell::Text(_) => Some(3),
        _ => None,
    }
}

/// The number of a value that is a number or an amount of a dimension (`Sc.num`), or of an
/// amount of the ratio (`Sc.ratio`).
fn number_of(heap: &Heap, value: usize, ratio: bool) -> Option<Number> {
    match &heap.cells[value] {
        Cell::Num(x) | Cell::Amount(x, Measure::Dimension(_)) if !ratio => Some(*x),
        Cell::Amount(x, Measure::Ratio) if ratio => Some(*x),
        _ => None,
    }
}

/// The order of the scalar values. A text is compared in place.
pub fn op_cmp(heap: &Heap, a: usize, b: usize) -> Option<Order> {
    match try_op_cmp(&mut Direct, heap, a, b) {
        Ok(order) => order,
        Err(_) => panic!("BUG: direct comparison requires representable products"),
    }
}

pub(super) fn try_op_cmp<M: TableBuffer<u32>>(
    host: &mut M,
    heap: &Heap,
    a: usize,
    b: usize,
) -> Result<Option<Order>, Stop> {
    match (&heap.cells[a], &heap.cells[b]) {
        (Cell::Bool(x), Cell::Bool(y)) => {
            if *x == *y {
                Ok(Some(Order::Equal))
            } else if !*x {
                Ok(Some(Order::Less))
            } else {
                Ok(Some(Order::Greater))
            }
        }
        (Cell::Text(s), Cell::Text(t)) => {
            Ok(Some(compare_texts(heap.words_of(*s), heap.words_of(*t))))
        }
        _ => {
            let ratio = matches!(&heap.cells[a], Cell::Amount(_, Measure::Ratio));
            match (number_of(heap, a, ratio), number_of(heap, b, ratio)) {
                (Some(x), Some(y)) => {
                    let lhs = heap.try_rational(x, host)?;
                    let rhs = heap.try_rational(y, host)?;
                    Ok(Some(rationals::try_compare(host, &lhs, &rhs)?))
                }
                _ => Ok(None),
            }
        }
    }
}

pub(super) fn endpoints(a: usize, b: usize, order: Option<Order>) -> (usize, usize) {
    match order {
        Some(Order::Greater) => (b, a),
        _ => (a, b),
    }
}

/// A range with its ends in order: Lean `orderedRange`.
pub fn ordered_range(heap: &mut Heap, a: usize, b: usize) -> usize {
    let (lo, hi) = endpoints(a, b, op_cmp(heap, a, b));
    heap.intern(Draft::Range(lo, hi))
}

pub(crate) fn try_ordered_range<M: Storage>(
    host: &mut M,
    heap: &mut Heap,
    a: usize,
    b: usize,
) -> Result<usize, Stop> {
    let (lo, hi) = endpoints(a, b, try_op_cmp(host, heap, a, b)?);
    heap.try_range(lo, hi, host)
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
    match try_empty_part(heap, part, &mut Direct) {
        Ok(empty) => empty,
        Err(_) => panic!("BUG: direct comparison of range bounds must complete"),
    }
}

pub(super) fn try_empty_part<M: TableBuffer<u32>>(
    heap: &Heap,
    part: usize,
    host: &mut M,
) -> Result<bool, Stop> {
    Ok(match range_ends(heap, part) {
        Some((lo, hi)) => match (sc_kind(heap, lo), sc_kind(heap, hi)) {
            (Some(_), Some(_)) => !is_lt(try_op_cmp(host, heap, lo, hi)?),
            _ => false,
        },
        None => false,
    })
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
fn goes_after<M: TableBuffer<u32>>(
    heap: &Heap,
    descending: bool,
    a: usize,
    b: usize,
    host: &mut M,
) -> Result<bool, Stop> {
    let order = try_op_cmp(host, heap, a, b)?;
    Ok(if descending {
        matches!(order, Some(Order::Less))
    } else {
        matches!(order, Some(Order::Greater))
    })
}

/// Each pass starts with room for exactly one position per key.
pub(super) fn try_sorted_positions<M: TableBuffer<u32> + TableBuffer<usize>>(
    heap: &Heap,
    descending: bool,
    vs: &[usize],
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let n = vs.len();
    let mut order = host.fresh(n)?;
    let mut i = 0;
    while i < n {
        order.push(i);
        i += 1;
    }
    let mut width = 1;
    loop {
        if width >= n {
            return Ok(order);
        }
        let merged = host.fresh(n)?;
        order = merge_pass(heap, descending, vs, &order, width, merged, host)?;
        width = if width <= n / 2 { width * 2 } else { n };
    }
}

fn merge_pass<M: TableBuffer<u32>>(
    heap: &Heap,
    descending: bool,
    vs: &[usize],
    order: &[usize],
    width: usize,
    mut merged: Vec<usize>,
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let n = vs.len();
    let mut start = 0;
    loop {
        if start >= n {
            return Ok(merged);
        }
        let mid = if n - start > width { start + width } else { n };
        let end = if n - mid > width { mid + width } else { n };
        merged = merge_runs(heap, descending, vs, order, (start, mid, end), merged, host)?;
        start = end;
    }
}

/// Equal keys always take the left position first.
fn merge_runs<M: TableBuffer<u32>>(
    heap: &Heap,
    descending: bool,
    vs: &[usize],
    order: &[usize],
    runs: (usize, usize, usize),
    mut merged: Vec<usize>,
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let (mut a, mid, end) = runs;
    let mut b = mid;
    loop {
        if a >= mid && b >= end {
            return Ok(merged);
        }
        if b == end || (a < mid && !goes_after(heap, descending, vs[order[a]], vs[order[b]], host)?)
        {
            merged.push(order[a]);
            a += 1;
        } else {
            merged.push(order[b]);
            b += 1;
        }
    }
}

/// The hash of the scalar of a value that has one, read in place: values whose scalars are equal
/// (`sc_cmp` is `eq`) share it.
pub fn mix_scalar(heap: &Heap, h: usize, value: usize) -> usize {
    match &heap.cells[value] {
        Cell::Bool(b) => mix(mix(h, 1), *b as usize),
        Cell::Num(x) => mix_number(mix(h, 2), number_view(heap, *x)),
        Cell::Amount(x, Measure::Dimension(_)) => mix_number(mix(h, 2), number_view(heap, *x)),
        Cell::Amount(x, Measure::Ratio) => mix_number(mix(h, 3), number_view(heap, *x)),
        Cell::Text(s) => mix_words(mix(h, 4), heap.words_of(*s)),
        _ => mix(h, 5),
    }
}
