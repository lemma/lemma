//! The pure parts of the rules of ranges and lists: Lean `rangeOut`,
//! `endOut`, `memberOut`, `appendOut`, `keep`, `insertStable`, `sortThunks`, `foldOut`, `sumOut`,
//! `productOut`, `topOut`, `zeroOf`. A value is the id of a heap cell; `None` is the case in
//! which the Lean definition is `none` (a typed program never reaches it).

use crate::eval::cells::{as_list, as_list_prefix, is_bool_value, list_len, value_bool};
use crate::eval::context::Ctx;
use crate::eval::copies::{copy_dimension, copy_tail, two_ids};
use crate::eval::heap::{Cell, Heap, Req};
use crate::eval::orders::{op_cmp, ordered_range};
use crate::eval::outcome::Outcome;
use crate::eval::outcomes::{apply_primitive, raise, Primitive};
use crate::ir::syntax::{Elem, Meas, Op};
use crate::math::naturals;
use crate::math::orders::Order;
use crate::math::rationals::{self, Rational};

/// A range of two values: Lean `rangeOut`.
pub fn range_out(heap: &mut Heap, vs: &[usize]) -> Option<Outcome> {
    if vs.len() == 2 {
        Some(Outcome::Val(ordered_range(heap, vs[0], vs[1])))
    } else {
        None
    }
}

/// The end of a range: Lean `endOut`.
pub fn end_out(heap: &Heap, upper: bool, vs: &[usize]) -> Option<Outcome> {
    if vs.len() == 1 {
        match &heap.cells[vs[0]] {
            Cell::Range(lo, hi) => Some(Outcome::Val(if upper { *hi } else { *lo })),
            _ => None,
        }
    } else {
        None
    }
}

/// Whether a value of an operand is in a range: Lean `memberOut`.
pub fn member_out(heap: &mut Heap, vs: &[usize]) -> Option<Outcome> {
    if vs.len() != 2 {
        return None;
    }
    let ends = match &heap.cells[vs[1]] {
        Cell::Range(lo, hi) => Some((*lo, *hi)),
        _ => None,
    };
    match ends {
        None => None,
        Some((lo, hi)) => match (op_cmp(heap, lo, vs[0]), op_cmp(heap, vs[0], hi)) {
            (Some(a), Some(b)) => {
                let holds = !matches!(a, Order::Greater) && matches!(b, Order::Less);
                Some(Outcome::Val(value_bool(heap, holds)))
            }
            _ => None,
        },
    }
}

/// Two lists, one after the other: Lean `appendOut`.
pub fn append_out(heap: &mut Heap, vs: &[usize]) -> Option<Outcome> {
    if vs.len() != 2 {
        return None;
    }
    match as_list(heap, vs[0]) {
        None => None,
        Some(mut x) => match as_list(heap, vs[1]) {
            None => None,
            Some(y) => {
                let mut i = 0;
                while i < y.len() {
                    x.push(y[i]);
                    i += 1;
                }
                Some(Outcome::Val(heap.intern(Cell::List(x))))
            }
        },
    }
}

/// The elements whose condition is true: Lean `keep`.
pub fn keep(heap: &Heap, ts: &[usize], vs: &[usize]) -> Vec<usize> {
    let mut kept = Vec::new();
    let mut i = 0;
    while i < ts.len() && i < vs.len() {
        if is_bool_value(heap, vs[i], true) {
            kept.push(ts[i]);
        }
        i += 1;
    }
    kept
}

/// The elements ordered by the operand values of their keys, equal keys keeping their order:
/// Lean `sortThunks`, the fold of `insertStable`, which puts an element before the first one
/// that is after it.
pub fn sort_thunks(heap: &Heap, descending: bool, ts: &[usize], ks: &[usize]) -> Vec<usize> {
    let mut sorted_keys: Vec<usize> = Vec::new();
    let mut sorted: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < ts.len() && i < ks.len() {
        let mut at = 0;
        let mut passing = true;
        while passing && at < sorted.len() {
            let order = op_cmp(heap, sorted_keys[at], ks[i]);
            let after = if descending {
                matches!(order, Some(Order::Less))
            } else {
                matches!(order, Some(Order::Greater))
            };
            if after {
                passing = false;
            } else {
                at += 1;
            }
        }
        if at < sorted.len() {
            sorted_keys.insert(at, ks[i]);
            sorted.insert(at, ts[i]);
        } else {
            sorted_keys.push(ks[i]);
            sorted.push(ts[i]);
        }
        i += 1;
    }
    sorted
}

/// A left fold of a primitive, the first failing step being the outcome: Lean `foldOut`.
pub fn fold_out(
    ctx: &Ctx,
    heap: &mut Heap,
    frame: usize,
    op: Op,
    acc: usize,
    vs: &[usize],
) -> Option<Outcome> {
    let mut acc = acc;
    let mut i = 0;
    while i < vs.len() {
        match apply_primitive(heap, op, &two_ids(acc, vs[i])) {
            Primitive::Value(r) => acc = r,
            Primitive::Fails(req) => return Some(raise(ctx, heap, frame, req)),
            Primitive::Undefined => return None,
        }
        i += 1;
    }
    Some(Outcome::Val(acc))
}

/// The zero of the type of a sum: Lean `zeroOf`.
fn zero_of(heap: &mut Heap, ty: &Elem) -> Option<usize> {
    match ty {
        Elem::Number => Some(heap.intern(Cell::Num(rationals::zero()))),
        Elem::Measure(Meas::Ratio) => {
            Some(heap.intern(Cell::Amount(rationals::zero(), Meas::Ratio)))
        }
        Elem::Measure(Meas::Dimension(d)) => Some(heap.intern(Cell::Amount(
            rationals::zero(),
            Meas::Dimension(copy_dimension(d)),
        ))),
        _ => None,
    }
}

/// A sum: the fold of `add` from the zero of its type: Lean `sumOut`.
pub fn sum_out(
    ctx: &Ctx,
    heap: &mut Heap,
    frame: usize,
    ty: &Elem,
    vs: &[usize],
) -> Option<Outcome> {
    match zero_of(heap, ty) {
        None => None,
        Some(z) => fold_out(ctx, heap, frame, Op::Add, z, vs),
    }
}

/// A product: the fold of `mul`, a violation for an empty list: Lean `productOut`.
pub fn product_out(ctx: &Ctx, heap: &mut Heap, frame: usize, vs: &[usize]) -> Option<Outcome> {
    if vs.is_empty() {
        Some(raise(ctx, heap, frame, Req::ListNotEmpty))
    } else {
        fold_out(ctx, heap, frame, Op::Mul, vs[0], &copy_tail(vs, 1))
    }
}

/// How many elements a number asks for, when it is a whole number of at least zero.
enum Count {
    Not,
    Some(usize),
    More,
}

/// Whether a number is a whole number of at least zero, and how many.
fn count_of(q: &Rational) -> Count {
    if !rationals::is_integer(q) || rationals::is_negative(q) {
        Count::Not
    } else if naturals::limb_count(&q.numerator) <= 2 {
        Count::Some(naturals::low_u64(&q.numerator) as usize)
    } else {
        Count::More
    }
}

/// The first elements, so many as a whole number of at least zero says: Lean `topOut`.
/// The count is read first, and only the thunks that are kept are taken from the list.
pub fn top_out(ctx: &Ctx, heap: &mut Heap, frame: usize, vs: &[usize]) -> Option<Outcome> {
    if vs.len() != 2 {
        return None;
    }
    let q = match &heap.cells[vs[1]] {
        Cell::Num(q) => q.clone(),
        _ => return None,
    };
    match list_len(heap, vs[0]) {
        None => None,
        Some(len) => {
            let wanted = match count_of(&q) {
                Count::Not => return Some(raise(ctx, heap, frame, Req::CountWhole(vs[1]))),
                Count::Some(n) => n,
                Count::More => len,
            };
            let first = as_list_prefix(heap, vs[0], wanted);
            Some(Outcome::Val(heap.intern(Cell::List(first))))
        }
    }
}
