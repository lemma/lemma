//! Units: the product of the sizes of units to their exponents, the
//! value of a unit and of a supplied amount, the size of a unit. Lean `unitProduct`,
//! `suppliedProduct`, `unitOut`, `suppliedOut`, `sizeOut`, `sizePlaces`.

use crate::eval::cells::{instance_of_value, make_frame, num_of};
use crate::eval::context::Ctx;
use crate::eval::copies::copy_dimension;
use crate::eval::heap::{Cell, Heap, Req};
use crate::eval::outcome::{Outcome, Place};
use crate::eval::outcomes::raise;
use crate::ir::syntax::{Meas, Op};
use crate::math::rationals::{self, Exact, Rational};

/// The product of the sizes, or the primitive that fails first (its cause is `beyondExact`).
pub enum Product {
    Done(Rational),
    Fails(Op),
}

/// The product of the sizes of units to their exponents, from the accumulator, in the order of
/// the factors: Lean `unitProduct`. Every size is greater than zero.
pub fn unit_product(acc: Rational, sizes: &[Rational], exponents: &[i64]) -> Product {
    let mut acc = acc;
    let mut failed = None;
    let mut i = 0;
    while failed.is_none() && i < sizes.len() {
        match rationals::power(&sizes[i], &rationals::from_i64(exponents[i])) {
            Exact::TooLarge => failed = Some(Op::Pow),
            Exact::Value(p) => match rationals::multiply(&acc, &p) {
                Exact::TooLarge => failed = Some(Op::Mul),
                Exact::Value(next) => acc = next,
            },
        }
        i += 1;
    }
    match failed {
        Some(op) => Product::Fails(op),
        None => Product::Done(acc),
    }
}

/// `n` times the finished product of the sizes, by the primitive `mul`: Lean `suppliedProduct`.
pub fn supplied_product(n: &Rational, sizes: &[Rational], exponents: &[i64]) -> Product {
    match unit_product(rationals::one(), sizes, exponents) {
        Product::Fails(op) => Product::Fails(op),
        Product::Done(p) => match rationals::multiply(n, &p) {
            Exact::Value(x) => Product::Done(x),
            Exact::TooLarge => Product::Fails(Op::Mul),
        },
    }
}

/// The sizes that values are, when there are as many as exponents and each is greater than zero.
fn sizes_of(heap: &Heap, vs: &[usize], count: usize) -> Option<Vec<Rational>> {
    let mut sizes = Vec::new();
    let mut ok = vs.len() == count;
    let mut i = 0;
    while ok && i < vs.len() {
        match num_of(heap, vs[i]) {
            Some(q) => {
                if rationals::is_zero(&q) || rationals::is_negative(&q) {
                    ok = false;
                } else {
                    sizes.push(q);
                }
            }
            None => ok = false,
        }
        i += 1;
    }
    if ok {
        Some(sizes)
    } else {
        None
    }
}

/// The product of the sizes of units to their exponents, in an amount of the dimension:
/// Lean `unitOut`. `vs` are the sizes, one for each exponent.
pub fn unit_out(
    ctx: &Ctx,
    heap: &mut Heap,
    frame: usize,
    exponents: &[i64],
    dimension: &[(usize, i64)],
    vs: &[usize],
) -> Option<Outcome> {
    match sizes_of(heap, vs, exponents.len()) {
        None => None,
        Some(sizes) => match unit_product(rationals::one(), &sizes, exponents) {
            Product::Done(p) => {
                let v = heap.intern(Cell::Amount(p, Meas::Dimension(copy_dimension(dimension))));
                Some(Outcome::Val(v))
            }
            Product::Fails(op) => Some(raise(ctx, heap, frame, Req::WithinExactLimit(op))),
        },
    }
}

/// A supplied amount: the number times the product of the sizes: Lean `suppliedOut`.
pub fn supplied_out(
    ctx: &Ctx,
    heap: &mut Heap,
    frame: usize,
    n: &Rational,
    exponents: &[i64],
    dimension: &[(usize, i64)],
    vs: &[usize],
) -> Option<Outcome> {
    match sizes_of(heap, vs, exponents.len()) {
        None => None,
        Some(sizes) => match supplied_product(n, &sizes, exponents) {
            Product::Done(p) => {
                let m = if exponents.is_empty() {
                    Meas::Ratio
                } else {
                    Meas::Dimension(copy_dimension(dimension))
                };
                let v = heap.intern(Cell::Amount(p, m));
                Some(Outcome::Val(v))
            }
            Product::Fails(op) => Some(raise(ctx, heap, frame, Req::WithinExactLimit(op))),
        },
    }
}

/// The size of a unit in an instance, from the outcome of its row in the table: Lean
/// `sizeOut`. A value that is no number is no size.
pub fn size_out(
    ctx: &Ctx,
    heap: &mut Heap,
    frame: usize,
    measure: usize,
    unit: usize,
    outcome: &Outcome,
) -> Option<Outcome> {
    match outcome {
        Outcome::Violation(sources) => {
            let mut copy = Vec::new();
            let mut i = 0;
            while i < sources.len() {
                copy.push(sources[i]);
                i += 1;
            }
            Some(Outcome::Violation(copy))
        }
        Outcome::Val(v) => match num_of(heap, *v) {
            Some(q) => {
                if rationals::is_zero(&q) || rationals::is_negative(&q) {
                    Some(raise(
                        ctx,
                        heap,
                        frame,
                        Req::ScalePositive(measure, unit, q),
                    ))
                } else {
                    Some(Outcome::Val(*v))
                }
            }
            None => None,
        },
    }
}

/// The place of the size of a unit, in the instance that an outcome is, if it is one.
fn size_place(ctx: &Ctx, heap: &mut Heap, name: (usize, usize), o: &Outcome) -> Option<Place> {
    match o {
        Outcome::Val(v) => match instance_of_value(heap, *v) {
            Some(j) => {
                let frame = make_frame(heap, j, None);
                Some(Place {
                    frame,
                    expr: ctx.size_of_expr(name.0, name.1),
                })
            }
            None => None,
        },
        Outcome::Violation(_) => None,
    }
}

/// The places of the sizes of the units named, in the instances that are values among the
/// outcomes of the operands, in order: Lean `sizePlaces`.
pub fn size_places(
    ctx: &Ctx,
    heap: &mut Heap,
    names: &[(usize, usize)],
    os: &[Outcome],
) -> Vec<Place> {
    let mut places = Vec::new();
    let mut i = 0;
    while i < names.len() && i < os.len() {
        if let Some(p) = size_place(ctx, heap, names[i], &os[i]) {
            places.push(p);
        }
        i += 1;
    }
    places
}

/// Whether a frame is the size frame of its instance: no binder and no owner (Lean
/// `Φ = Φ.instance.sizeFrame`).
pub fn is_size_frame(heap: &Heap, frame: usize) -> bool {
    crate::eval::cells::frame_is_bare(heap, frame)
        && crate::eval::cells::frame_owner(heap, frame).is_none()
}
