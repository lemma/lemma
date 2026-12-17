//! Units: the product of the sizes of units to their exponents, the
//! value of a unit and of a supplied amount, the size of a unit. Lean `unitProduct`,
//! `suppliedProduct`, `unitOut`, `suppliedOut`, `sizeOut`, `sizePlaces`.

use crate::eval::cells::{instance_of_value, make_frame, num_of, value_of_operand};
use crate::eval::context::Ctx;
use crate::eval::copies::copy_dimension;
use crate::eval::heap::{meas_draft, number_draft, Cell, Draft, Heap, MeasDraft, Requirement};
use crate::eval::orders::sc_of;
use crate::eval::outcome::{Outcome, Place};
use crate::eval::outcomes::{cause_requirement, raise};
use crate::ir::syntax::{Meas, Op};
use crate::math::quadratic;
use crate::math::rationals::{self, Exact, Rational};
use crate::primitives::{self, Applied, Cause, Operand, Sc};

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

enum Scale {
    Value(Operand),
    Failed(Op, Cause),
}

macro_rules! scale_value {
    ($calculation:expr) => {
        match $calculation {
            Scale::Value(value) => value,
            Scale::Failed(op, cause) => return Scale::Failed(op, cause),
        }
    };
}

fn scale_op(op: Op, a: &Operand, b: &Operand) -> Scale {
    match primitives::binary(op, a, b) {
        Applied::Done(v) => Scale::Value(v),
        Applied::Fault(c) => Scale::Failed(op, c),
        Applied::Undefined => panic!("BUG: unit factors are numbers"),
    }
}

fn scalar(n: Rational) -> Operand {
    Operand {
        sc: Sc::Num(n),
        dimension: Vec::new(),
    }
}

/// Exponentiation by squaring keeps the number of arithmetic steps logarithmic.
/// The scale operands are dimensionless until the complete product is known.
fn scale_power(mut acc: Operand, mut factor: Operand, mut power: i64) -> Scale {
    if power < 0 {
        factor = scale_value!(scale_op(Op::Div, &scalar(rationals::one()), &factor));
    }
    while power != 0 {
        if power % 2 != 0 {
            acc = scale_value!(scale_op(Op::Mul, &acc, &factor));
        }
        power /= 2;
        if power != 0 {
            factor = scale_value!(scale_op(Op::Mul, &factor, &factor));
        }
    }
    Scale::Value(acc)
}

fn scale_product(heap: &Heap, vs: &[usize], exponents: &[i64], n: Option<&Rational>) -> Scale {
    let mut acc = scalar(rationals::one());
    let mut i = 0;
    while i < vs.len() {
        let factor = Operand {
            sc: sc_of(heap, vs[i]).expect("BUG: a unit scale has a numeric operand"),
            dimension: Vec::new(),
        };
        acc = scale_value!(scale_power(acc, factor, exponents[i]));
        i += 1;
    }
    match n {
        Some(q) => scale_op(Op::Mul, &scalar(q.clone()), &acc),
        None => Scale::Value(acc),
    }
}

/// A unit product is an amount even when its dimensions cancel.
fn store_scale(heap: &mut Heap, x: Operand) -> usize {
    match x.sc {
        Sc::Num(q) => heap.intern(Draft::Amount(
            number_draft(&q),
            MeasDraft::Dimension(&x.dimension),
        )),
        _ => value_of_operand(heap, x),
    }
}

fn exact_amount(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    exponents: &[i64],
    dimension: &[(usize, i64)],
    vs: &[usize],
    n: Option<&Rational>,
) -> Option<Outcome> {
    if vs.len() != exponents.len() {
        return None;
    }
    let mut i = 0;
    while i < vs.len() {
        if matches!(heap.cells[vs[i]], Cell::Radical(..) | Cell::Pair(..)) {
            return match scale_product(heap, vs, exponents, n) {
                Scale::Value(mut x) => {
                    x.dimension = copy_dimension(dimension);
                    Some(Outcome::Val(store_scale(heap, x)))
                }
                Scale::Failed(op, cause) => {
                    let requirement = cause_requirement(heap, op, vs, cause);
                    Some(raise(ctx, heap, frame, requirement))
                }
            };
        }
        i += 1;
    }
    None
}

/// The product of the sizes of units to their exponents, in an amount of the dimension:
/// Lean `unitOut`. `vs` are the sizes, one for each exponent.
pub fn unit_out(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    exponents: &[i64],
    dimension: &[(usize, i64)],
    vs: &[usize],
) -> Option<Outcome> {
    match sizes_of(heap, vs, exponents.len()) {
        None => exact_amount(ctx, heap, frame, exponents, dimension, vs, None),
        Some(sizes) => match unit_product(rationals::one(), &sizes, exponents) {
            Product::Done(p) => {
                let v = heap.intern(Draft::Amount(
                    number_draft(&p),
                    MeasDraft::Dimension(dimension),
                ));
                Some(Outcome::Val(v))
            }
            Product::Fails(op) => Some(raise(ctx, heap, frame, Requirement::WithinExactLimit(op))),
        },
    }
}

/// A supplied amount: the number times the product of the sizes: Lean `suppliedOut`.
pub fn supplied_out(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    n: &Rational,
    exponents: &[i64],
    dimension: &[(usize, i64)],
    vs: &[usize],
) -> Option<Outcome> {
    match sizes_of(heap, vs, exponents.len()) {
        None => exact_amount(ctx, heap, frame, exponents, dimension, vs, Some(n)),
        Some(sizes) => match supplied_product(n, &sizes, exponents) {
            Product::Done(p) => {
                let m = if exponents.is_empty() {
                    Meas::Ratio
                } else {
                    Meas::Dimension(copy_dimension(dimension))
                };
                let v = heap.intern(Draft::Amount(number_draft(&p), meas_draft(&m)));
                Some(Outcome::Val(v))
            }
            Product::Fails(op) => Some(raise(ctx, heap, frame, Requirement::WithinExactLimit(op))),
        },
    }
}

/// The size of a unit in an instance, from the outcome of its row in the table: Lean
/// `sizeOut`. A value that is no number is no size.
pub fn size_out(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    measure: usize,
    unit: usize,
    outcome: &Outcome,
) -> Option<Outcome> {
    match outcome {
        Outcome::Violation(v) => Some(Outcome::Violation(*v)),
        Outcome::Val(v) => {
            let positive = match heap.cells[*v] {
                Cell::Radical(id, _) => {
                    let a = super::exact::read(heap, id);
                    let zero = quadratic::rational(rationals::zero(), &a);
                    match quadratic::less_or_equal(&a, zero) {
                        Some(true) => Some(false),
                        Some(false) => Some(true),
                        None => None,
                    }
                }
                Cell::Pair(..) => None,
                _ => {
                    return match num_of(heap, *v) {
                        Some(q) => {
                            if rationals::is_zero(&q) || rationals::is_negative(&q) {
                                Some(raise(
                                    ctx,
                                    heap,
                                    frame,
                                    Requirement::ScalePositive(measure, unit, q),
                                ))
                            } else {
                                Some(Outcome::Val(*v))
                            }
                        }
                        None => None,
                    }
                }
            };
            match positive {
                Some(true) => Some(Outcome::Val(*v)),
                Some(false) => Some(raise(
                    ctx,
                    heap,
                    frame,
                    Requirement::ExactScalePositive(measure, unit, *v),
                )),
                None => Some(raise(
                    ctx,
                    heap,
                    frame,
                    Requirement::PrecisionEnough(Op::Gt, super::copies::one_id(*v)),
                )),
            }
        }
    }
}

/// The place of the size of a unit, in the instance that an outcome is, if it is one.
fn size_place(ctx: Ctx, heap: &mut Heap, name: (usize, usize), o: &Outcome) -> Option<Place> {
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
    ctx: Ctx,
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::heap::Measure;

    #[test]
    fn exact_product_uses_magnitudes_even_for_large_derived_dimensions() {
        let mut heap = Heap::new();
        let base = value_of_operand(
            &mut heap,
            Operand {
                sc: Sc::Num(rationals::one()),
                dimension: vec![(0, 1 << 40)],
            },
        );
        let root = value_of_operand(
            &mut heap,
            Operand {
                sc: Sc::Radical(Box::new(
                    quadratic::root(rationals::from_i64(2)).expect("positive root"),
                )),
                dimension: vec![(1, 1)],
            },
        );
        let result = scale_product(&heap, &[base, base, root], &[1 << 23, -(1 << 23), 2], None);
        let Scale::Value(Operand {
            sc: Sc::Num(q),
            dimension,
        }) = result
        else {
            panic!("the two equal scales cancel and the square root is squared");
        };
        assert!(dimension.is_empty());
        assert!(rationals::same(&q, &rationals::from_i64(2)));
        let id = store_scale(
            &mut heap,
            Operand {
                sc: Sc::Num(q),
                dimension,
            },
        );
        assert!(matches!(
            heap.cells[id],
            Cell::Amount(_, Measure::Dimension(_))
        ));
    }
}
