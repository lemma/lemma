//! The primitives on values: `Op.apply` of `Specification/Ir/Primitives.lean`.
//!
//! A primitive reads the operand values: an amount of a dimension as a number, an amount of the
//! ratio as a ratio. What it gives is a value or the cause that there is none. It knows no
//! place. Each case follows the Lean definition, in the same order.
//!
//! A dimension is a sorted `Vec` of measures and exponents without exponent 0. The Lean
//! exponents are unbounded; here they are `i64`. Where a sum, a difference or a multiple of
//! exponents leaves `i64`, the Lean exponent is outside plus or minus 2^40 and the result is
//! `Undefined`. A cause never needs a dimension, so an overflow never hides a cause.

use crate::ir::syntax::{same_dimension, Op};
use crate::math::approximate;
use crate::math::approximate::Approximation;
use crate::math::biquadratic::{self, Biquadratic};
use crate::math::naturals;
use crate::math::orders::{is_greater, is_less, Order};
use crate::math::quadratic::{self, Quadratic, SquareRoot};
use crate::math::rationals::{Exact, Rational};
use crate::math::{radical_order, rationals};

/// What a primitive reads (Lean `Sc`).
pub enum Sc {
    Bool(bool),
    Num(Rational),
    Radical(Box<Quadratic>),
    Pair(Box<Biquadratic>),
    Ratio(Rational),
    Text(Vec<u32>),
}

/// What a primitive reads of a value (Lean `view`): the dimension is sorted by measure, with no
/// exponent 0, and empty for what is not an amount of a dimension.
pub struct Operand {
    pub sc: Sc,
    pub dimension: Vec<(usize, i64)>,
}

/// The cause that a primitive has no value (Lean `Cause`).
pub enum Cause {
    BeyondExact,
    DivisionByZero,
    StepNotPositive(Operand),
    OutsideDomain,
    PrecisionNotEnough,
}

/// What a primitive gives: a value (`make sc dimension`), a cause, or nothing where it has no
/// meaning (Lean `Op.apply` is `none`).
pub enum Applied {
    Done(Operand),
    Fault(Cause),
    Undefined,
}

/// The kind of scalar that a result is.
#[derive(Clone, Copy)]
enum Kind {
    Num,
    Ratio,
}

/// How a quotient is rounded to a whole multiple of a step.
#[derive(Clone, Copy)]
enum Rounding {
    Nearest,
    Down,
    Up,
}

/// A copy of a dimension.
fn copied(d: &[(usize, i64)]) -> Vec<(usize, i64)> {
    let mut copy = Vec::new();
    let mut i = 0;
    while i < d.len() {
        copy.push(d[i]);
        i += 1;
    }
    copy
}

/// The exponent, or its opposite, or none when that leaves `i64`.
fn signed(exponent: i64, negate: bool) -> Option<i64> {
    if negate {
        if exponent == i64::MIN {
            None
        } else {
            Some(-exponent)
        }
    } else {
        Some(exponent)
    }
}

/// The sum of two exponents, none when it leaves `i64`.
fn sum_exponents(a: i64, b: i64) -> Option<i64> {
    let sum = a as i128 + b as i128;
    if sum >= i64::MIN as i128 && sum <= i64::MAX as i128 {
        Some(sum as i64)
    } else {
        None
    }
}

/// An exponent multiplied by a whole number, none when it leaves `i64`.
fn scale_exponent(a: i64, n: i64) -> Option<i64> {
    let product = a as i128 * n as i128;
    if product >= i64::MIN as i128 && product <= i64::MAX as i128 {
        Some(product as i64)
    } else {
        None
    }
}

/// The dimension of the first with that of the second added, or subtracted, or none when an
/// exponent leaves `i64`.
fn combined(a: &[(usize, i64)], b: &[(usize, i64)], subtract: bool) -> Option<Vec<(usize, i64)>> {
    let mut out = Vec::new();
    let mut fits = true;
    let mut i = 0;
    let mut j = 0;
    while fits && (i < a.len() || j < b.len()) {
        if j >= b.len() || (i < a.len() && a[i].0 < b[j].0) {
            out.push(a[i]);
            i += 1;
        } else if i >= a.len() || b[j].0 < a[i].0 {
            match signed(b[j].1, subtract) {
                Some(e) => out.push((b[j].0, e)),
                None => fits = false,
            }
            j += 1;
        } else {
            let sum = match signed(b[j].1, subtract) {
                Some(e) => sum_exponents(a[i].1, e),
                None => None,
            };
            match sum {
                Some(0) => {}
                Some(e) => out.push((a[i].0, e)),
                None => fits = false,
            }
            i += 1;
            j += 1;
        }
    }
    if fits {
        Some(out)
    } else {
        None
    }
}

/// The sum of two dimensions.
fn dimension_sum(a: &[(usize, i64)], b: &[(usize, i64)]) -> Option<Vec<(usize, i64)>> {
    combined(a, b, false)
}

/// The difference of two dimensions.
fn dimension_difference(a: &[(usize, i64)], b: &[(usize, i64)]) -> Option<Vec<(usize, i64)>> {
    combined(a, b, true)
}

/// A dimension multiplied by a whole number, or none when an exponent leaves `i64`.
fn dimension_scaled(d: &[(usize, i64)], n: i64) -> Option<Vec<(usize, i64)>> {
    let mut out = Vec::new();
    let mut fits = true;
    let mut i = 0;
    if n != 0 {
        while fits && i < d.len() {
            match scale_exponent(d[i].1, n) {
                Some(e) => out.push((d[i].0, e)),
                None => fits = false,
            }
            i += 1;
        }
    }
    if fits {
        Some(out)
    } else {
        None
    }
}

/// A whole number as an `i64`, none when it does not fit.
fn small_integer(a: &Rational) -> Option<i64> {
    match rationals::small_integer(a) {
        Some(n) => {
            if n < -9223372036854775808 {
                None
            } else if n <= 9223372036854775807 {
                Some(n as i64)
            } else {
                None
            }
        }
        None => None,
    }
}

/// Two texts are equal.
fn same_text(a: &[u32], b: &[u32]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        same = a[i] == b[i];
        i += 1;
    }
    same
}

/// A scalar of a kind.
fn scalar(k: Kind, q: Rational) -> Sc {
    match k {
        Kind::Num => Sc::Num(q),
        Kind::Ratio => Sc::Ratio(q),
    }
}

/// A scalar and a dimension as a value (Lean `make`), the dimension of a ratio empty.
fn made(k: Kind, q: Rational, d: Vec<(usize, i64)>) -> Applied {
    match k {
        Kind::Num => Applied::Done(Operand {
            sc: Sc::Num(q),
            dimension: d,
        }),
        Kind::Ratio => Applied::Done(Operand {
            sc: Sc::Ratio(q),
            dimension: Vec::new(),
        }),
    }
}

/// A truth value.
fn holds(b: bool) -> Applied {
    Applied::Done(Operand {
        sc: Sc::Bool(b),
        dimension: Vec::new(),
    })
}

/// A number of no dimension.
fn plain(q: Rational) -> Applied {
    made(Kind::Num, q, Vec::new())
}

/// A number or a ratio within the limit, or the cause that it is beyond (Lean `exact`). The
/// dimension is none where it left `i64`, which only matters when there is a value.
fn exact(k: Kind, d: Option<Vec<(usize, i64)>>, x: Exact) -> Applied {
    match x {
        Exact::TooLarge => Applied::Fault(Cause::BeyondExact),
        Exact::Value(q) => match d {
            None => Applied::Undefined,
            Some(d) => made(k, q, d),
        },
    }
}

/// The cause of a divisor that is zero.
fn by_zero() -> Applied {
    Applied::Fault(Cause::DivisionByZero)
}

/// A quotient, or the cause of a divisor that is zero (Lean `divided` of `a / b`).
fn quotient(k: Kind, d: Option<Vec<(usize, i64)>>, a: &Rational, b: &Rational) -> Applied {
    if rationals::is_zero(b) {
        by_zero()
    } else {
        exact(k, d, rationals::divide(a, b))
    }
}

/// A remainder, or the cause of a divisor that is zero (Lean `divided` of `a - b * floor(a / b)`).
fn remainder(a: &Rational, b: &Rational) -> Applied {
    if rationals::is_zero(b) {
        by_zero()
    } else {
        exact(Kind::Num, Some(Vec::new()), rationals::modulo(a, b))
    }
}

/// A whole multiple of a step, or the cause of a step that is not greater than zero (Lean
/// `stepped`): the cause carries the step as the operand `make (k step) d`.
fn stepped(
    k: Kind,
    d: &[(usize, i64)],
    rounding: Rounding,
    a: &Rational,
    step: &Rational,
) -> Applied {
    if rationals::is_zero(step) || rationals::is_negative(step) {
        let dimension = match k {
            Kind::Num => copied(d),
            Kind::Ratio => Vec::new(),
        };
        Applied::Fault(Cause::StepNotPositive(Operand {
            sc: scalar(k, step.clone()),
            dimension,
        }))
    } else {
        let x = match rounding {
            Rounding::Nearest => rationals::round(a, step),
            Rounding::Down => rationals::floor(a, step),
            Rounding::Up => rationals::ceiling(a, step),
        };
        exact(k, Some(copied(d)), x)
    }
}

/// An approximate function's result: a number or a ratio of no dimension, or its cause.
fn approximated(k: Kind, x: Approximation) -> Applied {
    match x {
        Approximation::Value(q) => made(k, q, Vec::new()),
        Approximation::TooLarge => Applied::Fault(Cause::BeyondExact),
        Approximation::OutsideDomain => Applied::Fault(Cause::OutsideDomain),
        Approximation::DivisionByZero => by_zero(),
        Approximation::NotDecided => Applied::Fault(Cause::PrecisionNotEnough),
    }
}

/// A number to a power that is a number (Lean `powered`): for a plain number the approximate
/// power, and for an amount a whole exponent that multiplies the dimension.
fn powered(a: &Rational, d: &[(usize, i64)], n: &Rational) -> Applied {
    if d.is_empty() {
        approximated(Kind::Num, approximate::power(a, n))
    } else if !rationals::is_integer(n) {
        Applied::Undefined
    } else if rationals::is_zero(a) && rationals::is_negative(n) {
        by_zero()
    } else {
        let scaled = match small_integer(n) {
            Some(m) => dimension_scaled(d, m),
            None => None,
        };
        exact(Kind::Num, scaled, rationals::power(a, n))
    }
}

/// Two numbers are equal.
fn is_equal(order: Order) -> bool {
    matches!(order, Order::Equal)
}

/// The comparison of two numbers or of two ratios.
fn compared(op: Op, order: Order) -> Applied {
    match op {
        Op::Lt => holds(is_less(order)),
        Op::Le => holds(is_less(order) || is_equal(order)),
        Op::Gt => holds(is_greater(order)),
        Op::Ge => holds(is_greater(order) || is_equal(order)),
        Op::Is => holds(is_equal(order)),
        _ => Applied::Undefined,
    }
}

/// A primitive of two numbers that have dimensions.
fn numbers(op: Op, a: &Rational, d: &[(usize, i64)], b: &Rational, e: &[(usize, i64)]) -> Applied {
    match op {
        Op::Add => {
            if same_dimension(d, e) {
                exact(Kind::Num, Some(copied(d)), rationals::add(a, b))
            } else {
                Applied::Undefined
            }
        }
        Op::Sub => {
            if same_dimension(d, e) {
                exact(Kind::Num, Some(copied(d)), rationals::subtract(a, b))
            } else {
                Applied::Undefined
            }
        }
        Op::Mod => remainder(a, b),
        Op::Mul => exact(Kind::Num, dimension_sum(d, e), rationals::multiply(a, b)),
        Op::Div => quotient(Kind::Num, dimension_difference(d, e), a, b),
        Op::Round => stepped_numbers(Rounding::Nearest, a, d, b, e),
        Op::Floor => stepped_numbers(Rounding::Down, a, d, b, e),
        Op::Ceil => stepped_numbers(Rounding::Up, a, d, b, e),
        Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Is => {
            if same_dimension(d, e) {
                compared(op, rationals::compare(a, b))
            } else {
                Applied::Undefined
            }
        }
        Op::Pow => {
            if e.is_empty() {
                powered(a, d, b)
            } else {
                Applied::Undefined
            }
        }
        _ => Applied::Undefined,
    }
}

/// A number rounded to a step of the same dimension.
fn stepped_numbers(
    rounding: Rounding,
    a: &Rational,
    d: &[(usize, i64)],
    step: &Rational,
    e: &[(usize, i64)],
) -> Applied {
    if same_dimension(d, e) {
        stepped(Kind::Num, d, rounding, a, step)
    } else {
        Applied::Undefined
    }
}

/// A primitive of a number with a dimension and a ratio.
fn number_and_ratio(op: Op, a: &Rational, d: &[(usize, i64)], b: &Rational) -> Applied {
    match op {
        Op::Mul => exact(Kind::Num, Some(copied(d)), rationals::multiply(a, b)),
        Op::Div => quotient(Kind::Num, Some(copied(d)), a, b),
        Op::Pow => approximated(Kind::Num, approximate::power(a, b)),
        _ => Applied::Undefined,
    }
}

/// A primitive of a ratio and a number that has a dimension.
fn ratio_and_number(op: Op, a: &Rational, b: &Rational, e: &[(usize, i64)]) -> Applied {
    match op {
        Op::Mul => exact(Kind::Num, Some(copied(e)), rationals::multiply(a, b)),
        Op::Div => {
            if e.is_empty() {
                quotient(Kind::Ratio, Some(Vec::new()), a, b)
            } else {
                Applied::Undefined
            }
        }
        Op::Pow => approximated(Kind::Ratio, approximate::power(a, b)),
        _ => Applied::Undefined,
    }
}

/// A primitive of two ratios.
fn ratios(op: Op, a: &Rational, b: &Rational) -> Applied {
    match op {
        Op::Add => exact(Kind::Ratio, Some(Vec::new()), rationals::add(a, b)),
        Op::Sub => exact(Kind::Ratio, Some(Vec::new()), rationals::subtract(a, b)),
        Op::Mul => exact(Kind::Ratio, Some(Vec::new()), rationals::multiply(a, b)),
        Op::Div => quotient(Kind::Ratio, Some(Vec::new()), a, b),
        Op::Round => stepped(Kind::Ratio, &[], Rounding::Nearest, a, b),
        Op::Floor => stepped(Kind::Ratio, &[], Rounding::Down, a, b),
        Op::Ceil => stepped(Kind::Ratio, &[], Rounding::Up, a, b),
        Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Is => compared(op, rationals::compare(a, b)),
        Op::Pow => approximated(Kind::Ratio, approximate::power(a, b)),
        _ => Applied::Undefined,
    }
}

fn radical(x: Quadratic) -> Applied {
    if rationals::is_zero(&x.coefficient) || rationals::is_zero(quadratic::radicand(&x)) {
        plain(x.constant)
    } else {
        Applied::Done(Operand {
            sc: Sc::Radical(Box::new(x)),
            dimension: Vec::new(),
        })
    }
}

fn pair_result(x: Option<Biquadratic>) -> Applied {
    match x {
        None => Applied::Fault(Cause::PrecisionNotEnough),
        Some(p) => match biquadratic::reduce(&p) {
            Some(q) => radical(q.clone()),
            None => Applied::Done(Operand {
                sc: Sc::Pair(Box::new(p)),
                dimension: Vec::new(),
            }),
        },
    }
}

fn square_root(a: &Rational) -> Applied {
    match quadratic::square_root(a) {
        SquareRoot::Rational(q) => plain(q),
        SquareRoot::Radical(_) => match quadratic::root(a.clone()) {
            Some(q) => radical(q),
            None => panic!("BUG: a classified radical has a nonnegative radicand"),
        },
        SquareRoot::OutsideDomain => Applied::Fault(Cause::OutsideDomain),
    }
}

fn as_pair(x: &Sc) -> Option<Biquadratic> {
    match x {
        Sc::Num(n) => Some(radical_order::single(&Quadratic {
            constant: n.clone(),
            coefficient: rationals::zero(),
            radicand: rationals::zero(),
        })),
        Sc::Radical(q) => Some(radical_order::single(q)),
        Sc::Pair(p) => Some((**p).clone()),
        _ => None,
    }
}

pub(crate) fn numeric_order(a: &Sc, b: &Sc) -> Option<Order> {
    match (as_pair(a), as_pair(b)) {
        (Some(x), Some(y)) => Some(radical_order::compare(&x, &y)),
        _ => None,
    }
}

fn quadratic_binary(op: Op, a: &Quadratic, b: &Quadratic) -> Applied {
    match op {
        Op::Add | Op::Sub | Op::Mul | Op::Div => {
            let other = match quadratic::rebase(b.clone(), a) {
                Some(other) => other,
                None => {
                    return match op {
                        Op::Add => pair_result(biquadratic::pair(a, b, false)),
                        Op::Sub => pair_result(biquadratic::pair(a, b, true)),
                        _ => Applied::Fault(Cause::PrecisionNotEnough),
                    };
                }
            };
            let result = match op {
                Op::Add => quadratic::add(a.clone(), &other),
                Op::Sub => quadratic::subtract(a.clone(), &other),
                Op::Div => quadratic::divide(a.clone(), &other),
                _ => quadratic::multiply(a.clone(), &other),
            };
            match result {
                Some(q) => radical(q),
                None => Applied::Fault(Cause::PrecisionNotEnough),
            }
        }
        _ => Applied::Fault(Cause::PrecisionNotEnough),
    }
}

fn radical_round(op: Op, a: &Quadratic, step: &Rational, dimension: &[(usize, i64)]) -> Applied {
    if rationals::is_negative(step) || rationals::is_zero(step) {
        return Applied::Fault(Cause::StepNotPositive(Operand {
            sc: Sc::Num(step.clone()),
            dimension: copied(dimension),
        }));
    }
    let mode = match op {
        Op::Round => rationals::Rounding::Nearest,
        Op::Floor => rationals::Rounding::Down,
        Op::Ceil => rationals::Rounding::Up,
        _ => panic!("BUG: expected a rounding operator"),
    };
    match quadratic::rounded(a, step, mode) {
        Some(q) => made(Kind::Num, q, copied(dimension)),
        None => Applied::Fault(Cause::PrecisionNotEnough),
    }
}

fn symbolic_binary(op: Op, x: &Operand, y: &Operand) -> Applied {
    if matches!(op, Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Is) {
        return match numeric_order(&x.sc, &y.sc) {
            Some(order) => compared(op, order),
            None => Applied::Undefined,
        };
    }
    if matches!(op, Op::Round | Op::Floor | Op::Ceil) {
        if let (Sc::Radical(a), Sc::Num(step)) = (&x.sc, &y.sc) {
            return radical_round(op, a, step, &x.dimension);
        }
    }
    let result = symbolic_scalars(op, &x.sc, &y.sc);
    match result {
        Applied::Done(mut value) => {
            let dimension = match op {
                Op::Mul => dimension_sum(&x.dimension, &y.dimension),
                Op::Div => dimension_difference(&x.dimension, &y.dimension),
                Op::Add | Op::Sub => Some(copied(&x.dimension)),
                _ => Some(Vec::new()),
            };
            match dimension {
                Some(d) => {
                    value.dimension = d;
                    Applied::Done(value)
                }
                None => Applied::Undefined,
            }
        }
        other => other,
    }
}

fn symbolic_scalars(op: Op, x: &Sc, y: &Sc) -> Applied {
    match (x, y) {
        (Sc::Radical(a), Sc::Radical(b)) => quadratic_binary(op, a, b),
        (Sc::Radical(a), Sc::Num(b)) => {
            if matches!(op, Op::Div) && rationals::is_zero(b) {
                Applied::Fault(Cause::DivisionByZero)
            } else {
                quadratic_binary(op, a, &quadratic::rational(b.clone(), a))
            }
        }
        (Sc::Num(a), Sc::Radical(b)) => quadratic_binary(op, &quadratic::rational(a.clone(), b), b),
        (Sc::Pair(a), Sc::Pair(b)) => match op {
            Op::Mul => pair_result(biquadratic::multiply(a, b)),
            _ => Applied::Fault(Cause::PrecisionNotEnough),
        },
        _ => Applied::Fault(Cause::PrecisionNotEnough),
    }
}

pub(crate) fn texts(op: Op, a: &[u32], b: &[u32]) -> Applied {
    match op {
        Op::Is => holds(same_text(a, b)),
        _ => Applied::Undefined,
    }
}

fn checked_symbolic(op: Op, x: &Operand, y: &Operand) -> Applied {
    match op {
        Op::Mul | Op::Div | Op::Mod | Op::Pow => symbolic_binary(op, x, y),
        Op::Add
        | Op::Sub
        | Op::Round
        | Op::Floor
        | Op::Ceil
        | Op::Lt
        | Op::Le
        | Op::Gt
        | Op::Ge
        | Op::Is => {
            if same_dimension(&x.dimension, &y.dimension) {
                symbolic_binary(op, x, y)
            } else {
                Applied::Undefined
            }
        }
        _ => Applied::Undefined,
    }
}

/// A primitive of two operands.
pub(crate) fn binary(op: Op, x: &Operand, y: &Operand) -> Applied {
    match (&x.sc, &y.sc) {
        (Sc::Radical(_) | Sc::Pair(_), Sc::Num(_) | Sc::Radical(_) | Sc::Pair(_))
        | (Sc::Num(_), Sc::Radical(_) | Sc::Pair(_)) => checked_symbolic(op, x, y),
        (Sc::Radical(_) | Sc::Pair(_), Sc::Ratio(_))
        | (Sc::Ratio(_), Sc::Radical(_) | Sc::Pair(_)) => Applied::Fault(Cause::PrecisionNotEnough),
        (Sc::Num(a), Sc::Num(b)) => numbers(op, a, &x.dimension, b, &y.dimension),
        (Sc::Num(a), Sc::Ratio(b)) => number_and_ratio(op, a, &x.dimension, b),
        (Sc::Ratio(a), Sc::Num(b)) => ratio_and_number(op, a, b, &y.dimension),
        (Sc::Ratio(a), Sc::Ratio(b)) => ratios(op, a, b),
        (Sc::Bool(a), Sc::Bool(b)) => match op {
            Op::Is => holds(*a == *b),
            _ => Applied::Undefined,
        },
        (Sc::Text(a), Sc::Text(b)) => texts(op, a, b),
        _ => Applied::Undefined,
    }
}

/// An approximate function of a number.
fn function(op: Op, a: &Rational) -> Applied {
    match op {
        Op::Sqrt => square_root(a),
        Op::Sin => approximated(Kind::Num, approximate::sin(a)),
        Op::Cos => approximated(Kind::Num, approximate::cos(a)),
        Op::Tan => approximated(Kind::Num, approximate::tan(a)),
        Op::Asin => approximated(Kind::Num, approximate::asin(a)),
        Op::Acos => approximated(Kind::Num, approximate::acos(a)),
        Op::Atan => approximated(Kind::Num, approximate::atan(a)),
        Op::Log => approximated(Kind::Num, approximate::log(a)),
        Op::Exp => approximated(Kind::Num, approximate::exp(a)),
        _ => Applied::Undefined,
    }
}

/// A primitive of one number that has a dimension.
fn number(op: Op, a: &Rational, d: &[(usize, i64)]) -> Applied {
    let one = rationals::one();
    match op {
        Op::Abs => made(Kind::Num, rationals::absolute(a), copied(d)),
        Op::Round => stepped(Kind::Num, d, Rounding::Nearest, a, &one),
        Op::Floor => stepped(Kind::Num, d, Rounding::Down, a, &one),
        Op::Ceil => stepped(Kind::Num, d, Rounding::Up, a, &one),
        Op::ToRatio => {
            if d.is_empty() {
                made(Kind::Ratio, a.clone(), Vec::new())
            } else {
                Applied::Undefined
            }
        }
        _ => function(op, a),
    }
}

/// A primitive of one ratio.
fn ratio(op: Op, a: &Rational) -> Applied {
    let one = rationals::one();
    match op {
        Op::Abs => made(Kind::Ratio, rationals::absolute(a), Vec::new()),
        Op::Round => stepped(Kind::Ratio, &[], Rounding::Nearest, a, &one),
        Op::Floor => stepped(Kind::Ratio, &[], Rounding::Down, a, &one),
        Op::Ceil => stepped(Kind::Ratio, &[], Rounding::Up, a, &one),
        Op::ToNumber => plain(a.clone()),
        _ => Applied::Undefined,
    }
}

/// A primitive of one operand.
fn unary(op: Op, x: &Operand) -> Applied {
    match &x.sc {
        Sc::Radical(a) => match op {
            Op::Round | Op::Floor | Op::Ceil => {
                radical_round(op, a, &rationals::one(), &x.dimension)
            }
            _ => Applied::Fault(Cause::PrecisionNotEnough),
        },
        Sc::Pair(_) => Applied::Fault(Cause::PrecisionNotEnough),
        Sc::Num(a) => number(op, a, &x.dimension),
        Sc::Ratio(a) => ratio(op, a),
        Sc::Bool(a) => match op {
            Op::Not => holds(!*a),
            _ => Applied::Undefined,
        },
        Sc::Text(s) => match op {
            Op::TextLength => plain(rationals::whole(false, naturals::from_u64(s.len() as u64))),
            _ => Applied::Undefined,
        },
    }
}

/// A primitive applied to operands (Lean `Op.apply`): nothing where it has no meaning, which an
/// accepted program and request never reach.
pub fn apply(op: Op, operands: &[Operand]) -> Applied {
    if operands.len() == 1 {
        unary(op, &operands[0])
    } else if operands.len() == 2 {
        binary(op, &operands[0], &operands[1])
    } else {
        Applied::Undefined
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::math::naturals::Natural;

    fn q(n: i64, d: u64) -> Rational {
        rationals::ratio(
            n < 0,
            naturals::from_u64(n.unsigned_abs()),
            naturals::from_u64(d),
        )
    }

    fn num(n: i64, d: u64, dimension: &[(usize, i64)]) -> Operand {
        Operand {
            sc: Sc::Num(q(n, d)),
            dimension: copied(dimension),
        }
    }

    fn rat(n: i64, d: u64) -> Operand {
        Operand {
            sc: Sc::Ratio(q(n, d)),
            dimension: Vec::new(),
        }
    }

    fn flag(b: bool) -> Operand {
        Operand {
            sc: Sc::Bool(b),
            dimension: Vec::new(),
        }
    }

    fn text(s: &[u32]) -> Operand {
        Operand {
            sc: Sc::Text(copied_text(s)),
            dimension: Vec::new(),
        }
    }

    fn copied_text(s: &[u32]) -> Vec<u32> {
        let mut v = Vec::new();
        let mut i = 0;
        while i < s.len() {
            v.push(s[i]);
            i += 1;
        }
        v
    }

    fn same(a: &Rational, n: i64, d: u64) -> bool {
        matches!(rationals::compare(a, &q(n, d)), Order::Equal)
    }

    fn is_num(r: &Applied, n: i64, d: u64, dimension: &[(usize, i64)]) -> bool {
        match r {
            Applied::Done(Operand {
                sc: Sc::Num(a),
                dimension: e,
            }) => same(a, n, d) && same_dimension(e, dimension),
            _ => false,
        }
    }

    fn is_ratio(r: &Applied, n: i64, d: u64) -> bool {
        match r {
            Applied::Done(Operand {
                sc: Sc::Ratio(a),
                dimension: e,
            }) => same(a, n, d) && e.is_empty(),
            _ => false,
        }
    }

    fn is_bool(r: &Applied, b: bool) -> bool {
        matches!(r, Applied::Done(Operand { sc: Sc::Bool(c), .. }) if *c == b)
    }

    fn is_fault(r: &Applied, f: fn(&Cause) -> bool) -> bool {
        match r {
            Applied::Fault(c) => f(c),
            _ => false,
        }
    }

    fn beyond(c: &Cause) -> bool {
        matches!(c, Cause::BeyondExact)
    }

    fn by_zero_cause(c: &Cause) -> bool {
        matches!(c, Cause::DivisionByZero)
    }

    fn outside(c: &Cause) -> bool {
        matches!(c, Cause::OutsideDomain)
    }

    fn is_undefined(r: &Applied) -> bool {
        matches!(r, Applied::Undefined)
    }

    fn big() -> Natural {
        naturals::power_of_two(32767)
    }

    fn huge(negative: bool) -> Operand {
        Operand {
            sc: Sc::Num(rationals::whole(negative, big())),
            dimension: Vec::new(),
        }
    }

    const M: &[(usize, i64)] = &[(1, 1)];
    const SQ: &[(usize, i64)] = &[(1, 2)];
    const MS: &[(usize, i64)] = &[(1, 1), (2, -1)];

    fn root_two(dimension: &[(usize, i64)]) -> Operand {
        Operand {
            sc: Sc::Radical(Box::new(quadratic::root(q(2, 1)).expect("positive root"))),
            dimension: copied(dimension),
        }
    }

    #[test]
    fn symbolic_binary_rejects_incompatible_operands() {
        for other in [flag(true), text(&[97])] {
            let root = root_two(&[]);
            assert!(matches!(binary(Op::Add, &root, &other), Applied::Undefined));
            assert!(matches!(binary(Op::Add, &other, &root), Applied::Undefined));
        }
        let root = root_two(M);
        for op in [
            Op::Add,
            Op::Sub,
            Op::Round,
            Op::Floor,
            Op::Ceil,
            Op::Lt,
            Op::Le,
            Op::Gt,
            Op::Ge,
            Op::Is,
        ] {
            for other in [root_two(SQ), num(1, 1, SQ)] {
                assert!(matches!(binary(op, &root, &other), Applied::Undefined));
                assert!(matches!(binary(op, &other, &root), Applied::Undefined));
            }
        }
        assert!(matches!(binary(Op::Sqrt, &root, &root), Applied::Undefined));
        assert!(matches!(
            binary(Op::Round, &root, &root),
            Applied::Fault(Cause::PrecisionNotEnough)
        ));
    }

    #[test]
    fn radical_rounding_preserves_the_measure() {
        for (op, expected) in [(Op::Round, 1), (Op::Floor, 1), (Op::Ceil, 2)] {
            let value = || root_two(MS);
            assert!(is_num(&apply(op, &[value()]), expected, 1, MS));
            assert!(is_num(
                &apply(op, &[value(), num(1, 1, MS)]),
                expected,
                1,
                MS
            ));
            for step in [-1, 0] {
                assert!(matches!(
                    apply(op, &[value(), num(step, 1, MS)]),
                    Applied::Fault(Cause::StepNotPositive(Operand {
                        sc: Sc::Num(q),
                        dimension,
                    })) if same(&q, step, 1) && same_dimension(&dimension, MS)
                ));
            }
        }
    }

    #[test]
    fn add_and_sub() {
        assert!(is_num(
            &apply(Op::Add, &[num(1, 2, M), num(1, 3, M)]),
            5,
            6,
            M
        ));
        assert!(is_num(
            &apply(Op::Sub, &[num(1, 2, &[]), num(1, 3, &[])]),
            1,
            6,
            &[]
        ));
        assert!(is_ratio(&apply(Op::Add, &[rat(1, 2), rat(1, 4)]), 3, 4));
        assert!(is_ratio(&apply(Op::Sub, &[rat(1, 2), rat(3, 4)]), -1, 4));
        assert!(is_undefined(&apply(
            Op::Add,
            &[num(1, 1, M), num(1, 1, SQ)]
        )));
        assert!(is_undefined(&apply(
            Op::Sub,
            &[num(1, 1, M), num(1, 1, &[])]
        )));
        assert!(is_undefined(&apply(Op::Add, &[num(1, 1, &[]), rat(1, 1)])));
        assert!(is_fault(
            &apply(Op::Add, &[huge(false), huge(false)]),
            beyond
        ));
        assert!(is_fault(
            &apply(Op::Sub, &[huge(true), huge(false)]),
            beyond
        ));
    }

    #[test]
    fn multiplication_and_division() {
        assert!(is_num(
            &apply(Op::Mul, &[num(2, 1, M), num(3, 1, M)]),
            6,
            1,
            SQ
        ));
        assert!(is_num(
            &apply(Op::Mul, &[num(2, 1, M), num(3, 1, &[])]),
            6,
            1,
            M
        ));
        assert!(is_num(&apply(Op::Mul, &[num(2, 1, M), rat(1, 2)]), 1, 1, M));
        assert!(is_num(&apply(Op::Mul, &[rat(1, 2), num(2, 1, M)]), 1, 1, M));
        assert!(is_ratio(&apply(Op::Mul, &[rat(1, 2), rat(1, 2)]), 1, 4));
        assert!(is_num(
            &apply(Op::Mul, &[num(1, 1, M), num(1, 1, &[(1, -1)])]),
            1,
            1,
            &[]
        ));
        assert!(is_num(
            &apply(Op::Div, &[num(6, 1, M), num(3, 1, &[(2, 1)])]),
            2,
            1,
            &[(1, 1), (2, -1)]
        ));
        assert!(is_num(
            &apply(Op::Div, &[num(6, 1, M), num(3, 1, M)]),
            2,
            1,
            &[]
        ));
        assert!(is_num(&apply(Op::Div, &[num(6, 1, M), rat(3, 1)]), 2, 1, M));
        assert!(is_ratio(
            &apply(Op::Div, &[rat(6, 1), num(3, 1, &[])]),
            2,
            1
        ));
        assert!(is_ratio(&apply(Op::Div, &[rat(6, 1), rat(4, 1)]), 3, 2));
        assert!(is_undefined(&apply(Op::Div, &[rat(6, 1), num(3, 1, M)])));
        assert!(is_fault(
            &apply(Op::Div, &[num(6, 1, M), num(0, 1, M)]),
            by_zero_cause
        ));
        assert!(is_fault(
            &apply(Op::Div, &[num(6, 1, M), rat(0, 1)]),
            by_zero_cause
        ));
        assert!(is_fault(
            &apply(Op::Div, &[rat(6, 1), num(0, 1, &[])]),
            by_zero_cause
        ));
        assert!(is_fault(
            &apply(Op::Div, &[rat(6, 1), rat(0, 1)]),
            by_zero_cause
        ));
        assert!(is_fault(
            &apply(Op::Mul, &[huge(false), huge(false)]),
            beyond
        ));
    }

    #[test]
    fn dimension_overflow_is_undefined_but_a_cause_stays_a_cause() {
        let top: &[(usize, i64)] = &[(1, i64::MAX)];
        assert!(is_undefined(&apply(
            Op::Mul,
            &[num(1, 1, top), num(1, 1, M)]
        )));
        assert!(is_undefined(&apply(
            Op::Div,
            &[num(1, 1, top), num(1, 1, &[(1, -1)])]
        )));
        let low: &[(usize, i64)] = &[(1, i64::MIN)];
        assert!(is_undefined(&apply(
            Op::Div,
            &[num(1, 1, M), num(1, 1, low)]
        )));
        assert!(is_fault(
            &apply(Op::Div, &[num(1, 1, top), num(0, 1, &[(1, -1)])]),
            by_zero_cause
        ));
        let mut a = huge(false);
        a.dimension = copied(top);
        let mut b = huge(false);
        b.dimension = copied(M);
        assert!(is_fault(&apply(Op::Mul, &[a, b]), beyond));
    }

    #[test]
    fn modulo() {
        assert!(is_num(
            &apply(Op::Mod, &[num(7, 1, &[]), num(3, 1, &[])]),
            1,
            1,
            &[]
        ));
        assert!(is_num(
            &apply(Op::Mod, &[num(-7, 1, &[]), num(3, 1, &[])]),
            2,
            1,
            &[]
        ));
        assert!(is_num(
            &apply(Op::Mod, &[num(7, 1, &[]), num(-3, 1, &[])]),
            -2,
            1,
            &[]
        ));
        assert!(is_num(
            &apply(Op::Mod, &[num(7, 1, M), num(3, 1, SQ)]),
            1,
            1,
            &[]
        ));
        assert!(is_fault(
            &apply(Op::Mod, &[num(7, 1, &[]), num(0, 1, &[])]),
            by_zero_cause
        ));
        assert!(is_undefined(&apply(Op::Mod, &[rat(7, 1), rat(3, 1)])));
    }

    #[test]
    fn rounding() {
        assert!(is_num(&apply(Op::Round, &[num(5, 2, M)]), 3, 1, M));
        assert!(is_num(&apply(Op::Round, &[num(-5, 2, M)]), -3, 1, M));
        assert!(is_num(&apply(Op::Round, &[num(7, 3, &[])]), 2, 1, &[]));
        assert!(is_num(&apply(Op::Floor, &[num(-5, 2, &[])]), -3, 1, &[]));
        assert!(is_num(&apply(Op::Ceil, &[num(-5, 2, &[])]), -2, 1, &[]));
        assert!(is_ratio(&apply(Op::Ceil, &[rat(5, 2)]), 3, 1));
        assert!(is_ratio(&apply(Op::Round, &[rat(1, 2)]), 1, 1));
        assert!(is_ratio(&apply(Op::Floor, &[rat(-1, 2)]), -1, 1));
        assert!(is_num(
            &apply(Op::Round, &[num(7, 1, M), num(5, 1, M)]),
            5,
            1,
            M
        ));
        assert!(is_num(
            &apply(Op::Floor, &[num(7, 1, M), num(5, 1, M)]),
            5,
            1,
            M
        ));
        assert!(is_num(
            &apply(Op::Ceil, &[num(7, 1, M), num(5, 1, M)]),
            10,
            1,
            M
        ));
        assert!(is_num(
            &apply(Op::Round, &[num(1, 1, &[]), num(1, 4, &[])]),
            1,
            1,
            &[]
        ));
        assert!(is_ratio(&apply(Op::Round, &[rat(7, 10), rat(1, 4)]), 3, 4));
        assert!(is_ratio(&apply(Op::Floor, &[rat(7, 10), rat(1, 4)]), 1, 2));
        assert!(is_ratio(&apply(Op::Ceil, &[rat(7, 10), rat(1, 4)]), 3, 4));
        assert!(is_undefined(&apply(
            Op::Round,
            &[num(7, 1, M), num(5, 1, SQ)]
        )));
        assert!(is_undefined(&apply(
            Op::Floor,
            &[rat(7, 1), num(5, 1, &[])]
        )));
    }

    #[test]
    fn a_step_that_is_not_positive() {
        match apply(Op::Round, &[num(7, 1, M), num(0, 1, M)]) {
            Applied::Fault(Cause::StepNotPositive(Operand {
                sc: Sc::Num(s),
                dimension,
            })) => assert!(same(&s, 0, 1) && same_dimension(&dimension, M)),
            _ => panic!("expected a step that is not positive"),
        }
        match apply(Op::Floor, &[num(7, 1, M), num(-2, 1, M)]) {
            Applied::Fault(Cause::StepNotPositive(Operand {
                sc: Sc::Num(s),
                dimension,
            })) => assert!(same(&s, -2, 1) && same_dimension(&dimension, M)),
            _ => panic!("expected a step that is not positive"),
        }
        match apply(Op::Ceil, &[rat(7, 1), rat(-1, 3)]) {
            Applied::Fault(Cause::StepNotPositive(Operand {
                sc: Sc::Ratio(s),
                dimension,
            })) => assert!(same(&s, -1, 3) && dimension.is_empty()),
            _ => panic!("expected a step that is not positive"),
        }
    }

    #[test]
    fn abs_and_conversions() {
        assert!(is_num(&apply(Op::Abs, &[num(-3, 2, M)]), 3, 2, M));
        assert!(is_ratio(&apply(Op::Abs, &[rat(-3, 2)]), 3, 2));
        assert!(is_num(&apply(Op::ToNumber, &[rat(3, 2)]), 3, 2, &[]));
        assert!(is_ratio(&apply(Op::ToRatio, &[num(3, 2, &[])]), 3, 2));
        assert!(is_undefined(&apply(Op::ToRatio, &[num(3, 2, M)])));
        assert!(is_undefined(&apply(Op::ToNumber, &[num(3, 2, &[])])));
        assert!(is_num(
            &apply(Op::TextLength, &[text(&[104, 105, 8364])]),
            3,
            1,
            &[]
        ));
        assert!(is_num(&apply(Op::TextLength, &[text(&[])]), 0, 1, &[]));
        assert!(is_undefined(&apply(Op::TextLength, &[flag(true)])));
        assert!(is_bool(&apply(Op::Not, &[flag(false)]), true));
        assert!(is_undefined(&apply(Op::Not, &[num(1, 1, &[])])));
    }

    #[test]
    fn comparisons() {
        assert!(is_bool(&apply(Op::Lt, &[num(1, 3, M), num(1, 2, M)]), true));
        assert!(is_bool(
            &apply(Op::Lt, &[num(1, 2, M), num(1, 2, M)]),
            false
        ));
        assert!(is_bool(&apply(Op::Le, &[num(1, 2, M), num(1, 2, M)]), true));
        assert!(is_bool(&apply(Op::Gt, &[num(1, 2, M), num(1, 3, M)]), true));
        assert!(is_bool(
            &apply(Op::Ge, &[num(1, 3, M), num(1, 2, M)]),
            false
        ));
        assert!(is_bool(&apply(Op::Is, &[num(2, 4, M), num(1, 2, M)]), true));
        assert!(is_bool(&apply(Op::Lt, &[rat(-1, 2), rat(0, 1)]), true));
        assert!(is_bool(&apply(Op::Ge, &[rat(-1, 2), rat(0, 1)]), false));
        assert!(is_bool(&apply(Op::Is, &[rat(1, 2), rat(2, 4)]), true));
        assert!(is_bool(&apply(Op::Is, &[flag(true), flag(false)]), false));
        assert!(is_bool(
            &apply(Op::Is, &[text(&[1, 2]), text(&[1, 2])]),
            true
        ));
        assert!(is_bool(&apply(Op::Is, &[text(&[1, 2]), text(&[1])]), false));
        assert!(is_bool(
            &apply(Op::Is, &[text(&[1, 2]), text(&[1, 3])]),
            false
        ));
        assert!(is_undefined(&apply(Op::Lt, &[num(1, 1, M), num(1, 1, SQ)])));
        assert!(is_undefined(&apply(
            Op::Is,
            &[num(1, 1, M), num(1, 1, &[])]
        )));
        assert!(is_undefined(&apply(Op::Lt, &[num(1, 1, &[]), rat(1, 1)])));
        assert!(is_undefined(&apply(Op::Lt, &[flag(true), flag(false)])));
        assert!(is_undefined(&apply(Op::Lt, &[text(&[1]), text(&[2])])));
        assert!(is_undefined(&apply(Op::Is, &[flag(true), text(&[1])])));
    }

    #[test]
    fn powers() {
        assert!(is_num(
            &apply(Op::Pow, &[num(2, 1, &[]), num(10, 1, &[])]),
            1024,
            1,
            &[]
        ));
        assert!(is_num(
            &apply(Op::Pow, &[num(2, 1, &[]), num(-2, 1, &[])]),
            1,
            4,
            &[]
        ));
        assert!(is_num(
            &apply(Op::Pow, &[num(4, 1, &[]), num(1, 2, &[])]),
            2,
            1,
            &[]
        ));
        assert!(is_num(
            &apply(Op::Pow, &[num(-8, 1, &[]), num(1, 3, &[])]),
            -2,
            1,
            &[]
        ));
        assert!(is_num(
            &apply(Op::Pow, &[num(2, 1, M), num(3, 1, &[])]),
            8,
            1,
            &[(1, 3)]
        ));
        assert!(is_num(
            &apply(Op::Pow, &[num(2, 1, M), num(-2, 1, &[])]),
            1,
            4,
            &[(1, -2)]
        ));
        assert!(is_num(
            &apply(Op::Pow, &[num(2, 1, MS), num(0, 1, &[])]),
            1,
            1,
            &[]
        ));
        assert!(is_num(
            &apply(Op::Pow, &[num(0, 1, M), num(0, 1, &[])]),
            1,
            1,
            &[]
        ));
        assert!(is_num(
            &apply(Op::Pow, &[num(2, 1, &[]), rat(3, 1)]),
            8,
            1,
            &[]
        ));
        assert!(is_ratio(
            &apply(Op::Pow, &[rat(2, 1), num(3, 1, &[])]),
            8,
            1
        ));
        assert!(is_ratio(&apply(Op::Pow, &[rat(1, 2), rat(2, 1)]), 1, 4));
        assert!(is_num(
            &apply(Op::Pow, &[num(2, 1, M), rat(2, 1)]),
            4,
            1,
            &[]
        ));
        assert!(is_fault(
            &apply(Op::Pow, &[num(0, 1, &[]), num(-1, 1, &[])]),
            by_zero_cause
        ));
        assert!(is_fault(
            &apply(Op::Pow, &[num(0, 1, M), num(-1, 1, &[])]),
            by_zero_cause
        ));
        assert!(is_fault(
            &apply(Op::Pow, &[num(0, 1, &[]), rat(-1, 2)]),
            by_zero_cause
        ));
        assert!(is_fault(
            &apply(Op::Pow, &[num(-4, 1, &[]), num(1, 2, &[])]),
            outside
        ));
        assert!(is_fault(
            &apply(Op::Pow, &[num(2, 1, &[]), num(40000, 1, &[])]),
            beyond
        ));
        assert!(is_fault(
            &apply(Op::Pow, &[num(2, 1, M), num(40000, 1, &[])]),
            beyond
        ));
        assert!(is_undefined(&apply(
            Op::Pow,
            &[num(2, 1, M), num(1, 2, &[])]
        )));
        assert!(is_undefined(&apply(
            Op::Pow,
            &[num(2, 1, &[]), num(2, 1, M)]
        )));
        assert!(is_undefined(&apply(Op::Pow, &[num(2, 1, M), num(2, 1, M)])));
    }

    #[test]
    fn powers_with_a_huge_exponent() {
        // 1 and -1 to an exponent beyond i64: the value is exact, the dimension is not in i64.
        assert!(is_num(
            &apply(Op::Pow, &[num(1, 1, &[]), huge(false)]),
            1,
            1,
            &[]
        ));
        assert!(is_undefined(&apply(Op::Pow, &[num(1, 1, M), huge(false)])));
        assert!(is_undefined(&apply(Op::Pow, &[num(-1, 1, M), huge(true)])));
        // zero to a huge exponent: the amount is zero, the dimension is not in i64.
        assert!(is_undefined(&apply(Op::Pow, &[num(0, 1, M), huge(false)])));
        assert!(is_fault(
            &apply(Op::Pow, &[num(0, 1, M), huge(true)]),
            by_zero_cause
        ));
        // any other base is beyond the exact limit.
        assert!(is_fault(
            &apply(Op::Pow, &[num(2, 1, M), huge(false)]),
            beyond
        ));
        assert!(is_fault(
            &apply(Op::Pow, &[num(2, 1, M), huge(true)]),
            beyond
        ));
        // a dimension times an exponent that leaves i64.
        assert!(is_undefined(&apply(
            Op::Pow,
            &[num(1, 1, &[(1, i64::MAX)]), num(2, 1, &[])]
        )));
        // i64::MIN exponent is still an i64.
        assert!(is_num(
            &apply(Op::Pow, &[num(1, 1, M), num(-1, 1, &[])]),
            1,
            1,
            &[(1, -1)]
        ));
    }

    #[test]
    fn approximate_functions() {
        assert!(is_num(&apply(Op::Sqrt, &[num(4, 1, M)]), 2, 1, &[]));
        assert!(is_num(&apply(Op::Sqrt, &[num(1, 4, &[])]), 1, 2, &[]));
        assert!(is_fault(&apply(Op::Sqrt, &[num(-1, 1, &[])]), outside));
        assert!(is_num(&apply(Op::Sin, &[num(0, 1, &[])]), 0, 1, &[]));
        assert!(is_num(&apply(Op::Cos, &[num(0, 1, &[])]), 1, 1, &[]));
        assert!(is_num(&apply(Op::Tan, &[num(0, 1, &[])]), 0, 1, &[]));
        assert!(is_num(&apply(Op::Asin, &[num(0, 1, &[])]), 0, 1, &[]));
        assert!(is_num(&apply(Op::Acos, &[num(1, 1, &[])]), 0, 1, &[]));
        assert!(is_num(&apply(Op::Atan, &[num(0, 1, &[])]), 0, 1, &[]));
        assert!(is_num(&apply(Op::Log, &[num(1, 1, &[])]), 0, 1, &[]));
        assert!(is_num(&apply(Op::Exp, &[num(0, 1, &[])]), 1, 1, &[]));
        assert!(is_fault(&apply(Op::Log, &[num(0, 1, &[])]), outside));
        assert!(is_fault(&apply(Op::Asin, &[num(2, 1, &[])]), outside));
        assert!(is_fault(&apply(Op::Acos, &[num(-2, 1, &[])]), outside));
        assert!(matches!(
            apply(Op::Sin, &[num(1, 1, &[])]),
            Applied::Done(Operand { sc: Sc::Num(_), .. })
        ));
        assert!(is_undefined(&apply(Op::Sqrt, &[rat(4, 1)])));
        assert!(is_undefined(&apply(Op::Exp, &[flag(true)])));
        assert!(is_undefined(&apply(
            Op::Sqrt,
            &[num(4, 1, &[]), num(4, 1, &[])]
        )));
    }

    #[test]
    fn wrong_arity_and_kinds_are_undefined() {
        assert!(is_undefined(&apply(Op::Add, &[])));
        assert!(is_undefined(&apply(Op::Add, &[num(1, 1, &[])])));
        assert!(is_undefined(&apply(
            Op::Abs,
            &[num(1, 1, &[]), num(1, 1, &[])]
        )));
        assert!(is_undefined(&apply(Op::Abs, &[flag(true)])));
        assert!(is_undefined(&apply(Op::Abs, &[text(&[1])])));
        assert!(is_undefined(&apply(
            Op::Add,
            &[num(1, 1, &[]), num(1, 1, &[]), num(1, 1, &[])]
        )));
        assert!(is_undefined(&apply(Op::Not, &[flag(true), flag(true)])));
        assert!(is_undefined(&apply(Op::Mul, &[flag(true), flag(true)])));
        assert!(is_undefined(&apply(Op::Add, &[text(&[1]), text(&[1])])));
    }
}
