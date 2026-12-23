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

use crate::eval::storage::Stop;
use crate::ir::syntax::{same_dimension, Op};
use crate::math::approximate;
use crate::math::approximate::Approximation;
use crate::math::orders::{is_greater, is_less, Order};
use crate::math::rationals;
use crate::math::rationals::{Exact, Rational, Rounding};
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;
use crate::plan::types::{copied as direct, copy_slice};

/// What a primitive reads (Lean `Sc`).
pub enum Sc {
    Bool(bool),
    Num(Rational),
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
fn combined_into(
    a: &[(usize, i64)],
    b: &[(usize, i64)],
    subtract: bool,
    mut out: Vec<(usize, i64)>,
) -> Option<Vec<(usize, i64)>> {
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

fn try_combined<M: TableBuffer<(usize, i64)>>(
    host: &mut M,
    a: &[(usize, i64)],
    b: &[(usize, i64)],
    subtract: bool,
) -> Result<Option<Vec<(usize, i64)>>, Stop> {
    let count = match a.len().checked_add(b.len()) {
        Some(n) => n,
        None => return Err(Stop::Index),
    };
    Ok(combined_into(a, b, subtract, host.fresh(count)?))
}

/// A dimension multiplied by a whole number, or none when an exponent leaves `i64`.
fn scaled_into(
    d: &[(usize, i64)],
    n: i64,
    mut out: Vec<(usize, i64)>,
) -> Option<Vec<(usize, i64)>> {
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

fn try_scaled<M: TableBuffer<(usize, i64)>>(
    host: &mut M,
    d: &[(usize, i64)],
    n: i64,
) -> Result<Option<Vec<(usize, i64)>>, Stop> {
    let count = if n == 0 { 0 } else { d.len() };
    Ok(scaled_into(d, n, host.fresh(count)?))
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
fn try_quotient<M: TableBuffer<u32>>(
    host: &mut M,
    k: Kind,
    d: Option<Vec<(usize, i64)>>,
    a: &Rational,
    b: &Rational,
) -> Result<Applied, Stop> {
    if rationals::is_zero(b) {
        Ok(by_zero())
    } else {
        Ok(exact(k, d, rationals::try_product(host, a, b, true)?))
    }
}

/// A remainder with the sign of the divisor.
fn try_remainder<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Rational,
    b: &Rational,
) -> Result<Applied, Stop> {
    if rationals::is_zero(b) {
        Ok(by_zero())
    } else {
        Ok(exact(
            Kind::Num,
            Some(Vec::new()),
            rationals::try_modulo(host, a, b)?,
        ))
    }
}

/// A whole multiple of a step, or the cause of a step that is not greater than zero (Lean
/// `stepped`): the cause carries the step as the operand `make (k step) d`.
fn try_stepped<M: TableBuffer<u32> + TableBuffer<(usize, i64)>>(
    host: &mut M,
    k: Kind,
    d: &[(usize, i64)],
    rounding: Rounding,
    a: &Rational,
    step: &Rational,
) -> Result<Applied, Stop> {
    let dimension = copy_slice(d, host)?;
    if rationals::is_zero(step) || rationals::is_negative(step) {
        Ok(Applied::Fault(Cause::StepNotPositive(Operand {
            sc: scalar(k, rationals::try_copy(host, step)?),
            dimension,
        })))
    } else {
        let x = rationals::try_round_to(host, rounding, a, step)?;
        Ok(exact(k, Some(dimension), x))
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
fn try_powered<M: TableBuffer<u32> + TableBuffer<(usize, i64)>>(
    host: &mut M,
    a: &Rational,
    d: &[(usize, i64)],
    n: &Rational,
) -> Result<Applied, Stop> {
    if d.is_empty() {
        Ok(approximated(Kind::Num, approximate::try_power(host, a, n)?))
    } else if !rationals::is_integer(n) {
        Ok(Applied::Undefined)
    } else if rationals::is_zero(a) && rationals::is_negative(n) {
        Ok(by_zero())
    } else {
        let scaled = match small_integer(n) {
            Some(m) => try_scaled(host, d, m)?,
            None => None,
        };
        Ok(exact(Kind::Num, scaled, rationals::try_power(host, a, n)?))
    }
}

/// Two numbers are equal.
fn is_equal(order: Order) -> bool {
    matches!(order, Order::Equal)
}

/// The comparison of two numbers or of two ratios.
pub(crate) fn compared(op: Op, order: Order) -> Applied {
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
fn try_numbers<M: TableBuffer<u32> + TableBuffer<(usize, i64)>>(
    host: &mut M,
    op: Op,
    a: &Rational,
    d: &[(usize, i64)],
    b: &Rational,
    e: &[(usize, i64)],
) -> Result<Applied, Stop> {
    match op {
        Op::Add => {
            if same_dimension(d, e) {
                Ok(exact(
                    Kind::Num,
                    Some(copy_slice(d, host)?),
                    rationals::try_sum_signed(host, a, b, false)?,
                ))
            } else {
                Ok(Applied::Undefined)
            }
        }
        Op::Sub => {
            if same_dimension(d, e) {
                Ok(exact(
                    Kind::Num,
                    Some(copy_slice(d, host)?),
                    rationals::try_sum_signed(host, a, b, true)?,
                ))
            } else {
                Ok(Applied::Undefined)
            }
        }
        Op::Mod => try_remainder(host, a, b),
        Op::Mul => Ok(exact(
            Kind::Num,
            try_combined(host, d, e, false)?,
            rationals::try_product(host, a, b, false)?,
        )),
        Op::Div => {
            let result = try_combined(host, d, e, true)?;
            try_quotient(host, Kind::Num, result, a, b)
        }
        Op::Round => try_stepped_numbers(host, Rounding::Nearest, a, d, b, e),
        Op::Floor => try_stepped_numbers(host, Rounding::Down, a, d, b, e),
        Op::Ceil => try_stepped_numbers(host, Rounding::Up, a, d, b, e),
        Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Is => {
            if same_dimension(d, e) {
                Ok(compared(op, rationals::try_compare(host, a, b)?))
            } else {
                Ok(Applied::Undefined)
            }
        }
        Op::Pow => {
            if e.is_empty() {
                try_powered(host, a, d, b)
            } else {
                Ok(Applied::Undefined)
            }
        }
        _ => Ok(Applied::Undefined),
    }
}

/// A number rounded to a step of the same dimension.
fn try_stepped_numbers<M: TableBuffer<u32> + TableBuffer<(usize, i64)>>(
    host: &mut M,
    rounding: Rounding,
    a: &Rational,
    d: &[(usize, i64)],
    step: &Rational,
    e: &[(usize, i64)],
) -> Result<Applied, Stop> {
    if same_dimension(d, e) {
        try_stepped(host, Kind::Num, d, rounding, a, step)
    } else {
        Ok(Applied::Undefined)
    }
}

/// A primitive of a number with a dimension and a ratio.
fn try_number_and_ratio<M: TableBuffer<u32> + TableBuffer<(usize, i64)>>(
    host: &mut M,
    op: Op,
    a: &Rational,
    d: &[(usize, i64)],
    b: &Rational,
) -> Result<Applied, Stop> {
    match op {
        Op::Mul => Ok(exact(
            Kind::Num,
            Some(copy_slice(d, host)?),
            rationals::try_product(host, a, b, false)?,
        )),
        Op::Div => {
            let result = Some(copy_slice(d, host)?);
            try_quotient(host, Kind::Num, result, a, b)
        }
        Op::Pow => Ok(approximated(Kind::Num, approximate::try_power(host, a, b)?)),
        _ => Ok(Applied::Undefined),
    }
}

/// A primitive of a ratio and a number that has a dimension.
fn try_ratio_and_number<M: TableBuffer<u32> + TableBuffer<(usize, i64)>>(
    host: &mut M,
    op: Op,
    a: &Rational,
    b: &Rational,
    e: &[(usize, i64)],
) -> Result<Applied, Stop> {
    match op {
        Op::Mul => Ok(exact(
            Kind::Num,
            Some(copy_slice(e, host)?),
            rationals::try_product(host, a, b, false)?,
        )),
        Op::Div => {
            if e.is_empty() {
                try_quotient(host, Kind::Ratio, Some(Vec::new()), a, b)
            } else {
                Ok(Applied::Undefined)
            }
        }
        Op::Pow => Ok(approximated(
            Kind::Ratio,
            approximate::try_power(host, a, b)?,
        )),
        _ => Ok(Applied::Undefined),
    }
}

/// A primitive of two ratios.
fn try_ratios<M: TableBuffer<u32> + TableBuffer<(usize, i64)>>(
    host: &mut M,
    op: Op,
    a: &Rational,
    b: &Rational,
) -> Result<Applied, Stop> {
    match op {
        Op::Add => Ok(exact(
            Kind::Ratio,
            Some(Vec::new()),
            rationals::try_sum_signed(host, a, b, false)?,
        )),
        Op::Sub => Ok(exact(
            Kind::Ratio,
            Some(Vec::new()),
            rationals::try_sum_signed(host, a, b, true)?,
        )),
        Op::Mul => Ok(exact(
            Kind::Ratio,
            Some(Vec::new()),
            rationals::try_product(host, a, b, false)?,
        )),
        Op::Div => try_quotient(host, Kind::Ratio, Some(Vec::new()), a, b),
        Op::Round => try_stepped(host, Kind::Ratio, &[], Rounding::Nearest, a, b),
        Op::Floor => try_stepped(host, Kind::Ratio, &[], Rounding::Down, a, b),
        Op::Ceil => try_stepped(host, Kind::Ratio, &[], Rounding::Up, a, b),
        Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Is => {
            Ok(compared(op, rationals::try_compare(host, a, b)?))
        }
        Op::Pow => Ok(approximated(
            Kind::Ratio,
            approximate::try_power(host, a, b)?,
        )),
        _ => Ok(Applied::Undefined),
    }
}

pub(crate) fn texts(op: Op, a: &[u32], b: &[u32]) -> Applied {
    match op {
        Op::Is => holds(same_text(a, b)),
        _ => Applied::Undefined,
    }
}

/// A primitive of two operands.
fn binary(op: Op, x: &Operand, y: &Operand) -> Applied {
    direct(try_binary(&mut Direct, op, x, y))
}

pub(crate) fn try_binary<M: TableBuffer<u32> + TableBuffer<(usize, i64)>>(
    host: &mut M,
    op: Op,
    x: &Operand,
    y: &Operand,
) -> Result<Applied, Stop> {
    match (&x.sc, &y.sc) {
        (Sc::Num(a), Sc::Num(b)) => try_numbers(host, op, a, &x.dimension, b, &y.dimension),
        (Sc::Num(a), Sc::Ratio(b)) => try_number_and_ratio(host, op, a, &x.dimension, b),
        (Sc::Ratio(a), Sc::Num(b)) => try_ratio_and_number(host, op, a, b, &y.dimension),
        (Sc::Ratio(a), Sc::Ratio(b)) => try_ratios(host, op, a, b),
        (Sc::Bool(a), Sc::Bool(b)) => match op {
            Op::Is => Ok(holds(*a == *b)),
            _ => Ok(Applied::Undefined),
        },
        (Sc::Text(a), Sc::Text(b)) => Ok(texts(op, a, b)),
        _ => Ok(Applied::Undefined),
    }
}

/// An approximate function of a number.
fn try_function<M: TableBuffer<u32>>(host: &mut M, op: Op, a: &Rational) -> Result<Applied, Stop> {
    match op {
        Op::Sqrt => Ok(approximated(Kind::Num, approximate::try_sqrt(host, a)?)),
        Op::Sin => Ok(approximated(Kind::Num, approximate::try_sin(host, a)?)),
        Op::Cos => Ok(approximated(Kind::Num, approximate::try_cos(host, a)?)),
        Op::Tan => Ok(approximated(Kind::Num, approximate::try_tan(host, a)?)),
        Op::Asin => Ok(approximated(Kind::Num, approximate::try_asin(host, a)?)),
        Op::Acos => Ok(approximated(Kind::Num, approximate::try_acos(host, a)?)),
        Op::Atan => Ok(approximated(Kind::Num, approximate::try_atan(host, a)?)),
        Op::Log => Ok(approximated(Kind::Num, approximate::try_log(host, a)?)),
        Op::Exp => Ok(approximated(Kind::Num, approximate::try_exp(host, a)?)),
        _ => Ok(Applied::Undefined),
    }
}

/// A primitive of one number that has a dimension.
fn try_number<M: TableBuffer<u32> + TableBuffer<(usize, i64)>>(
    host: &mut M,
    op: Op,
    a: &Rational,
    d: &[(usize, i64)],
) -> Result<Applied, Stop> {
    let one = rationals::one();
    match op {
        Op::Abs => {
            let dimension = copy_slice(d, host)?;
            Ok(made(
                Kind::Num,
                rationals::try_absolute(host, a)?,
                dimension,
            ))
        }
        Op::Round => try_stepped(host, Kind::Num, d, Rounding::Nearest, a, &one),
        Op::Floor => try_stepped(host, Kind::Num, d, Rounding::Down, a, &one),
        Op::Ceil => try_stepped(host, Kind::Num, d, Rounding::Up, a, &one),
        Op::ToRatio => {
            if d.is_empty() {
                Ok(made(Kind::Ratio, rationals::try_copy(host, a)?, Vec::new()))
            } else {
                Ok(Applied::Undefined)
            }
        }
        _ => try_function(host, op, a),
    }
}

/// A primitive of one ratio.
fn try_ratio<M: TableBuffer<u32> + TableBuffer<(usize, i64)>>(
    host: &mut M,
    op: Op,
    a: &Rational,
) -> Result<Applied, Stop> {
    let one = rationals::one();
    match op {
        Op::Abs => Ok(made(
            Kind::Ratio,
            rationals::try_absolute(host, a)?,
            Vec::new(),
        )),
        Op::Round => try_stepped(host, Kind::Ratio, &[], Rounding::Nearest, a, &one),
        Op::Floor => try_stepped(host, Kind::Ratio, &[], Rounding::Down, a, &one),
        Op::Ceil => try_stepped(host, Kind::Ratio, &[], Rounding::Up, a, &one),
        Op::ToNumber => Ok(plain(rationals::try_copy(host, a)?)),
        _ => Ok(Applied::Undefined),
    }
}

/// Text operators read Unicode scalar values in place.
pub(crate) fn text(op: Op, words: &[u32]) -> Applied {
    match op {
        Op::TextLength => plain(rationals::small_of(false, words.len() as u128, 1)),
        _ => Applied::Undefined,
    }
}

/// A primitive of one operand.
fn unary(op: Op, x: &Operand) -> Applied {
    direct(try_unary(&mut Direct, op, x))
}

pub(crate) fn try_unary<M: TableBuffer<u32> + TableBuffer<(usize, i64)>>(
    host: &mut M,
    op: Op,
    x: &Operand,
) -> Result<Applied, Stop> {
    match &x.sc {
        Sc::Num(a) => try_number(host, op, a, &x.dimension),
        Sc::Ratio(a) => try_ratio(host, op, a),
        Sc::Bool(a) => match op {
            Op::Not => Ok(holds(!*a)),
            _ => Ok(Applied::Undefined),
        },
        Sc::Text(s) => Ok(text(op, s)),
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
    use crate::math::naturals::{self, Natural};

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
            dimension: dimension.to_vec(),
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
        a.dimension = top.to_vec();
        let mut b = huge(false);
        b.dimension = M.to_vec();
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
    fn dimension_merge_and_scaling_prepare_one_output_before_writing() {
        use crate::eval::storage::Reservations;

        let mut host = Reservations {
            sizes: vec![11],
            grants: 3,
        };
        assert_eq!(
            try_combined(&mut host, MS, M, true).unwrap(),
            Some(vec![(2, -1)])
        );
        assert_eq!(
            try_scaled(&mut host, MS, -2).unwrap(),
            Some(vec![(1, -2), (2, 2)])
        );
        assert_eq!(try_scaled(&mut host, MS, 0).unwrap(), Some(vec![]));
        assert_eq!(host.sizes, [11, 3, 2]);
        assert!(matches!(
            try_combined(&mut host, M, SQ, false),
            Err(Stop::Refused)
        ));
        assert_eq!(host.sizes, [11, 3, 2, 2]);
    }

    #[test]
    fn nonpositive_step_retains_the_original_dimension_and_both_magnitudes() {
        use crate::eval::storage::Reservations;

        let step = rationals::ratio(true, naturals::unit(4), naturals::from_u64(3));
        let input = q(7, 1);
        let mut host = Reservations {
            sizes: vec![9],
            grants: 4,
        };
        let calculate = |host: &mut Reservations| {
            try_stepped(host, Kind::Num, MS, Rounding::Down, &input, &step)
        };
        let Applied::Fault(Cause::StepNotPositive(Operand {
            sc: Sc::Num(value),
            dimension,
        })) = calculate(&mut host).unwrap()
        else {
            panic!("expected the nonpositive step as cause");
        };
        assert!(rationals::same(&value, &step));
        assert_eq!(dimension, MS);
        assert_eq!(host.sizes, [9, 2, 5, 1]);
        for grants in 1..host.sizes.len() {
            let mut denied = Reservations {
                sizes: vec![9],
                grants,
            };
            assert!(matches!(calculate(&mut denied), Err(Stop::Refused)));
            assert_eq!(denied.sizes, host.sizes[..=grants]);
        }
    }

    #[test]
    fn binary_arithmetic_extends_one_history_through_dimensions_and_magnitudes() {
        use crate::eval::storage::Reservations;

        let quantity = Operand {
            sc: Sc::Num(rationals::whole(false, naturals::unit(4))),
            dimension: M.to_vec(),
        };
        let factor = Operand {
            sc: Sc::Ratio(rationals::whole(false, naturals::unit(4))),
            dimension: Vec::new(),
        };
        let one = rat(1, 1);
        for (op, left, right) in [
            (Op::Sub, &quantity, &quantity),
            (Op::Mul, &quantity, &one),
            (Op::Div, &quantity, &quantity),
            (Op::Mul, &one, &quantity),
            (Op::Div, &factor, &factor),
            (Op::Round, &quantity, &quantity),
            (Op::Is, &factor, &factor),
        ] {
            let mut host = Reservations {
                sizes: vec![13],
                grants: usize::MAX,
            };
            let answer = try_binary(&mut host, op, left, right).unwrap();
            match op {
                Op::Sub => assert!(is_num(&answer, 0, 1, M)),
                Op::Div if matches!(left.sc, Sc::Ratio(_)) => assert!(is_ratio(&answer, 1, 1)),
                Op::Div => assert!(is_num(&answer, 1, 1, &[])),
                Op::Is => assert!(is_bool(&answer, true)),
                _ => {
                    let Applied::Done(Operand {
                        sc: Sc::Num(value),
                        dimension,
                    }) = answer
                    else {
                        panic!("expected the original quantity")
                    };
                    assert!(rationals::same(
                        &value,
                        &rationals::whole(false, naturals::unit(4))
                    ));
                    assert_eq!(dimension, M);
                }
            }
            assert!(host.sizes.len() > 1);
            for grants in 1..host.sizes.len() {
                let mut denied = Reservations {
                    sizes: vec![13],
                    grants,
                };
                assert!(matches!(
                    try_binary(&mut denied, op, left, right),
                    Err(Stop::Refused)
                ));
                assert_eq!(denied.sizes, host.sizes[..=grants]);
            }
        }
    }

    #[test]
    fn zero_divisor_requires_no_arithmetic_storage() {
        use crate::eval::storage::Reservations;

        let mut host = Reservations {
            sizes: vec![13],
            grants: 1,
        };
        let x = rationals::whole(false, naturals::unit(4));
        let zero = rationals::zero();
        let division = try_quotient(&mut host, Kind::Num, Some(vec![]), &x, &zero).unwrap();
        let modulo = try_remainder(&mut host, &x, &zero).unwrap();
        assert!(matches!(division, Applied::Fault(Cause::DivisionByZero)));
        assert!(matches!(modulo, Applied::Fault(Cause::DivisionByZero)));
        assert_eq!(host.sizes, [13]);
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
    fn unary_operations_copy_only_the_selected_payload() {
        use crate::eval::storage::Reservations;

        let mut host = Reservations {
            sizes: vec![6],
            grants: 1,
        };
        let text = Operand {
            sc: Sc::Text(vec![0x1f6b2, 0x2764, 0xfe0f]),
            dimension: Vec::new(),
        };
        assert!(is_num(
            &try_unary(&mut host, Op::TextLength, &text).unwrap(),
            3,
            1,
            &[]
        ));
        assert_eq!(host.sizes, [6]);
        let magnitude = rationals::whole(false, naturals::unit(4));
        let input = Operand {
            sc: Sc::Num(rationals::negate(&magnitude)),
            dimension: MS.to_vec(),
        };
        host.grants = usize::MAX;
        let Applied::Done(Operand {
            sc: Sc::Num(q),
            dimension,
        }) = try_unary(&mut host, Op::Abs, &input).unwrap()
        else {
            panic!("expected an absolute magnitude")
        };
        assert!(rationals::same(&q, &magnitude));
        assert_eq!(dimension, MS);
        assert_eq!(host.sizes, [6, 2, 5, 1]);
        for grants in 1..host.sizes.len() {
            let mut denied = Reservations {
                sizes: vec![6],
                grants,
            };
            assert!(matches!(
                try_unary(&mut denied, Op::Abs, &input),
                Err(Stop::Refused)
            ));
            assert_eq!(denied.sizes, host.sizes[..=grants]);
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
