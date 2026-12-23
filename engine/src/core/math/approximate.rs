//! The approximate functions of `approximate` in `engine/verification/lean/Specification/Ir/Primitives.lean`.

use crate::eval::storage::Stop;
use crate::math::enclosures;
use crate::math::enclosures::{Angle, Fraction};
use crate::math::naturals;
use crate::math::naturals::Natural;
use crate::math::orders::Order;
use crate::math::rationals;
use crate::math::rationals::{Exact, Parts, Rational};
use crate::math::roots;
use crate::plan::premises::TableBuffer;

/// The result of an approximate function.
pub enum Approximation {
    Value(Rational),
    TooLarge,
    OutsideDomain,
    DivisionByZero,
    NotDecided,
}

/// A number within the limit, or that it is beyond.
fn exactly(x: Exact) -> Approximation {
    match x {
        Exact::Value(a) => Approximation::Value(a),
        Exact::TooLarge => Approximation::TooLarge,
    }
}

/// The multiples of 10^-28 in one.
fn parts<M: TableBuffer<u32>>(host: &mut M) -> Result<Natural, Stop> {
    let root = naturals::try_from_u64(host, 100000000000000)?;
    naturals::try_multiply(host, &root, &root)
}

/// A multiple of 10^-28.
fn multiple<M: TableBuffer<u32>>(
    host: &mut M,
    negative: bool,
    count: Natural,
) -> Result<Approximation, Stop> {
    let unit = parts(host)?;
    let value = rationals::try_ratio(host, negative, count, unit)?;
    Ok(exactly(rationals::within(value)))
}

/// The multiple of 10^-28 nearest to a number of units of 15 limbs.
fn nearest<M: TableBuffer<u32>>(host: &mut M, magnitude: &Natural) -> Result<Natural, Stop> {
    let doubled = naturals::try_scale(host, &magnitude.limbs, 2, 0)?;
    let scale = parts(host)?;
    let twice = naturals::try_multiply(host, &doubled, &scale)?;
    let unit = naturals::try_unit(host, 15)?;
    let shifted = naturals::try_add(host, &twice, &unit)?;
    let divisor = naturals::try_scale(host, &unit.limbs, 2, 0)?;
    Ok(naturals::try_divide(host, &shifted, &divisor)?.quotient)
}

/// A multiple of 10^-28 when two enclosing ones are the same.
fn agreed<M: TableBuffer<u32>>(
    host: &mut M,
    negative: bool,
    lower: &Natural,
    upper: Natural,
) -> Result<Approximation, Stop> {
    if naturals::same(lower, &upper) {
        multiple(host, negative, upper)
    } else {
        Ok(Approximation::NotDecided)
    }
}

/// The result for a real value that is not rational, from its distance to zero in units of
/// 15 limbs, with an error of a unit of 14 limbs at most.
fn decided<M: TableBuffer<u32>>(
    host: &mut M,
    negative: bool,
    magnitude: &Natural,
) -> Result<Approximation, Stop> {
    let error = naturals::try_unit(host, 1)?;
    let low = naturals::try_difference(host, magnitude, &error)?;
    let lower = nearest(host, &low)?;
    let high = naturals::try_add(host, magnitude, &error)?;
    let upper = nearest(host, &high)?;
    agreed(host, negative, &lower, upper)
}

/// Zero.
fn nothing() -> Approximation {
    Approximation::Value(rationals::zero())
}

/// One.
fn unity() -> Approximation {
    Approximation::Value(rationals::one())
}

/// The square root of a quotient as a multiple of 10^-28, rounded to the nearest.
fn rounded_square_root<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Parts,
) -> Result<Approximation, Stop> {
    let unit = parts(host)?;
    let twice = naturals::try_scale(host, &unit.limbs, 2, 0)?;
    let factor = naturals::try_multiply(host, &twice, &twice)?;
    let square = naturals::try_multiply(host, &factor, &a.numerator)?;
    let value = naturals::try_divide(host, &square, &a.denominator)?;
    let root = roots::try_square_root(host, &value.quotient)?;
    let one = naturals::try_small(host, 1)?;
    let more = naturals::try_add(host, &root, &one)?;
    let two = naturals::try_small(host, 2)?;
    let count = naturals::try_divide(host, &more, &two)?;
    multiple(host, false, count.quotient)
}

/// The quotient of two roots when there are both, or else the rounded root.
fn square_root_of<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Parts,
    above: Option<Natural>,
    below: Option<Natural>,
) -> Result<Approximation, Stop> {
    match above {
        None => rounded_square_root(host, a),
        Some(x) => match below {
            None => rounded_square_root(host, a),
            Some(y) => Ok(exactly(rationals::within(rationals::try_ratio(
                host, false, x, y,
            )?))),
        },
    }
}

/// `sqrt`.
pub(crate) fn try_sqrt<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Rational,
) -> Result<Approximation, Stop> {
    if rationals::is_negative(a) {
        Ok(Approximation::OutsideDomain)
    } else {
        let p = rationals::try_parts(host, a)?;
        let above = roots::try_exact_square_root(host, &p.numerator)?;
        let below = roots::try_exact_square_root(host, &p.denominator)?;
        square_root_of(host, &p, above, below)
    }
}

/// One over the exponential of a quotient, in units of 15 limbs.
fn decay<M: TableBuffer<u32>>(host: &mut M, x: &Fraction, size: usize) -> Result<Natural, Stop> {
    let unit = naturals::try_unit(host, 30)?;
    let exp = enclosures::try_exponential(host, x, size)?;
    Ok(naturals::try_divide(host, &unit, &exp)?.quotient)
}

/// As many limbs as the exponential of a number has at most, when the integer part of the number
/// is below 2^15.
fn size_of(whole: &Natural) -> usize {
    (3 * naturals::lowest_limb(whole) as usize + 3) / 64 + 1
}

/// Whether a number is less than a power of two.
fn is_below(whole: &Natural, exponent: usize) -> bool {
    naturals::bit_length(whole) <= exponent
}

/// The exponential of a number that is not below zero and has at most `size` limbs, with a sign
/// for the result.
fn growing<M: TableBuffer<u32>>(
    host: &mut M,
    negative: bool,
    x: &Fraction,
    size: usize,
) -> Result<Approximation, Stop> {
    let value = enclosures::try_exponential(host, x, size)?;
    decided(host, negative, &value)
}

/// The exponential of a number that is not above zero, from its distance to zero, with a sign
/// for the result.
fn shrinking<M: TableBuffer<u32>>(
    host: &mut M,
    negative: bool,
    x: &Fraction,
    size: usize,
) -> Result<Approximation, Stop> {
    let value = decay(host, x, size)?;
    decided(host, negative, &value)
}

/// The exponential of a number other than zero.
fn exp_of<M: TableBuffer<u32>>(host: &mut M, a: &Parts) -> Result<Approximation, Stop> {
    let whole = naturals::try_divide(host, &a.numerator, &a.denominator)?.quotient;
    if a.negative {
        if is_below(&whole, 8) {
            let size = size_of(&whole);
            let x = enclosures::try_shortened(host, &a.numerator, &a.denominator, size + 18)?;
            shrinking(host, false, &x, size)
        } else {
            Ok(nothing())
        }
    } else if is_below(&whole, 15) {
        let size = size_of(&whole);
        let x = enclosures::try_shortened(host, &a.numerator, &a.denominator, size + 18)?;
        growing(host, false, &x, size)
    } else {
        Ok(Approximation::TooLarge)
    }
}

/// `exp`.
pub(crate) fn try_exp<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Rational,
) -> Result<Approximation, Stop> {
    if rationals::is_zero(a) {
        Ok(unity())
    } else {
        let p = rationals::try_parts(host, a)?;
        exp_of(host, &p)
    }
}

/// The logarithm of a quotient above 1, with a sign.
fn log_of<M: TableBuffer<u32>>(
    host: &mut M,
    negative: bool,
    above: &Natural,
    below: &Natural,
) -> Result<Approximation, Stop> {
    let fine = enclosures::try_logarithm(host, above, below, 17)?;
    let value = naturals::try_without(host, &fine, 2)?;
    decided(host, negative, &value)
}

/// The logarithm of a number above zero.
fn log_positive<M: TableBuffer<u32>>(host: &mut M, a: &Parts) -> Result<Approximation, Stop> {
    match naturals::compare(&a.numerator, &a.denominator) {
        Order::Less => log_of(host, true, &a.denominator, &a.numerator),
        Order::Equal => Ok(nothing()),
        Order::Greater => log_of(host, false, &a.numerator, &a.denominator),
    }
}

/// `log`.
pub(crate) fn try_log<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Rational,
) -> Result<Approximation, Stop> {
    if rationals::is_negative(a) || rationals::is_zero(a) {
        Ok(Approximation::OutsideDomain)
    } else {
        let p = rationals::try_parts(host, a)?;
        log_positive(host, &p)
    }
}

/// The sine or the cosine of an angle after quarter turns, the one of an even number of them
/// first.
fn choice<M: TableBuffer<u32>>(
    host: &mut M,
    crossed: bool,
    even: &Natural,
    odd: &Natural,
) -> Result<Natural, Stop> {
    if crossed {
        naturals::try_copy(host, &odd.limbs)
    } else {
        naturals::try_copy(host, &even.limbs)
    }
}

/// The sine of a number other than zero, from that of its distance to zero.
fn sin_of<M: TableBuffer<u32>>(
    host: &mut M,
    negative: bool,
    x: &Angle,
) -> Result<Approximation, Stop> {
    let value = choice(host, x.crossed, &x.sine, &x.cosine)?;
    decided(host, negative != x.turned, &value)
}

/// `sin`.
pub(crate) fn try_sin<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Rational,
) -> Result<Approximation, Stop> {
    if rationals::is_zero(a) {
        Ok(nothing())
    } else {
        let p = rationals::try_parts(host, a)?;
        let value = enclosures::try_turns(host, &p.numerator, &p.denominator, 15)?;
        sin_of(host, p.negative, &value)
    }
}

/// The cosine of a number other than zero.
fn cos_of<M: TableBuffer<u32>>(host: &mut M, x: &Angle) -> Result<Approximation, Stop> {
    let value = choice(host, x.crossed, &x.cosine, &x.sine)?;
    decided(host, x.crossed != x.turned, &value)
}

/// `cos`.
pub(crate) fn try_cos<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Rational,
) -> Result<Approximation, Stop> {
    if rationals::is_zero(a) {
        Ok(unity())
    } else {
        let p = rationals::try_parts(host, a)?;
        let value = enclosures::try_turns(host, &p.numerator, &p.denominator, 15)?;
        cos_of(host, &value)
    }
}

/// The quotient of a sine and a cosine, not decided when the cosine is too near to zero.
fn tangent<M: TableBuffer<u32>>(
    host: &mut M,
    negative: bool,
    sine: &Natural,
    cosine: &Natural,
) -> Result<Approximation, Stop> {
    if naturals::limb_count(cosine) <= 23 {
        Ok(Approximation::NotDecided)
    } else {
        let value = enclosures::try_scaled(host, sine, cosine, 15)?;
        decided(host, negative, &value)
    }
}

/// The tangent of a number other than zero, from the angle of its distance to zero.
fn tan_of<M: TableBuffer<u32>>(
    host: &mut M,
    negative: bool,
    x: &Angle,
) -> Result<Approximation, Stop> {
    let sine = choice(host, x.crossed, &x.sine, &x.cosine)?;
    let cosine = choice(host, x.crossed, &x.cosine, &x.sine)?;
    tangent(host, negative != x.crossed, &sine, &cosine)
}

/// `tan`.
pub(crate) fn try_tan<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Rational,
) -> Result<Approximation, Stop> {
    if rationals::is_zero(a) {
        Ok(nothing())
    } else {
        let p = rationals::try_parts(host, a)?;
        let value = enclosures::try_turns(host, &p.numerator, &p.denominator, 31)?;
        tan_of(host, p.negative, &value)
    }
}

/// `atan`.
pub(crate) fn try_atan<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Rational,
) -> Result<Approximation, Stop> {
    if rationals::is_zero(a) {
        Ok(nothing())
    } else {
        let p = rationals::try_parts(host, a)?;
        let value = enclosures::try_arctangent(host, &p.numerator, &p.denominator, 15)?;
        decided(host, p.negative, &value)
    }
}

/// The arcsine of a number other than zero, from its distance to zero.
fn asin_of<M: TableBuffer<u32>>(host: &mut M, a: &Parts) -> Result<Approximation, Stop> {
    let rest = enclosures::try_arccosine(host, &a.numerator, &a.denominator, 15)?;
    let half = enclosures::try_half_pi(host, 15)?;
    let magnitude = naturals::try_difference(host, &half, &rest)?;
    decided(host, a.negative, &magnitude)
}

/// `asin`.
pub(crate) fn try_asin<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Rational,
) -> Result<Approximation, Stop> {
    let p = rationals::try_parts(host, a)?;
    if !naturals::at_most(&p.numerator, &p.denominator) {
        Ok(Approximation::OutsideDomain)
    } else if rationals::is_zero(a) {
        Ok(nothing())
    } else {
        asin_of(host, &p)
    }
}

/// The arccosine of a number below zero from that of its distance to zero, or itself.
fn reflected<M: TableBuffer<u32>>(
    host: &mut M,
    negative: bool,
    arccosine: Natural,
) -> Result<Natural, Stop> {
    if negative {
        let half = enclosures::try_half_pi(host, 15)?;
        let pi = naturals::try_scale(host, &half.limbs, 2, 0)?;
        naturals::try_difference(host, &pi, &arccosine)
    } else {
        Ok(arccosine)
    }
}

/// The arccosine of a number from -1 to 1 other than 1.
fn acos_of<M: TableBuffer<u32>>(host: &mut M, a: &Parts) -> Result<Approximation, Stop> {
    let magnitude = enclosures::try_arccosine(host, &a.numerator, &a.denominator, 15)?;
    let value = reflected(host, a.negative, magnitude)?;
    decided(host, false, &value)
}

/// Whether a number is one.
fn is_one(a: &Parts) -> bool {
    if a.negative {
        false
    } else {
        naturals::same(&a.numerator, &a.denominator)
    }
}

/// `acos`.
pub(crate) fn try_acos<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Rational,
) -> Result<Approximation, Stop> {
    let p = rationals::try_parts(host, a)?;
    if !naturals::at_most(&p.numerator, &p.denominator) {
        Ok(Approximation::OutsideDomain)
    } else if is_one(&p) {
        Ok(nothing())
    } else {
        acos_of(host, &p)
    }
}

/// A number that is not less than the exponent times the logarithm of a quotient that is at
/// least 1, and at most twice as much.
fn growth<M: TableBuffer<u32>>(
    host: &mut M,
    above: &Natural,
    below: &Natural,
    exponent: &Parts,
) -> Result<Natural, Stop> {
    let mantissa = enclosures::try_mantissa(host, above, below)?;
    let bits = naturals::try_small(host, mantissa.exponent as u32)?;
    let whole = naturals::try_multiply(host, &mantissa.divisor, &bits)?;
    let remainder = naturals::try_difference(host, above, &mantissa.divisor)?;
    let total = naturals::try_add(host, &whole, &remainder)?;
    let numerator = naturals::try_multiply(host, &total, &exponent.numerator)?;
    let denominator = naturals::try_multiply(host, &mantissa.divisor, &exponent.denominator)?;
    Ok(naturals::try_divide(host, &numerator, &denominator)?.quotient)
}

/// The limbs more that the units of a logarithm have for a product with an exponent.
fn more_limbs(exponent: &Parts) -> usize {
    if naturals::limb_count(&exponent.numerator) < naturals::limb_count(&exponent.denominator) {
        0
    } else {
        naturals::limb_count(&exponent.numerator) - naturals::limb_count(&exponent.denominator) + 1
    }
}

/// The exponent times the logarithm of a quotient that is at least 1.
fn exponent_of<M: TableBuffer<u32>>(
    host: &mut M,
    above: &Natural,
    below: &Natural,
    exponent: &Parts,
    size: usize,
) -> Result<Fraction, Stop> {
    let precision = size + 18;
    let more = more_limbs(exponent);
    let logarithm = enclosures::try_logarithm(host, above, below, precision + more)?;
    let product = naturals::try_multiply(host, &logarithm, &exponent.numerator)?;
    let quotient = naturals::try_divide(host, &product, &exponent.denominator)?.quotient;
    Ok(Fraction {
        above: naturals::try_without(host, &quotient, more)?,
        below: naturals::try_unit(host, precision)?,
    })
}

/// The power of a quotient above 1, for the distance of an exponent to zero, with its sign and a
/// sign for the result.
fn power_above<M: TableBuffer<u32>>(
    host: &mut M,
    negative: bool,
    inverted: bool,
    above: &Natural,
    below: &Natural,
    exponent: &Parts,
) -> Result<Approximation, Stop> {
    let whole = growth(host, above, below, exponent)?;
    if inverted {
        if is_below(&whole, 8) {
            let size = size_of(&whole);
            let x = exponent_of(host, above, below, exponent, size)?;
            shrinking(host, negative, &x, size)
        } else {
            Ok(nothing())
        }
    } else if is_below(&whole, 15) {
        let size = size_of(&whole);
        let x = exponent_of(host, above, below, exponent, size)?;
        growing(host, negative, &x, size)
    } else {
        Ok(Approximation::TooLarge)
    }
}

/// The power of a number, other than zero and not an exact power, as a real root.
fn irrational_power<M: TableBuffer<u32>>(
    host: &mut M,
    base: &Parts,
    exponent: &Parts,
) -> Result<Approximation, Stop> {
    let negative = rationals::power_is_negative(base, exponent);
    match naturals::compare(&base.numerator, &base.denominator) {
        Order::Less => power_above(
            host,
            negative,
            !exponent.negative,
            &base.denominator,
            &base.numerator,
            exponent,
        ),
        Order::Equal => Ok(unity()),
        Order::Greater => power_above(
            host,
            negative,
            exponent.negative,
            &base.numerator,
            &base.denominator,
            exponent,
        ),
    }
}

/// The power of a root, to the numerator of an exponent.
fn power_of_root<M: TableBuffer<u32>>(
    host: &mut M,
    above: Natural,
    below: Natural,
    base: &Parts,
    exponent: &Parts,
) -> Result<Approximation, Stop> {
    let root = rationals::try_ratio(host, base.negative, above, below)?;
    let count = naturals::try_copy(host, &exponent.numerator.limbs)?;
    let numerator = rationals::try_whole(host, exponent.negative, count)?;
    Ok(exactly(rationals::try_power(host, &root, &numerator)?))
}

/// The power of a number other than zero, from the exact roots of its parts.
fn power_with_roots<M: TableBuffer<u32>>(
    host: &mut M,
    base: &Parts,
    exponent: &Parts,
    above: Option<Natural>,
    below: Option<Natural>,
) -> Result<Approximation, Stop> {
    match above {
        None => irrational_power(host, base, exponent),
        Some(x) => match below {
            None => irrational_power(host, base, exponent),
            Some(y) => power_of_root(host, x, y, base, exponent),
        },
    }
}

/// The power of a number other than zero to an exponent that is not an integer.
fn power_of_nonzero<M: TableBuffer<u32>>(
    host: &mut M,
    base: &Parts,
    exponent: &Parts,
) -> Result<Approximation, Stop> {
    let above = roots::try_exact_root(host, &base.numerator, &exponent.denominator)?;
    let below = roots::try_exact_root(host, &base.denominator, &exponent.denominator)?;
    power_with_roots(host, base, exponent, above, below)
}

/// Whether a root is outside the domain: an even one of a number below zero.
fn is_even_root(base: &Parts, exponent: &Parts) -> bool {
    base.negative && !naturals::bit(&exponent.denominator, 0)
}

/// Whether an exponent is 1/2.
fn is_half<M: TableBuffer<u32>>(host: &mut M, exponent: &Parts) -> Result<bool, Stop> {
    if exponent.negative {
        Ok(false)
    } else if naturals::is_one(&exponent.numerator) {
        Ok(naturals::same(
            &exponent.denominator,
            &naturals::try_small(host, 2)?,
        ))
    } else {
        Ok(false)
    }
}

/// A power of zero to an exponent other than zero.
fn power_of_zero(exponent: &Parts) -> Approximation {
    if exponent.negative {
        Approximation::DivisionByZero
    } else {
        nothing()
    }
}

/// The power to an exponent that is not an integer.
fn root_power<M: TableBuffer<u32>>(
    host: &mut M,
    base: &Rational,
    exponent: &Rational,
) -> Result<Approximation, Stop> {
    let b = rationals::try_parts(host, base)?;
    let e = rationals::try_parts(host, exponent)?;
    if rationals::is_zero(base) {
        Ok(power_of_zero(&e))
    } else if is_even_root(&b, &e) {
        Ok(Approximation::OutsideDomain)
    } else if is_half(host, &e)? {
        try_sqrt(host, base)
    } else {
        power_of_nonzero(host, &b, &e)
    }
}

/// Whether a power is one of zero to an exponent below zero.
fn divides_by_zero(base: &Rational, exponent: &Rational) -> bool {
    rationals::is_negative(exponent) && rationals::is_zero(base)
}

/// The power to an exponent that is an integer.
fn integer_power<M: TableBuffer<u32>>(
    host: &mut M,
    base: &Rational,
    exponent: &Rational,
) -> Result<Approximation, Stop> {
    if divides_by_zero(base, exponent) {
        Ok(Approximation::DivisionByZero)
    } else {
        Ok(exactly(rationals::try_power(host, base, exponent)?))
    }
}

/// `pow`.
pub(crate) fn try_power<M: TableBuffer<u32>>(
    host: &mut M,
    base: &Rational,
    exponent: &Rational,
) -> Result<Approximation, Stop> {
    if rationals::is_integer(exponent) {
        integer_power(host, base, exponent)
    } else {
        root_power(host, base, exponent)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::storage::Reservations;

    #[test]
    fn exact_and_rounded_roots_preserve_the_callers_reservations() {
        let half = rationals::small_of(false, 1, 2);
        for (n, expected) in [
            (16, rationals::from_i64(4)),
            (
                2,
                rationals::small_of(
                    false,
                    7071067811865475244008443621,
                    5000000000000000000000000000,
                ),
            ),
        ] {
            let input = rationals::from_i64(n);
            for answer in [
                Reservations::check_prefixes(|host| try_sqrt(host, &input)),
                Reservations::check_prefixes(|host| try_power(host, &input, &half)),
            ] {
                let Approximation::Value(value) = answer else {
                    panic!("expected a nonnegative square root")
                };
                assert!(rationals::same(&value, &expected));
            }
        }
    }

    #[test]
    fn exact_powers_keep_their_sign_and_domain_on_retry() {
        let base = rationals::from_i64(-8);
        let third = rationals::small_of(false, 1, 3);
        let half = rationals::small_of(false, 1, 2);
        let negative = rationals::from_i64(-2);
        let Approximation::Value(root) =
            Reservations::check_prefixes(|host| try_power(host, &base, &third))
        else {
            panic!("expected the negative cube root")
        };
        assert!(rationals::same(&root, &negative));
        let Approximation::Value(inverse) =
            Reservations::check_prefixes(|host| try_power(host, &base, &negative))
        else {
            panic!("expected the reciprocal square")
        };
        assert!(rationals::same(
            &inverse,
            &rationals::small_of(false, 1, 64)
        ));
        assert!(matches!(
            Reservations::check_prefixes(|host| try_power(host, &base, &half)),
            Approximation::OutsideDomain
        ));
        assert!(matches!(
            Reservations::check_prefixes(|host| try_power(host, &rationals::zero(), &negative)),
            Approximation::DivisionByZero
        ));
    }

    #[test]
    fn transcendental_calls_stop_before_using_denied_buffers() {
        let half = rationals::small_of(false, 1, 2);
        for run in [
            try_exp::<Reservations>,
            try_log,
            try_sin,
            try_cos,
            try_tan,
            try_asin,
            try_acos,
            try_atan,
        ] {
            let mut granted = Reservations {
                sizes: vec![13],
                grants: usize::MAX,
            };
            assert!(matches!(
                run(&mut granted, &half),
                Ok(Approximation::Value(_))
            ));
            let last = granted.sizes.len() - 1;
            assert!(last > 2);
            for grants in [1, last / 2, last] {
                let mut host = Reservations {
                    sizes: vec![13],
                    grants,
                };
                assert!(matches!(run(&mut host, &half), Err(Stop::Refused)));
                assert_eq!(host.sizes, granted.sizes[..=grants]);
            }
        }
    }
}
