//! Enclosures of real values, for the approximate functions (`approximate` in
//! `engine/verification/lean/Specification/Ir/Primitives.lean`): natural numbers of units, where a unit is a
//! power of 2^-32, with an error that the proofs bound.

use crate::eval::storage::Stop;
use crate::math::naturals;
use crate::math::naturals::Natural;
use crate::math::roots;
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;
use crate::plan::types::copied;

/// A quotient of two natural numbers, the second not zero.
pub struct Fraction {
    pub above: Natural,
    pub below: Natural,
}

/// The units of a quotient, rounded down.
pub fn scaled(above: &Natural, below: &Natural, precision: usize) -> Natural {
    copied(try_scaled(&mut Direct, above, below, precision))
}

pub(crate) fn try_scaled<M: TableBuffer<u32>>(
    host: &mut M,
    above: &Natural,
    below: &Natural,
    precision: usize,
) -> Result<Natural, Stop> {
    let unit = naturals::try_unit(host, precision)?;
    let units = naturals::try_multiply(host, above, &unit)?;
    Ok(naturals::try_divide(host, &units, below)?.quotient)
}

/// A quotient, or its units when the divisor has more limbs than the units.
pub fn shortened(above: &Natural, below: &Natural, precision: usize) -> Fraction {
    copied(try_shortened(&mut Direct, above, below, precision))
}

pub(crate) fn try_shortened<M: TableBuffer<u32>>(
    host: &mut M,
    above: &Natural,
    below: &Natural,
    precision: usize,
) -> Result<Fraction, Stop> {
    if naturals::limb_count(below) <= precision {
        Ok(Fraction {
            above: naturals::try_copy(host, &above.limbs)?,
            below: naturals::try_copy(host, &below.limbs)?,
        })
    } else {
        Ok(Fraction {
            above: try_scaled(host, above, below, precision)?,
            below: naturals::try_unit(host, precision)?,
        })
    }
}

/// A number times a quotient, rounded down.
fn times<M: TableBuffer<u32>>(host: &mut M, a: &Natural, x: &Fraction) -> Result<Natural, Stop> {
    let product = naturals::try_multiply(host, a, &x.above)?;
    Ok(naturals::try_divide(host, &product, &x.below)?.quotient)
}

/// A number over a machine number, rounded down.
fn over<M: TableBuffer<u32>>(host: &mut M, a: &Natural, divisor: u32) -> Result<Natural, Stop> {
    let by = naturals::try_small(host, divisor)?;
    Ok(naturals::try_divide(host, a, &by)?.quotient)
}

/// The sums of the terms of the exponential series whose places leave 0, 1, 2 and 3 when divided
/// by 4, with the next term and its place.
pub struct Taylor {
    zeroth: Natural,
    first: Natural,
    second: Natural,
    third: Natural,
    term: Natural,
    count: u32,
}

/// The term of the exponential series after one, at a place.
fn next_term<M: TableBuffer<u32>>(
    host: &mut M,
    term: &Natural,
    x: &Fraction,
    place: u32,
) -> Result<Natural, Stop> {
    let product = times(host, term, x)?;
    over(host, &product, place)
}

/// The sums with four terms more.
fn taylor_round<M: TableBuffer<u32>>(
    host: &mut M,
    sums: Taylor,
    x: &Fraction,
) -> Result<Taylor, Stop> {
    let first = next_term(host, &sums.term, x, sums.count + 1)?;
    let second = next_term(host, &first, x, sums.count + 2)?;
    let third = next_term(host, &second, x, sums.count + 3)?;
    let term = next_term(host, &third, x, sums.count + 4)?;
    Ok(Taylor {
        zeroth: naturals::try_add(host, &sums.zeroth, &sums.term)?,
        first: naturals::try_add(host, &sums.first, &first)?,
        second: naturals::try_add(host, &sums.second, &second)?,
        third: naturals::try_add(host, &sums.third, &third)?,
        term,
        count: sums.count + 4,
    })
}

/// The sums of the exponential series of a quotient up to 2.
fn taylor<M: TableBuffer<u32>>(
    host: &mut M,
    x: &Fraction,
    precision: usize,
) -> Result<Taylor, Stop> {
    let mut sums = Taylor {
        zeroth: naturals::zero(),
        first: naturals::zero(),
        second: naturals::zero(),
        third: naturals::zero(),
        term: naturals::try_unit(host, precision)?,
        count: 0,
    };
    while !naturals::is_zero(&sums.term) {
        sums = taylor_round(host, sums, x)?;
    }
    Ok(sums)
}

/// The sums of the odd powers over their exponents, of every other power, with the next power
/// and its exponent.
struct Powers {
    even: Natural,
    odd: Natural,
    power: Natural,
    exponent: u32,
}

/// The sums with two powers more.
fn powers_round<M: TableBuffer<u32>>(
    host: &mut M,
    sums: Powers,
    square: &Fraction,
) -> Result<Powers, Stop> {
    let next = times(host, &sums.power, square)?;
    let current_term = over(host, &sums.power, sums.exponent)?;
    let even = naturals::try_add(host, &sums.even, &current_term)?;
    let next_term = over(host, &next, sums.exponent + 2)?;
    Ok(Powers {
        even,
        odd: naturals::try_add(host, &sums.odd, &next_term)?,
        power: times(host, &next, square)?,
        exponent: sums.exponent + 4,
    })
}

/// The sums of the odd powers of a quotient up to 1/2.
fn powers<M: TableBuffer<u32>>(
    host: &mut M,
    x: &Fraction,
    precision: usize,
) -> Result<Powers, Stop> {
    let square = Fraction {
        above: naturals::try_multiply(host, &x.above, &x.above)?,
        below: naturals::try_multiply(host, &x.below, &x.below)?,
    };
    let unit = naturals::try_unit(host, precision)?;
    let mut sums = Powers {
        even: naturals::zero(),
        odd: naturals::zero(),
        power: times(host, &unit, x)?,
        exponent: 1,
    };
    while !naturals::is_zero(&sums.power) {
        sums = powers_round(host, sums, &square)?;
    }
    Ok(sums)
}

/// The arctangent of a quotient up to 1/2.
fn arctangent_series<M: TableBuffer<u32>>(
    host: &mut M,
    x: &Fraction,
    precision: usize,
) -> Result<Natural, Stop> {
    let sums = powers(host, x, precision)?;
    naturals::try_difference(host, &sums.even, &sums.odd)
}

/// The inverse hyperbolic tangent of a quotient up to 1/2.
fn area_tangent_series<M: TableBuffer<u32>>(
    host: &mut M,
    x: &Fraction,
    precision: usize,
) -> Result<Natural, Stop> {
    let sums = powers(host, x, precision)?;
    naturals::try_add(host, &sums.even, &sums.odd)
}

/// One over a machine number.
fn inverse<M: TableBuffer<u32>>(host: &mut M, x: u32) -> Result<Fraction, Stop> {
    Ok(Fraction {
        above: naturals::try_small(host, 1)?,
        below: naturals::try_small(host, x)?,
    })
}

/// Half of pi, by Machin's formula.
pub fn half_pi(precision: usize) -> Natural {
    copied(try_half_pi(&mut Direct, precision))
}

pub(crate) fn try_half_pi<M: TableBuffer<u32>>(
    host: &mut M,
    precision: usize,
) -> Result<Natural, Stop> {
    let x = inverse(host, 5)?;
    let fifth = arctangent_series(host, &x, precision)?;
    let y = inverse(host, 239)?;
    let rest = arctangent_series(host, &y, precision)?;
    let eight = naturals::try_small(host, 8)?;
    let multiple = naturals::try_multiply(host, &fifth, &eight)?;
    let double = naturals::try_scale(host, &rest.limbs, 2, 0)?;
    naturals::try_difference(host, &multiple, &double)
}

/// The arctangent of a quotient from 1/2 to 1.
fn arctangent_upper<M: TableBuffer<u32>>(
    host: &mut M,
    above: &Natural,
    below: &Natural,
    precision: usize,
) -> Result<Natural, Stop> {
    let twice_above = naturals::try_scale(host, &above.limbs, 2, 0)?;
    let numerator = naturals::try_difference(host, &twice_above, below)?;
    let twice_below = naturals::try_scale(host, &below.limbs, 2, 0)?;
    let denominator = naturals::try_add(host, &twice_below, above)?;
    let x = try_shortened(host, &numerator, &denominator, precision)?;
    let half = inverse(host, 2)?;
    let initial = arctangent_series(host, &half, precision)?;
    let remaining = arctangent_series(host, &x, precision)?;
    naturals::try_add(host, &initial, &remaining)
}

/// The arctangent of a quotient up to 1.
fn arctangent_unit<M: TableBuffer<u32>>(
    host: &mut M,
    above: &Natural,
    below: &Natural,
    precision: usize,
) -> Result<Natural, Stop> {
    let twice = naturals::try_scale(host, &above.limbs, 2, 0)?;
    if naturals::at_most(&twice, below) {
        let x = try_shortened(host, above, below, precision)?;
        arctangent_series(host, &x, precision)
    } else {
        arctangent_upper(host, above, below, precision)
    }
}

/// The arctangent of a quotient.
pub fn arctangent(above: &Natural, below: &Natural, precision: usize) -> Natural {
    copied(try_arctangent(&mut Direct, above, below, precision))
}

pub(crate) fn try_arctangent<M: TableBuffer<u32>>(
    host: &mut M,
    above: &Natural,
    below: &Natural,
    precision: usize,
) -> Result<Natural, Stop> {
    if naturals::at_most(above, below) {
        arctangent_unit(host, above, below, precision)
    } else {
        let quarter = try_half_pi(host, precision)?;
        let angle = arctangent_unit(host, below, above, precision)?;
        naturals::try_difference(host, &quarter, &angle)
    }
}

/// The arccosine of a quotient up to 1.
pub fn arccosine(above: &Natural, below: &Natural, precision: usize) -> Natural {
    copied(try_arccosine(&mut Direct, above, below, precision))
}

pub(crate) fn try_arccosine<M: TableBuffer<u32>>(
    host: &mut M,
    above: &Natural,
    below: &Natural,
    precision: usize,
) -> Result<Natural, Stop> {
    let difference = naturals::try_difference(host, below, above)?;
    let sum = naturals::try_add(host, below, above)?;
    let square = try_scaled(host, &difference, &sum, 2 * precision)?;
    let root = roots::try_square_root(host, &square)?;
    let unit = naturals::try_unit(host, precision)?;
    let half = arctangent_unit(host, &root, &unit, precision)?;
    naturals::try_scale(host, &half.limbs, 2, 0)
}

/// The sine and the cosine of an angle, or of what is left of it after quarter turns: the
/// quarter turns are odd or not, and their halves are.
pub struct Angle {
    pub sine: Natural,
    pub cosine: Natural,
    pub crossed: bool,
    pub turned: bool,
}

/// The sine and the cosine of an angle in units, up to 2.
fn angle<M: TableBuffer<u32>>(
    host: &mut M,
    rest: Natural,
    crossed: bool,
    turned: bool,
    precision: usize,
) -> Result<Angle, Stop> {
    let x = Fraction {
        above: rest,
        below: naturals::try_unit(host, precision)?,
    };
    let sums = taylor(host, &x, precision)?;
    Ok(Angle {
        sine: naturals::try_difference(host, &sums.first, &sums.third)?,
        cosine: naturals::try_difference(host, &sums.zeroth, &sums.second)?,
        crossed,
        turned,
    })
}

/// The sine and the cosine of a quotient.
pub fn turns(above: &Natural, below: &Natural, precision: usize) -> Angle {
    copied(try_turns(&mut Direct, above, below, precision))
}

pub(crate) fn try_turns<M: TableBuffer<u32>>(
    host: &mut M,
    above: &Natural,
    below: &Natural,
    precision: usize,
) -> Result<Angle, Stop> {
    let integers = naturals::limb_count(&naturals::try_divide(host, above, below)?.quotient);
    let fine = precision + integers;
    let units = try_scaled(host, above, below, fine)?;
    let quarter = try_half_pi(host, fine)?;
    let division = naturals::try_divide(host, &units, &quarter)?;
    let rest = naturals::try_without(host, &division.remainder, integers)?;
    angle(
        host,
        rest,
        naturals::bit(&division.quotient, 0),
        naturals::bit(&division.quotient, 1),
        precision,
    )
}

fn square_at<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Natural,
    precision: usize,
) -> Result<Natural, Stop> {
    let square = naturals::try_multiply(host, a, a)?;
    naturals::try_without(host, &square, precision)
}

/// The power of a number in units to a power of two.
fn squared<M: TableBuffer<u32>>(
    host: &mut M,
    mut a: Natural,
    count: usize,
    precision: usize,
) -> Result<Natural, Stop> {
    let mut i = 0;
    while i < count {
        a = square_at(host, &a, precision)?;
        i += 1;
    }
    Ok(a)
}

/// The sum of the exponential series of a quotient up to 2.
fn exponential_series<M: TableBuffer<u32>>(
    host: &mut M,
    x: &Fraction,
    precision: usize,
) -> Result<Natural, Stop> {
    let sums = taylor(host, x, precision)?;
    let first = naturals::try_add(host, &sums.zeroth, &sums.first)?;
    let second = naturals::try_add(host, &sums.second, &sums.third)?;
    naturals::try_add(host, &first, &second)
}

/// The exponential of a quotient below 2^15 that is at most `size` limbs, in units of 15 limbs.
pub fn exponential(x: &Fraction, size: usize) -> Natural {
    copied(try_exponential(&mut Direct, x, size))
}

pub(crate) fn try_exponential<M: TableBuffer<u32>>(
    host: &mut M,
    x: &Fraction,
    size: usize,
) -> Result<Natural, Stop> {
    let precision = size + 18;
    let halvings = 23 + precision / 20;
    let above = naturals::try_copy(host, &x.above.limbs)?;
    let factor = naturals::try_power_of_two(host, halvings)?;
    let reduced = Fraction {
        above,
        below: naturals::try_multiply(host, &x.below, &factor)?,
    };
    let series = exponential_series(host, &reduced, precision)?;
    let expanded = squared(host, series, halvings, precision)?;
    naturals::try_without(host, &expanded, size + 3)
}

/// The quotient of two numbers as a power of two times what is left.
pub struct Mantissa {
    pub exponent: usize,
    pub divisor: Natural,
}

/// The second number times a power of two.
fn mantissa_of<M: TableBuffer<u32>>(
    host: &mut M,
    below: &Natural,
    exponent: usize,
) -> Result<Mantissa, Stop> {
    let factor = naturals::try_power_of_two(host, exponent)?;
    Ok(Mantissa {
        exponent,
        divisor: naturals::try_multiply(host, below, &factor)?,
    })
}

/// The greatest power of two times the second number that is at most the first, which is not the
/// less.
pub fn mantissa(above: &Natural, below: &Natural) -> Mantissa {
    copied(try_mantissa(&mut Direct, above, below))
}

pub(crate) fn try_mantissa<M: TableBuffer<u32>>(
    host: &mut M,
    above: &Natural,
    below: &Natural,
) -> Result<Mantissa, Stop> {
    let bits = naturals::bit_length(above) - naturals::bit_length(below);
    let first = mantissa_of(host, below, bits)?;
    if naturals::at_most(&first.divisor, above) {
        Ok(first)
    } else {
        mantissa_of(host, below, bits - 1)
    }
}

/// The inverse hyperbolic tangent of 1/3 as many times as the exponent: half the logarithm of
/// the power of two.
fn half_log_of_power<M: TableBuffer<u32>>(
    host: &mut M,
    exponent: usize,
    precision: usize,
) -> Result<Natural, Stop> {
    if exponent == 0 {
        Ok(naturals::zero())
    } else {
        let third = inverse(host, 3)?;
        let series = area_tangent_series(host, &third, precision)?;
        let factor = naturals::try_small(host, exponent as u32)?;
        naturals::try_multiply(host, &series, &factor)
    }
}

/// The logarithm of a quotient that is at least 1.
pub fn logarithm(above: &Natural, below: &Natural, precision: usize) -> Natural {
    copied(try_logarithm(&mut Direct, above, below, precision))
}

pub(crate) fn try_logarithm<M: TableBuffer<u32>>(
    host: &mut M,
    above: &Natural,
    below: &Natural,
    precision: usize,
) -> Result<Natural, Stop> {
    let parts = try_mantissa(host, above, below)?;
    let numerator = naturals::try_difference(host, above, &parts.divisor)?;
    let denominator = naturals::try_add(host, above, &parts.divisor)?;
    let x = try_shortened(host, &numerator, &denominator, precision)?;
    let power = half_log_of_power(host, parts.exponent, precision)?;
    let fraction = area_tangent_series(host, &x, precision)?;
    let sum = naturals::try_add(host, &power, &fraction)?;
    naturals::try_scale(host, &sum.limbs, 2, 0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::storage::Reservations;

    #[test]
    fn half_unit_series_preserve_each_earlier_reservation() {
        let half = Fraction {
            above: naturals::one(),
            below: naturals::small(2),
        };
        let terms = Reservations::check_prefixes(|host| taylor(host, &half, 1));
        assert_eq!(terms.count, 12);
        assert!(naturals::is_zero(&terms.term));
        assert_eq!(terms.zeroth.limbs, naturals::from_u64(4_306_152_522).limbs);
        assert_eq!(terms.first.limbs, [2_148_602_152]);
        assert_eq!(terms.second.limbs, [536_964_119]);
        assert_eq!(terms.third.limbs, [89_485_142]);

        let odd = Reservations::check_prefixes(|host| powers(host, &half, 1));
        assert_eq!(odd.exponent, 33);
        assert!(naturals::is_zero(&odd.power));
        assert_eq!(odd.even.limbs, [2_175_301_618]);
        assert_eq!(odd.odd.limbs, [183_950_302]);
    }

    #[test]
    fn repeated_squaring_preserves_the_scale_and_every_reservation() {
        let input = naturals::from_u64(3 << 31);
        let eighth = Reservations::check_prefixes(|host| squared(host, input.clone(), 3, 1));
        assert_eq!(eighth.limbs, naturals::from_u64(3_u64.pow(8) << 24).limbs);
    }
}
