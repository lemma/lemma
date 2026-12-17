//! Rational numbers, for the exact arithmetic of `Fits` and `exact` in
//! `engine/verification/lean/Specification/Ir/Primitives.lean`.
//!
//! A number has one representation: the small form when its numerator and its denominator in
//! lowest terms are below 2^127 in magnitude, the large form otherwise. Equal numbers are equal
//! representations. Arithmetic on small numbers works on machine numbers below 2^256
//! (`math::wide`) and allocates only when its result is large.

use crate::math::naturals;
use crate::math::naturals::Natural;
use crate::math::orders::{is_less, Order};
use crate::math::wide;
use crate::math::wide::Wide;

/// A number in the small form: in lowest terms, the denominator above zero, the numerator and the
/// denominator below 2^127 in magnitude.
#[derive(Clone, Copy)]
pub struct Small {
    pub(crate) numerator: i128,
    pub(crate) denominator: i128,
}

/// A number as a sign and two natural numbers: in lowest terms, the denominator not zero, zero
/// not negative. In a `Rational::Large` the numerator or the denominator is at least 2^127.
#[derive(Clone)]
pub struct Parts {
    pub(crate) negative: bool,
    pub(crate) numerator: Natural,
    pub(crate) denominator: Natural,
}

impl Parts {
    /// Whether the stored value is less than zero.
    pub fn is_negative(&self) -> bool {
        self.negative
    }

    /// The magnitude of the numerator in lowest terms.
    pub fn numerator(&self) -> &Natural {
        &self.numerator
    }

    /// The positive denominator in lowest terms.
    pub fn denominator(&self) -> &Natural {
        &self.denominator
    }
}

/// A rational number, in the small form when it fits and in the large form otherwise.
#[derive(Clone)]
pub enum Rational {
    Small(Small),
    Large(Parts),
}

/// A number within the limit of exact arithmetic, or that it is beyond the limit.
pub enum Exact {
    Value(Rational),
    TooLarge,
}

/// How a number is rounded to a whole multiple.
#[derive(Clone, Copy)]
pub(crate) enum Rounding {
    Down,
    Up,
    Nearest,
}

/// The distance of a small numerator to zero.
fn magnitude_of(n: i128) -> u128 {
    if n < 0 {
        (-n) as u128
    } else {
        n as u128
    }
}

/// A small number from a sign and two magnitudes below 2^127 in lowest terms; zero is not
/// negative.
fn small_of(negative: bool, numerator: u128, denominator: u128) -> Rational {
    let n = numerator as i128;
    Rational::Small(Small {
        numerator: if negative { -n } else { n },
        denominator: denominator as i128,
    })
}

/// A number from parts in lowest terms, the denominator not zero.
fn lowest(negative: bool, numerator: Natural, denominator: Natural) -> Rational {
    if naturals::below_top(&numerator) && naturals::below_top(&denominator) {
        small_of(
            negative,
            naturals::to_u128(&numerator),
            naturals::to_u128(&denominator),
        )
    } else {
        Rational::Large(Parts {
            negative,
            numerator,
            denominator,
        })
    }
}

/// A natural number below 2^256.
fn natural_of(a: Wide) -> Natural {
    naturals::add(
        &naturals::from_u128(a.low),
        &naturals::multiply(&naturals::from_u128(a.high), &naturals::unit(4)),
    )
}

/// A number from parts below 2^256 in lowest terms, the denominator not zero.
fn lowest_wide(negative: bool, numerator: Wide, denominator: Wide) -> Rational {
    if wide::below_top(numerator) && wide::below_top(denominator) {
        small_of(negative, numerator.low, denominator.low)
    } else {
        Rational::Large(Parts {
            negative,
            numerator: natural_of(numerator),
            denominator: natural_of(denominator),
        })
    }
}

/// The quotient of two natural numbers with a sign, the second not zero.
pub fn ratio(negative: bool, numerator: Natural, denominator: Natural) -> Rational {
    let divisor = naturals::gcd(&numerator, &denominator);
    if naturals::is_one(&divisor) {
        lowest(negative, numerator, denominator)
    } else {
        lowest(
            negative,
            naturals::divide(&numerator, &divisor).quotient,
            naturals::divide(&denominator, &divisor).quotient,
        )
    }
}

/// The quotient of two numbers below 2^256 with a sign, the second not zero and below 2^255.
fn ratio_wide(negative: bool, numerator: Wide, denominator: Wide) -> Rational {
    if wide::is_one(denominator) {
        return lowest_wide(negative, numerator, denominator);
    }
    let divisor = wide::gcd(numerator, denominator);
    if wide::is_one(divisor) {
        lowest_wide(negative, numerator, denominator)
    } else {
        lowest_wide(
            negative,
            wide::divide(numerator, divisor).quotient,
            wide::divide(denominator, divisor).quotient,
        )
    }
}

/// A natural number with a sign.
pub fn whole(negative: bool, magnitude: Natural) -> Rational {
    lowest(negative, magnitude, naturals::one())
}

/// Zero.
pub fn zero() -> Rational {
    small_of(false, 0, 1)
}

/// One.
pub fn one() -> Rational {
    small_of(false, 1, 1)
}

/// The distance of a machine integer to zero.
pub fn magnitude(x: i64) -> u64 {
    if x < 0 {
        -(x + 1) as u64 + 1
    } else {
        x as u64
    }
}

/// A machine integer as a rational number.
pub fn from_i64(x: i64) -> Rational {
    small_of(x < 0, magnitude(x) as u128, 1)
}

/// Returns the exact stored fraction in lowest terms, including for a result of approximation.
/// Reading it adds no rounding. The sign applies to the numerator and the denominator is
/// positive. Zero is nonnegative with numerator zero and denominator one.
///
/// Both magnitudes use base 2^32, least significant limb first, with no leading zeros.
/// Zero has no limbs. This converts a small number or clones the parts of a large one.
/// The accessors borrow the magnitudes without further copies.
pub fn parts(a: &Rational) -> Parts {
    match a {
        Rational::Small(x) => Parts {
            negative: x.numerator < 0,
            numerator: naturals::from_u128(magnitude_of(x.numerator)),
            denominator: naturals::from_u128(x.denominator as u128),
        },
        Rational::Large(x) => x.clone(),
    }
}

/// An integer in the small form, or none.
pub fn small_integer(a: &Rational) -> Option<i128> {
    match a {
        Rational::Small(x) => {
            if x.denominator == 1 {
                Some(x.numerator)
            } else {
                None
            }
        }
        Rational::Large(_) => None,
    }
}

/// Whether two numbers are equal: their representations are, since each number has one.
pub fn same(a: &Rational, b: &Rational) -> bool {
    match (a, b) {
        (Rational::Small(x), Rational::Small(y)) => {
            x.numerator == y.numerator && x.denominator == y.denominator
        }
        (Rational::Large(x), Rational::Large(y)) => {
            x.negative == y.negative
                && naturals::same(&x.numerator, &y.numerator)
                && naturals::same(&x.denominator, &y.denominator)
        }
        (Rational::Small(_), Rational::Large(_)) => false,
        (Rational::Large(_), Rational::Small(_)) => false,
    }
}

/// A number when its numerator and its denominator have at most 32768 bits.
pub fn within(a: Rational) -> Exact {
    if fits(&a) {
        Exact::Value(a)
    } else {
        Exact::TooLarge
    }
}

/// Whether the numerator and the denominator have at most 32768 bits.
pub fn fits(a: &Rational) -> bool {
    match a {
        Rational::Small(_) => true,
        Rational::Large(x) => {
            if naturals::within(&x.numerator) {
                naturals::within(&x.denominator)
            } else {
                false
            }
        }
    }
}

/// Whether a number is zero.
pub fn is_zero(a: &Rational) -> bool {
    match a {
        Rational::Small(x) => x.numerator == 0,
        Rational::Large(x) => naturals::is_zero(&x.numerator),
    }
}

/// Whether a number is less than zero.
pub fn is_negative(a: &Rational) -> bool {
    match a {
        Rational::Small(x) => x.numerator < 0,
        Rational::Large(x) => x.negative,
    }
}

/// Whether a number is an integer.
pub fn is_integer(a: &Rational) -> bool {
    match a {
        Rational::Small(x) => x.denominator == 1,
        Rational::Large(x) => naturals::is_one(&x.denominator),
    }
}

/// A number with the other sign.
pub fn negate(a: &Rational) -> Rational {
    match a {
        Rational::Small(x) => Rational::Small(Small {
            numerator: -x.numerator,
            denominator: x.denominator,
        }),
        Rational::Large(x) => Rational::Large(Parts {
            negative: !x.negative,
            numerator: x.numerator.clone(),
            denominator: x.denominator.clone(),
        }),
    }
}

/// The distance to zero, `abs`.
pub fn absolute(a: &Rational) -> Rational {
    match a {
        Rational::Small(x) => Rational::Small(Small {
            numerator: magnitude_of(x.numerator) as i128,
            denominator: x.denominator,
        }),
        Rational::Large(x) => Rational::Large(Parts {
            negative: false,
            numerator: x.numerator.clone(),
            denominator: x.denominator.clone(),
        }),
    }
}

/// The magnitudes of the numerator of one small number and the denominator of another, times.
fn cross(x: &Small, y: &Small) -> Wide {
    wide::product(magnitude_of(x.numerator), y.denominator as u128)
}

/// The product of the denominators of two small numbers.
fn denominators(x: &Small, y: &Small) -> Wide {
    wide::product(x.denominator as u128, y.denominator as u128)
}

/// The order of two small numbers.
fn compare_small(x: &Small, y: &Small) -> Order {
    if x.numerator < 0 {
        if y.numerator < 0 {
            wide::compare(cross(y, x), cross(x, y))
        } else {
            Order::Less
        }
    } else if y.numerator < 0 {
        Order::Greater
    } else {
        wide::compare(cross(x, y), cross(y, x))
    }
}

/// The order of the distances of two numbers to zero.
fn compare_magnitudes(a: &Parts, b: &Parts) -> Order {
    naturals::compare(
        &naturals::multiply(&a.numerator, &b.denominator),
        &naturals::multiply(&b.numerator, &a.denominator),
    )
}

/// The order of two numbers as parts.
fn compare_parts(a: &Parts, b: &Parts) -> Order {
    if a.negative {
        if b.negative {
            compare_magnitudes(b, a)
        } else {
            Order::Less
        }
    } else if b.negative {
        Order::Greater
    } else {
        compare_magnitudes(a, b)
    }
}

/// The order of two rational numbers.
pub fn compare(a: &Rational, b: &Rational) -> Order {
    match (a, b) {
        (Rational::Small(x), Rational::Small(y)) => compare_small(x, y),
        _ => compare_parts(&parts(a), &parts(b)),
    }
}

/// The sum of two natural numbers with signs, over a denominator.
fn sum(
    a_negative: bool,
    a: &Natural,
    b_negative: bool,
    b: &Natural,
    denominator: Natural,
) -> Rational {
    if a_negative == b_negative {
        ratio(a_negative, naturals::add(a, b), denominator)
    } else {
        match naturals::compare(a, b) {
            Order::Less => ratio(b_negative, naturals::subtract(b, a), denominator),
            Order::Equal => zero(),
            Order::Greater => ratio(a_negative, naturals::subtract(a, b), denominator),
        }
    }
}

/// The sum of two numbers below 2^254 with signs, over a denominator below 2^254.
fn sum_wide(a_negative: bool, a: Wide, b_negative: bool, b: Wide, denominator: Wide) -> Rational {
    if a_negative == b_negative {
        ratio_wide(a_negative, wide::add(a, b), denominator)
    } else {
        match wide::compare(a, b) {
            Order::Less => ratio_wide(b_negative, wide::subtract(b, a), denominator),
            Order::Equal => zero(),
            Order::Greater => ratio_wide(a_negative, wide::subtract(a, b), denominator),
        }
    }
}

/// The sum of two numbers as parts, the second with the sign that is given.
fn sum_parts(a: &Parts, b: &Parts, b_negative: bool) -> Exact {
    within(sum_for_order(a, b, b_negative))
}

pub(super) fn sum_for_order(a: &Parts, b: &Parts, b_negative: bool) -> Rational {
    sum(
        a.negative,
        &naturals::multiply(&a.numerator, &b.denominator),
        b_negative,
        &naturals::multiply(&b.numerator, &a.denominator),
        naturals::multiply(&a.denominator, &b.denominator),
    )
}

/// The sum of two numbers, the second with the other sign when `flip`.
fn sum_signed(a: &Rational, b: &Rational, flip: bool) -> Exact {
    match (a, b) {
        (Rational::Small(x), Rational::Small(y)) => within(sum_wide(
            x.numerator < 0,
            cross(x, y),
            (y.numerator < 0) != flip,
            cross(y, x),
            denominators(x, y),
        )),
        _ => {
            let p = parts(b);
            let b_negative = p.negative != flip;
            sum_parts(&parts(a), &p, b_negative)
        }
    }
}

/// `add`.
pub fn add(a: &Rational, b: &Rational) -> Exact {
    sum_signed(a, b, false)
}

/// `sub`.
pub fn subtract(a: &Rational, b: &Rational) -> Exact {
    sum_signed(a, b, true)
}

/// `mul` of two numbers as parts.
fn multiply_parts(a: &Parts, b: &Parts) -> Exact {
    within(product_for_order(a, b))
}

pub(super) fn product_for_order(a: &Parts, b: &Parts) -> Rational {
    ratio(
        a.negative != b.negative,
        naturals::multiply(&a.numerator, &b.numerator),
        naturals::multiply(&a.denominator, &b.denominator),
    )
}

/// `div` of two numbers as parts, with a divisor that is not zero.
fn divide_parts(a: &Parts, b: &Parts) -> Exact {
    within(ratio(
        a.negative != b.negative,
        naturals::multiply(&a.numerator, &b.denominator),
        naturals::multiply(&a.denominator, &b.numerator),
    ))
}

/// `mul`.
pub fn multiply(a: &Rational, b: &Rational) -> Exact {
    match (a, b) {
        (Rational::Small(x), Rational::Small(y)) => within(ratio_wide(
            (x.numerator < 0) != (y.numerator < 0),
            wide::product(magnitude_of(x.numerator), magnitude_of(y.numerator)),
            denominators(x, y),
        )),
        _ => multiply_parts(&parts(a), &parts(b)),
    }
}

/// `div`, with a divisor that is not zero.
pub fn divide(a: &Rational, b: &Rational) -> Exact {
    match (a, b) {
        (Rational::Small(x), Rational::Small(y)) => within(ratio_wide(
            (x.numerator < 0) != (y.numerator < 0),
            cross(x, y),
            cross(y, x),
        )),
        _ => divide_parts(&parts(a), &parts(b)),
    }
}

/// The remainder that goes with a quotient rounded down, for operands of the same sign or not.
fn floored(same: bool, rest: Natural, divisor: &Natural) -> Natural {
    if same || naturals::is_zero(&rest) {
        rest
    } else {
        naturals::subtract(divisor, &rest)
    }
}

/// `floored` below 2^256.
fn floored_wide(same: bool, rest: Wide, divisor: Wide) -> Wide {
    if same || wide::is_zero(rest) {
        rest
    } else {
        wide::subtract(divisor, rest)
    }
}

/// `mod` of two numbers as parts, with a divisor that is not zero.
fn modulo_parts(a: &Parts, b: &Parts) -> Exact {
    let divisor = naturals::multiply(&b.numerator, &a.denominator);
    let rest =
        naturals::divide(&naturals::multiply(&a.numerator, &b.denominator), &divisor).remainder;
    within(ratio(
        b.negative,
        floored(a.negative == b.negative, rest, &divisor),
        naturals::multiply(&a.denominator, &b.denominator),
    ))
}

/// `mod`, with a divisor that is not zero: `a - b * floor(a / b)`.
pub fn modulo(a: &Rational, b: &Rational) -> Exact {
    match (a, b) {
        (Rational::Small(x), Rational::Small(y)) => {
            let divisor = cross(y, x);
            let rest = wide::divide(cross(x, y), divisor).remainder;
            within(ratio_wide(
                y.numerator < 0,
                floored_wide((x.numerator < 0) == (y.numerator < 0), rest, divisor),
                denominators(x, y),
            ))
        }
        _ => modulo_parts(&parts(a), &parts(b)),
    }
}

/// Whether twice a remainder is at least the divisor.
fn at_least_half(rest: &Natural, divisor: &Natural) -> bool {
    match naturals::compare(&naturals::double(rest), divisor) {
        Order::Less => false,
        Order::Equal => true,
        Order::Greater => true,
    }
}

/// Whether a quotient is rounded away from zero.
fn goes_away(rounding: Rounding, negative: bool, rest: &Natural, divisor: &Natural) -> bool {
    match rounding {
        Rounding::Down => negative && !naturals::is_zero(rest),
        Rounding::Up => !negative && !naturals::is_zero(rest),
        Rounding::Nearest => at_least_half(rest, divisor),
    }
}

/// `goes_away` below 2^255.
fn goes_away_wide(rounding: Rounding, negative: bool, rest: Wide, divisor: Wide) -> bool {
    match rounding {
        Rounding::Down => negative && !wide::is_zero(rest),
        Rounding::Up => !negative && !wide::is_zero(rest),
        Rounding::Nearest => !is_less(wide::compare(wide::doubled(rest, 0), divisor)),
    }
}

/// A quotient, or one more.
fn away(quotient: Natural, one_more: bool) -> Natural {
    if one_more {
        naturals::add(&quotient, &naturals::one())
    } else {
        quotient
    }
}

/// A quotient of natural numbers, with a sign, rounded to a whole number.
fn rounded(rounding: Rounding, negative: bool, a: &Natural, b: &Natural) -> Natural {
    let division = naturals::divide(a, b);
    let one_more = goes_away(rounding, negative, &division.remainder, b);
    away(division.quotient, one_more)
}

/// `rounded` of numbers below 2^255, the second not zero.
fn rounded_wide(rounding: Rounding, negative: bool, a: Wide, b: Wide) -> Wide {
    let division = wide::divide(a, b);
    if goes_away_wide(rounding, negative, division.remainder, b) {
        wide::add(division.quotient, wide::from_u128(1))
    } else {
        division.quotient
    }
}

/// A number as parts rounded to a whole multiple of a step that is greater than zero.
fn round_parts(rounding: Rounding, a: &Parts, step: &Parts) -> Exact {
    let quotient = rounded(
        rounding,
        a.negative,
        &naturals::multiply(&a.numerator, &step.denominator),
        &naturals::multiply(&a.denominator, &step.numerator),
    );
    within(ratio(
        a.negative,
        naturals::multiply(&quotient, &step.numerator),
        step.denominator.clone(),
    ))
}

/// A small number rounded to a whole multiple of a small step that is greater than zero, or none
/// when the result is large. The quotient is divided by its common divisor with the denominator
/// of the step first, so that it is below 2^128 when the result is small.
fn round_small(rounding: Rounding, x: &Small, step: &Small) -> Option<Rational> {
    let quotient = rounded_wide(rounding, x.numerator < 0, cross(x, step), cross(step, x));
    let below = wide::from_u128(step.denominator as u128);
    let divisor = wide::gcd(quotient, below);
    let count = wide::divide(quotient, divisor).quotient;
    if count.high == 0 {
        Some(ratio_wide(
            x.numerator < 0,
            wide::product(count.low, step.numerator as u128),
            wide::divide(below, divisor).quotient,
        ))
    } else {
        None
    }
}

/// A number rounded to a whole multiple of a step that is greater than zero.
fn round_to(rounding: Rounding, a: &Rational, step: &Rational) -> Exact {
    match (a, step) {
        (Rational::Small(x), Rational::Small(y)) => match round_small(rounding, x, y) {
            Some(r) => within(r),
            None => round_parts(rounding, &parts(a), &parts(step)),
        },
        _ => round_parts(rounding, &parts(a), &parts(step)),
    }
}

/// `round` to a multiple of a step that is greater than zero, an exact half away from zero.
pub fn round(a: &Rational, step: &Rational) -> Exact {
    round_to(Rounding::Nearest, a, step)
}

/// `floor` to a multiple of a step that is greater than zero.
pub fn floor(a: &Rational, step: &Rational) -> Exact {
    round_to(Rounding::Down, a, step)
}

/// `ceil` to a multiple of a step that is greater than zero.
pub fn ceiling(a: &Rational, step: &Rational) -> Exact {
    round_to(Rounding::Up, a, step)
}

/// The greatest integer that is not greater than a number.
pub fn floor_integer(a: &Rational) -> Rational {
    match a {
        Rational::Small(x) => {
            let m = magnitude_of(x.numerator);
            let d = x.denominator as u128;
            let negative = x.numerator < 0;
            let rest = m % d;
            if negative && rest > 0 {
                small_of(true, m / d + 1, 1)
            } else {
                small_of(negative, m / d, 1)
            }
        }
        Rational::Large(x) => whole(
            x.negative,
            rounded(Rounding::Down, x.negative, &x.numerator, &x.denominator),
        ),
    }
}

/// A number from the powers of its parts, when both are within the limit.
fn power_of(negative: bool, numerator: Option<Natural>, denominator: Option<Natural>) -> Exact {
    match numerator {
        None => Exact::TooLarge,
        Some(above) => match denominator {
            None => Exact::TooLarge,
            Some(below) => Exact::Value(lowest(negative, above, below)),
        },
    }
}

/// Whether a power is negative: the base is, and the exponent is odd.
pub(crate) fn power_is_negative(base: &Parts, exponent: &Parts) -> bool {
    base.negative && naturals::bit(&exponent.numerator, 0)
}

/// A product below 2^128, or none.
fn times(a: Option<u128>, b: Option<u128>) -> Option<u128> {
    match a {
        None => None,
        Some(x) => match b {
            None => None,
            Some(y) => x.checked_mul(y),
        },
    }
}

/// A power below 2^128, or none: the base is squared only while bits of the exponent are left.
fn power_u128(base: u128, exponent: u128) -> Option<u128> {
    let mut result = Some(1);
    let mut square = Some(base);
    let mut rest = exponent;
    while rest > 0 {
        if rest % 2 == 1 {
            result = times(result, square);
        }
        rest /= 2;
        if rest > 0 {
            square = times(square, square);
        }
    }
    result
}

/// The power of a small number to a small integer, or none when a part is 2^128 or more.
fn power_small(base: &Small, exponent: &Small) -> Option<Rational> {
    let k = magnitude_of(exponent.numerator);
    match power_u128(magnitude_of(base.numerator), k) {
        None => None,
        Some(above) => match power_u128(base.denominator as u128, k) {
            None => None,
            Some(below) => {
                let negative = base.numerator < 0 && k % 2 == 1;
                if exponent.numerator < 0 {
                    Some(lowest_wide(
                        negative,
                        wide::from_u128(below),
                        wide::from_u128(above),
                    ))
                } else {
                    Some(lowest_wide(
                        negative,
                        wide::from_u128(above),
                        wide::from_u128(below),
                    ))
                }
            }
        },
    }
}

/// `pow` of numbers as parts.
fn power_parts(base: &Parts, exponent: &Parts) -> Exact {
    let above = naturals::power(&base.numerator, &exponent.numerator);
    let below = naturals::power(&base.denominator, &exponent.numerator);
    let negative = power_is_negative(base, exponent);
    if exponent.negative {
        power_of(negative, below, above)
    } else {
        power_of(negative, above, below)
    }
}

/// `pow` with an exponent that is an integer; not zero to a negative one.
pub fn power(base: &Rational, exponent: &Rational) -> Exact {
    match (base, exponent) {
        (Rational::Small(x), Rational::Small(y)) => match power_small(x, y) {
            Some(r) => within(r),
            None => power_parts(&parts(base), &parts(exponent)),
        },
        _ => power_parts(&parts(base), &parts(exponent)),
    }
}

/// The numerator and the denominator have no common divisor, and zero has no sign.
fn is_lowest(a: &Parts) -> bool {
    if a.negative && naturals::is_zero(&a.numerator) {
        false
    } else {
        naturals::is_one(&naturals::gcd(&a.numerator, &a.denominator))
    }
}

/// The numerator and the denominator are within the limit, and the denominator is not zero.
fn is_limited(a: &Parts) -> bool {
    naturals::within(&a.numerator)
        && naturals::within(&a.denominator)
        && !naturals::is_zero(&a.denominator)
}

fn is_trimmed(a: &Parts) -> bool {
    naturals::is_trimmed(&a.numerator) && naturals::is_trimmed(&a.denominator)
}

/// A small number is in lowest terms, with a denominator above zero and a numerator above -2^127.
fn is_small_exact(x: &Small) -> bool {
    x.denominator > 0
        && x.numerator > -170141183460469231731687303715884105727 - 1
        && wide::is_one(wide::gcd(
            wide::from_u128(magnitude_of(x.numerator)),
            wide::from_u128(x.denominator as u128),
        ))
}

/// A large number does not fit the small form.
fn is_large(a: &Parts) -> bool {
    !(naturals::below_top(&a.numerator) && naturals::below_top(&a.denominator))
}

/// The number is its one representation, in lowest terms and within the limit of exact
/// arithmetic.
pub fn is_exact(a: &Rational) -> bool {
    match a {
        Rational::Small(x) => is_small_exact(x),
        Rational::Large(x) => is_trimmed(x) && is_limited(x) && is_lowest(x) && is_large(x),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn natural(x: u128) -> Natural {
        naturals::from_u128(x)
    }

    fn q(negative: bool, n: u128, d: u128) -> Rational {
        ratio(negative, natural(n), natural(d))
    }

    /// Numbers of both forms, near the bound 2^127 of the small form and far from it.
    fn samples() -> Vec<Rational> {
        let top = wide::TOP;
        let magnitudes = [
            0,
            1,
            2,
            3,
            7,
            12,
            1 << 63,
            (1 << 64) + 1,
            1 << 126,
            top - 1,
            top,
            top + 1,
        ];
        let denominators = [1, 2, 3, 6, 1 << 64, (1 << 126) + 1, top - 1, top, top + 3];
        let mut out = Vec::new();
        for n in magnitudes {
            for d in denominators {
                out.push(q(false, n, d));
                out.push(q(true, n, d));
            }
        }
        let big = naturals::multiply(&natural(top), &natural(top + 5));
        out.push(ratio(false, big.clone(), natural(3)));
        out.push(ratio(true, natural(5), big));
        out
    }

    fn same_exact(x: &Exact, y: &Exact) -> bool {
        match (x, y) {
            (Exact::Value(a), Exact::Value(b)) => same(a, b) && is_exact(a),
            (Exact::TooLarge, Exact::TooLarge) => true,
            _ => false,
        }
    }

    fn same_order(x: Order, y: Order) -> bool {
        matches!(
            (x, y),
            (Order::Less, Order::Less)
                | (Order::Equal, Order::Equal)
                | (Order::Greater, Order::Greater)
        )
    }

    #[test]
    fn every_sample_is_its_one_representation() {
        for a in samples() {
            assert!(is_exact(&a));
            let p = parts(&a);
            let small = naturals::below_top(&p.numerator) && naturals::below_top(&p.denominator);
            assert_eq!(matches!(a, Rational::Small(_)), small);
        }
    }

    #[test]
    fn small_arithmetic_is_the_arithmetic_of_parts() {
        let all = samples();
        for a in &all {
            for b in &all {
                let (p, r) = (parts(a), parts(b));
                assert!(same_exact(&add(a, b), &sum_parts(&p, &r, r.negative)));
                assert!(same_exact(&subtract(a, b), &sum_parts(&p, &r, !r.negative)));
                assert!(same_order(compare(a, b), compare_parts(&p, &r)));
                assert_eq!(same(a, b), same_order(compare_parts(&p, &r), Order::Equal));
                let product = within(ratio(
                    p.negative != r.negative,
                    naturals::multiply(&p.numerator, &r.numerator),
                    naturals::multiply(&p.denominator, &r.denominator),
                ));
                assert!(same_exact(&multiply(a, b), &product));
                if !is_zero(b) {
                    let quotient = within(ratio(
                        p.negative != r.negative,
                        naturals::multiply(&p.numerator, &r.denominator),
                        naturals::multiply(&p.denominator, &r.numerator),
                    ));
                    assert!(same_exact(&divide(a, b), &quotient));
                    assert!(same_exact(&modulo(a, b), &modulo_parts(&p, &r)));
                }
                if !is_zero(b) && !is_negative(b) {
                    for rounding in [Rounding::Down, Rounding::Up, Rounding::Nearest] {
                        assert!(same_exact(
                            &round_to(rounding, a, b),
                            &round_parts(rounding, &p, &r)
                        ));
                    }
                }
            }
            let p = parts(a);
            let floor = whole(
                p.negative,
                rounded(Rounding::Down, p.negative, &p.numerator, &p.denominator),
            );
            assert!(same(&floor_integer(a), &floor));
        }
    }

    #[test]
    fn small_powers_are_the_powers_of_parts() {
        let exponents = [0, 1, 2, 3, 5, 64];
        for a in samples() {
            for k in exponents {
                for negative in [false, true] {
                    if !(negative && is_zero(&a)) {
                        let e = q(negative, k, 1);
                        assert!(same_exact(
                            &power(&a, &e),
                            &power_parts(&parts(&a), &parts(&e))
                        ));
                    }
                }
            }
        }
    }
}
