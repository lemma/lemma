//! Rational numbers, for the exact arithmetic of `Fits` and `exact` in
//! `core/lean/Specification/Ir/Primitives.lean`.

use crate::math::naturals;
use crate::math::naturals::Natural;
use crate::math::orders::Order;

/// A rational number in lowest terms; zero is not negative.
#[derive(Clone)]
pub struct Rational {
    pub(crate) negative: bool,
    pub(crate) numerator: Natural,
    pub(crate) denominator: Natural,
}

/// A number within the limit of exact arithmetic, or that it is beyond the limit.
pub enum Exact {
    Value(Rational),
    TooLarge,
}

/// How a number is rounded to a whole multiple.
#[derive(Clone, Copy)]
enum Rounding {
    Down,
    Up,
    Nearest,
}

/// A number from parts in lowest terms, where zero is not negative.
fn lowest(negative: bool, numerator: Natural, denominator: Natural) -> Rational {
    if naturals::is_zero(&numerator) {
        Rational {
            negative: false,
            numerator,
            denominator,
        }
    } else {
        Rational {
            negative,
            numerator,
            denominator,
        }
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

/// A natural number with a sign.
pub fn whole(negative: bool, magnitude: Natural) -> Rational {
    lowest(negative, magnitude, naturals::one())
}

/// Zero.
pub fn zero() -> Rational {
    whole(false, naturals::zero())
}

/// One.
pub fn one() -> Rational {
    whole(false, naturals::one())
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
    whole(x < 0, naturals::from_u64(magnitude(x)))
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
    if naturals::within(&a.numerator) {
        naturals::within(&a.denominator)
    } else {
        false
    }
}

/// Whether a number is zero.
pub fn is_zero(a: &Rational) -> bool {
    naturals::is_zero(&a.numerator)
}

/// Whether a number is less than zero.
pub fn is_negative(a: &Rational) -> bool {
    a.negative
}

/// Whether a number is an integer.
pub fn is_integer(a: &Rational) -> bool {
    naturals::is_one(&a.denominator)
}

/// A number with the other sign.
pub fn negate(a: &Rational) -> Rational {
    lowest(!a.negative, a.numerator.clone(), a.denominator.clone())
}

/// The distance to zero, `abs`.
pub fn absolute(a: &Rational) -> Rational {
    Rational {
        negative: false,
        numerator: a.numerator.clone(),
        denominator: a.denominator.clone(),
    }
}

/// The order of the distances of two numbers to zero.
fn compare_magnitudes(a: &Rational, b: &Rational) -> Order {
    naturals::compare(
        &naturals::multiply(&a.numerator, &b.denominator),
        &naturals::multiply(&b.numerator, &a.denominator),
    )
}

/// The order of two rational numbers.
pub fn compare(a: &Rational, b: &Rational) -> Order {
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

/// The sum of two numbers, the second with the sign that is given.
fn sum_signed(a: &Rational, b: &Rational, b_negative: bool) -> Exact {
    within(sum(
        a.negative,
        &naturals::multiply(&a.numerator, &b.denominator),
        b_negative,
        &naturals::multiply(&b.numerator, &a.denominator),
        naturals::multiply(&a.denominator, &b.denominator),
    ))
}

/// `add`.
pub fn add(a: &Rational, b: &Rational) -> Exact {
    sum_signed(a, b, b.negative)
}

/// `sub`.
pub fn subtract(a: &Rational, b: &Rational) -> Exact {
    sum_signed(a, b, !b.negative)
}

/// `mul`.
pub fn multiply(a: &Rational, b: &Rational) -> Exact {
    within(ratio(
        a.negative != b.negative,
        naturals::multiply(&a.numerator, &b.numerator),
        naturals::multiply(&a.denominator, &b.denominator),
    ))
}

/// `div`, with a divisor that is not zero.
pub fn divide(a: &Rational, b: &Rational) -> Exact {
    within(ratio(
        a.negative != b.negative,
        naturals::multiply(&a.numerator, &b.denominator),
        naturals::multiply(&a.denominator, &b.numerator),
    ))
}

/// The remainder that goes with a quotient rounded down, for operands of the same sign or not.
fn floored(same: bool, rest: Natural, divisor: &Natural) -> Natural {
    if same || naturals::is_zero(&rest) {
        rest
    } else {
        naturals::subtract(divisor, &rest)
    }
}

/// `mod`, with a divisor that is not zero: `a - b * floor(a / b)`.
pub fn modulo(a: &Rational, b: &Rational) -> Exact {
    let divisor = naturals::multiply(&b.numerator, &a.denominator);
    let rest =
        naturals::divide(&naturals::multiply(&a.numerator, &b.denominator), &divisor).remainder;
    within(ratio(
        b.negative,
        floored(a.negative == b.negative, rest, &divisor),
        naturals::multiply(&a.denominator, &b.denominator),
    ))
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

/// A number rounded to a whole multiple of a step that is greater than zero.
fn round_to(rounding: Rounding, a: &Rational, step: &Rational) -> Exact {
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
    whole(
        a.negative,
        rounded(Rounding::Down, a.negative, &a.numerator, &a.denominator),
    )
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
pub(crate) fn power_is_negative(base: &Rational, exponent: &Rational) -> bool {
    base.negative && naturals::bit(&exponent.numerator, 0)
}

/// `pow` with an exponent that is an integer; not zero to a negative one.
pub fn power(base: &Rational, exponent: &Rational) -> Exact {
    let above = naturals::power(&base.numerator, &exponent.numerator);
    let below = naturals::power(&base.denominator, &exponent.numerator);
    let negative = power_is_negative(base, exponent);
    if exponent.negative {
        power_of(negative, below, above)
    } else {
        power_of(negative, above, below)
    }
}

/// The numerator and the denominator have no common divisor, and zero has no sign.
fn is_lowest(a: &Rational) -> bool {
    if a.negative && naturals::is_zero(&a.numerator) {
        false
    } else {
        naturals::is_one(&naturals::gcd(&a.numerator, &a.denominator))
    }
}

/// The numerator and the denominator are within the limit, and the denominator is not zero.
fn is_limited(a: &Rational) -> bool {
    naturals::within(&a.numerator)
        && naturals::within(&a.denominator)
        && !naturals::is_zero(&a.denominator)
}

fn is_trimmed(a: &Rational) -> bool {
    naturals::is_trimmed(&a.numerator) && naturals::is_trimmed(&a.denominator)
}

/// The number is in lowest terms and within the limit of exact arithmetic.
pub fn is_exact(a: &Rational) -> bool {
    is_trimmed(a) && is_limited(a) && is_lowest(a)
}
