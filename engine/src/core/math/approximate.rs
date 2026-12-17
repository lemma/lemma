//! The approximate functions of `approximate` in `engine/verification/lean/Specification/Ir/Primitives.lean`.

use crate::math::enclosures;
use crate::math::enclosures::{Angle, Fraction};
use crate::math::naturals;
use crate::math::naturals::Natural;
use crate::math::orders::Order;
use crate::math::quadratic::{self, SquareRoot};
use crate::math::rationals;
use crate::math::rationals::{Exact, Parts, Rational};
use crate::math::roots;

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
fn parts() -> Natural {
    let root = naturals::from_u64(100000000000000);
    naturals::multiply(&root, &root)
}

/// A multiple of 10^-28.
fn multiple(negative: bool, count: Natural) -> Approximation {
    exactly(rationals::within(rationals::ratio(
        negative,
        count,
        parts(),
    )))
}

/// The multiple of 10^-28 nearest to a number of units of 15 limbs.
fn nearest(magnitude: &Natural) -> Natural {
    let twice = naturals::multiply(&naturals::double(magnitude), &parts());
    let unit = naturals::unit(15);
    naturals::divide(&naturals::add(&twice, &unit), &naturals::double(&unit)).quotient
}

/// A multiple of 10^-28 when two enclosing ones are the same.
fn agreed(negative: bool, lower: &Natural, upper: Natural) -> Approximation {
    if naturals::same(lower, &upper) {
        multiple(negative, upper)
    } else {
        Approximation::NotDecided
    }
}

/// The result for a real value that is not rational, from its distance to zero in units of
/// 15 limbs, with an error of a unit of 14 limbs at most.
fn decided(negative: bool, magnitude: &Natural) -> Approximation {
    let error = naturals::unit(1);
    let lower = nearest(&naturals::difference(magnitude, &error));
    let upper = nearest(&naturals::add(magnitude, &error));
    agreed(negative, &lower, upper)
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
fn rounded_square_root(a: &Parts) -> Approximation {
    let twice = naturals::double(&parts());
    let square = naturals::multiply(&naturals::multiply(&twice, &twice), &a.numerator);
    let root = roots::square_root(&naturals::divide(&square, &a.denominator).quotient);
    let more = naturals::add(&root, &naturals::one());
    multiple(false, naturals::divide(&more, &naturals::small(2)).quotient)
}

/// A preview is optional and never replaces an exact operand.
pub fn radical_preview(x: &quadratic::Quadratic) -> Option<Rational> {
    let step = rationals::ratio(false, naturals::one(), parts());
    let candidate = available!(quadratic::rounded(x, &step, rationals::Rounding::Nearest));
    let Exact::Value(half) = rationals::divide(&step, &rationals::from_i64(2)) else {
        panic!("BUG: a decimal half step fits");
    };
    let lo = available!(quadratic::rational_value(rationals::subtract(
        &candidate, &half
    )));
    let hi = available!(quadratic::rational_value(rationals::add(&candidate, &half)));
    if available!(quadratic::less_or_equal(
        &quadratic::rational(lo, x),
        x.clone()
    )) && !available!(quadratic::less_or_equal(
        &quadratic::rational(hi, x),
        x.clone()
    )) {
        Some(candidate)
    } else {
        None
    }
}

/// A rational preview of the principal square root.
pub fn sqrt(a: &Rational) -> Approximation {
    match quadratic::square_root(a) {
        SquareRoot::Rational(q) => Approximation::Value(q),
        SquareRoot::Radical(p) => rounded_square_root(&p),
        SquareRoot::OutsideDomain => Approximation::OutsideDomain,
    }
}

/// One over the exponential of a quotient, in units of 15 limbs.
fn decay(x: &Fraction, size: usize) -> Natural {
    naturals::divide(&naturals::unit(30), &enclosures::exponential(x, size)).quotient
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
fn growing(negative: bool, x: &Fraction, size: usize) -> Approximation {
    decided(negative, &enclosures::exponential(x, size))
}

/// The exponential of a number that is not above zero, from its distance to zero, with a sign
/// for the result.
fn shrinking(negative: bool, x: &Fraction, size: usize) -> Approximation {
    decided(negative, &decay(x, size))
}

/// The exponential of a number other than zero.
fn exp_of(a: &Parts) -> Approximation {
    let whole = naturals::divide(&a.numerator, &a.denominator).quotient;
    if a.negative {
        if is_below(&whole, 8) {
            let size = size_of(&whole);
            let x = enclosures::shortened(&a.numerator, &a.denominator, size + 18);
            shrinking(false, &x, size)
        } else {
            nothing()
        }
    } else if is_below(&whole, 15) {
        let size = size_of(&whole);
        let x = enclosures::shortened(&a.numerator, &a.denominator, size + 18);
        growing(false, &x, size)
    } else {
        Approximation::TooLarge
    }
}

/// `exp`.
pub fn exp(a: &Rational) -> Approximation {
    if rationals::is_zero(a) {
        unity()
    } else {
        exp_of(&rationals::parts(a))
    }
}

/// The logarithm of a quotient above 1, with a sign.
fn log_of(negative: bool, above: &Natural, below: &Natural) -> Approximation {
    let fine = enclosures::logarithm(above, below, 17);
    decided(negative, &naturals::without(&fine, 2))
}

/// The logarithm of a number above zero.
fn log_positive(a: &Parts) -> Approximation {
    match naturals::compare(&a.numerator, &a.denominator) {
        Order::Less => log_of(true, &a.denominator, &a.numerator),
        Order::Equal => nothing(),
        Order::Greater => log_of(false, &a.numerator, &a.denominator),
    }
}

/// `log`.
pub fn log(a: &Rational) -> Approximation {
    if rationals::is_negative(a) || rationals::is_zero(a) {
        Approximation::OutsideDomain
    } else {
        log_positive(&rationals::parts(a))
    }
}

/// The sine or the cosine of an angle after quarter turns, the one of an even number of them
/// first.
fn choice(crossed: bool, even: &Natural, odd: &Natural) -> Natural {
    if crossed {
        odd.clone()
    } else {
        even.clone()
    }
}

/// The sine of a number other than zero, from that of its distance to zero.
fn sin_of(negative: bool, x: &Angle) -> Approximation {
    decided(negative != x.turned, &choice(x.crossed, &x.sine, &x.cosine))
}

/// `sin`.
pub fn sin(a: &Rational) -> Approximation {
    if rationals::is_zero(a) {
        nothing()
    } else {
        let p = rationals::parts(a);
        sin_of(
            p.negative,
            &enclosures::turns(&p.numerator, &p.denominator, 15),
        )
    }
}

/// The cosine of a number other than zero.
fn cos_of(x: &Angle) -> Approximation {
    decided(
        x.crossed != x.turned,
        &choice(x.crossed, &x.cosine, &x.sine),
    )
}

/// `cos`.
pub fn cos(a: &Rational) -> Approximation {
    if rationals::is_zero(a) {
        unity()
    } else {
        let p = rationals::parts(a);
        cos_of(&enclosures::turns(&p.numerator, &p.denominator, 15))
    }
}

/// The quotient of a sine and a cosine, not decided when the cosine is too near to zero.
fn tangent(negative: bool, sine: &Natural, cosine: &Natural) -> Approximation {
    if naturals::limb_count(cosine) <= 23 {
        Approximation::NotDecided
    } else {
        decided(negative, &enclosures::scaled(sine, cosine, 15))
    }
}

/// The tangent of a number other than zero, from the angle of its distance to zero.
fn tan_of(negative: bool, x: &Angle) -> Approximation {
    tangent(
        negative != x.crossed,
        &choice(x.crossed, &x.sine, &x.cosine),
        &choice(x.crossed, &x.cosine, &x.sine),
    )
}

/// `tan`.
pub fn tan(a: &Rational) -> Approximation {
    if rationals::is_zero(a) {
        nothing()
    } else {
        let p = rationals::parts(a);
        tan_of(
            p.negative,
            &enclosures::turns(&p.numerator, &p.denominator, 31),
        )
    }
}

/// `atan`.
pub fn atan(a: &Rational) -> Approximation {
    if rationals::is_zero(a) {
        nothing()
    } else {
        let p = rationals::parts(a);
        decided(
            p.negative,
            &enclosures::arctangent(&p.numerator, &p.denominator, 15),
        )
    }
}

/// The arcsine of a number other than zero, from its distance to zero.
fn asin_of(a: &Parts) -> Approximation {
    let rest = enclosures::arccosine(&a.numerator, &a.denominator, 15);
    decided(
        a.negative,
        &naturals::difference(&enclosures::half_pi(15), &rest),
    )
}

/// `asin`.
pub fn asin(a: &Rational) -> Approximation {
    let p = rationals::parts(a);
    if !naturals::at_most(&p.numerator, &p.denominator) {
        Approximation::OutsideDomain
    } else if rationals::is_zero(a) {
        nothing()
    } else {
        asin_of(&p)
    }
}

/// The arccosine of a number below zero from that of its distance to zero, or itself.
fn reflected(negative: bool, arccosine: Natural) -> Natural {
    if negative {
        naturals::difference(&naturals::double(&enclosures::half_pi(15)), &arccosine)
    } else {
        arccosine
    }
}

/// The arccosine of a number from -1 to 1 other than 1.
fn acos_of(a: &Parts) -> Approximation {
    let magnitude = enclosures::arccosine(&a.numerator, &a.denominator, 15);
    decided(false, &reflected(a.negative, magnitude))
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
pub fn acos(a: &Rational) -> Approximation {
    let p = rationals::parts(a);
    if !naturals::at_most(&p.numerator, &p.denominator) {
        Approximation::OutsideDomain
    } else if is_one(&p) {
        nothing()
    } else {
        acos_of(&p)
    }
}

/// A number that is not less than the exponent times the logarithm of a quotient that is at
/// least 1, and at most twice as much.
fn growth(above: &Natural, below: &Natural, exponent: &Parts) -> Natural {
    let mantissa = enclosures::mantissa(above, below);
    let whole = naturals::multiply(
        &mantissa.divisor,
        &naturals::small(mantissa.exponent as u32),
    );
    let total = naturals::add(&whole, &naturals::difference(above, &mantissa.divisor));
    naturals::divide(
        &naturals::multiply(&total, &exponent.numerator),
        &naturals::multiply(&mantissa.divisor, &exponent.denominator),
    )
    .quotient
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
fn exponent_of(above: &Natural, below: &Natural, exponent: &Parts, size: usize) -> Fraction {
    let precision = size + 18;
    let more = more_limbs(exponent);
    let logarithm = enclosures::logarithm(above, below, precision + more);
    let product = naturals::multiply(&logarithm, &exponent.numerator);
    let quotient = naturals::divide(&product, &exponent.denominator).quotient;
    Fraction {
        above: naturals::without(&quotient, more),
        below: naturals::unit(precision),
    }
}

/// The power of a quotient above 1, for the distance of an exponent to zero, with its sign and a
/// sign for the result.
fn power_above(
    negative: bool,
    inverted: bool,
    above: &Natural,
    below: &Natural,
    exponent: &Parts,
) -> Approximation {
    let whole = growth(above, below, exponent);
    if inverted {
        if is_below(&whole, 8) {
            let size = size_of(&whole);
            shrinking(negative, &exponent_of(above, below, exponent, size), size)
        } else {
            nothing()
        }
    } else if is_below(&whole, 15) {
        let size = size_of(&whole);
        growing(negative, &exponent_of(above, below, exponent, size), size)
    } else {
        Approximation::TooLarge
    }
}

/// The power of a number, other than zero and not an exact power, as a real root.
fn irrational_power(base: &Parts, exponent: &Parts) -> Approximation {
    let negative = rationals::power_is_negative(base, exponent);
    match naturals::compare(&base.numerator, &base.denominator) {
        Order::Less => power_above(
            negative,
            !exponent.negative,
            &base.denominator,
            &base.numerator,
            exponent,
        ),
        Order::Equal => unity(),
        Order::Greater => power_above(
            negative,
            exponent.negative,
            &base.numerator,
            &base.denominator,
            exponent,
        ),
    }
}

/// The power of a root, to the numerator of an exponent.
fn power_of_root(above: Natural, below: Natural, base: &Parts, exponent: &Parts) -> Approximation {
    let root = rationals::ratio(base.negative, above, below);
    let numerator = rationals::whole(exponent.negative, exponent.numerator.clone());
    exactly(rationals::power(&root, &numerator))
}

/// The power of a number other than zero, from the exact roots of its parts.
fn power_with_roots(
    base: &Parts,
    exponent: &Parts,
    above: Option<Natural>,
    below: Option<Natural>,
) -> Approximation {
    match above {
        None => irrational_power(base, exponent),
        Some(x) => match below {
            None => irrational_power(base, exponent),
            Some(y) => power_of_root(x, y, base, exponent),
        },
    }
}

/// The power of a number other than zero to an exponent that is not an integer.
fn power_of_nonzero(base: &Parts, exponent: &Parts) -> Approximation {
    power_with_roots(
        base,
        exponent,
        roots::exact_root(&base.numerator, &exponent.denominator),
        roots::exact_root(&base.denominator, &exponent.denominator),
    )
}

/// Whether a root is outside the domain: an even one of a number below zero.
fn is_even_root(base: &Parts, exponent: &Parts) -> bool {
    base.negative && !naturals::bit(&exponent.denominator, 0)
}

/// Whether an exponent is 1/2.
fn is_half(exponent: &Parts) -> bool {
    if exponent.negative {
        false
    } else if naturals::is_one(&exponent.numerator) {
        naturals::same(&exponent.denominator, &naturals::small(2))
    } else {
        false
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
fn root_power(base: &Rational, exponent: &Rational) -> Approximation {
    let b = rationals::parts(base);
    let e = rationals::parts(exponent);
    if rationals::is_zero(base) {
        power_of_zero(&e)
    } else if is_even_root(&b, &e) {
        Approximation::OutsideDomain
    } else if is_half(&e) {
        sqrt(base)
    } else {
        power_of_nonzero(&b, &e)
    }
}

/// Whether a power is one of zero to an exponent below zero.
fn divides_by_zero(base: &Rational, exponent: &Rational) -> bool {
    rationals::is_negative(exponent) && rationals::is_zero(base)
}

/// The power to an exponent that is an integer.
fn integer_power(base: &Rational, exponent: &Rational) -> Approximation {
    if divides_by_zero(base, exponent) {
        Approximation::DivisionByZero
    } else {
        exactly(rationals::power(base, exponent))
    }
}

/// `pow`.
pub fn power(base: &Rational, exponent: &Rational) -> Approximation {
    if rationals::is_integer(exponent) {
        integer_power(base, exponent)
    } else {
        root_power(base, exponent)
    }
}
