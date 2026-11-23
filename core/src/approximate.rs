//! The approximate functions of `CORE.md` 8.3.

use crate::enclosures;
use crate::enclosures::{Angle, Fraction};
use crate::naturals;
use crate::naturals::Natural;
use crate::rationals;
use crate::rationals::{Exact, Rational};
use crate::roots;

/// The result of an approximate function (`CORE.md` 8.3).
pub enum Approximation {
    Value(Rational),
    TooLarge,
    OutsideDomain,
    DivisionByZero,
    NotDecided,
}

/// A number within the limit, or that it is beyond (`CORE.md` 8.3).
fn exactly(x: Exact) -> Approximation {
    match x {
        Exact::Value(a) => Approximation::Value(a),
        Exact::TooLarge => Approximation::TooLarge,
    }
}

/// The multiples of 10^-28 in one (`CORE.md` 8.3).
fn parts() -> Natural {
    let root = naturals::from_u64(100000000000000);
    naturals::multiply(&root, &root)
}

/// A multiple of 10^-28 (`CORE.md` 8.3).
fn multiple(negative: bool, count: Natural) -> Approximation {
    exactly(rationals::within(rationals::ratio(
        negative,
        count,
        parts(),
    )))
}

/// The multiple of 10^-28 nearest to a number of units of 14 limbs (`CORE.md` 8.3).
fn nearest(magnitude: &Natural) -> Natural {
    let twice = naturals::multiply(&naturals::double(magnitude), &parts());
    let unit = naturals::unit(14);
    naturals::divide(&naturals::add(&twice, &unit), &naturals::double(&unit)).quotient
}

/// A multiple of 10^-28 when two enclosing ones are the same (`CORE.md` 8.3).
fn agreed(negative: bool, lower: &Natural, upper: Natural) -> Approximation {
    if naturals::same(lower, &upper) {
        multiple(negative, upper)
    } else {
        Approximation::NotDecided
    }
}

/// The result for a real value that is not rational, from its distance to zero in units of
/// 14 limbs, with an error of a unit of 13 limbs at most (`CORE.md` 8.3).
fn decided(negative: bool, magnitude: &Natural) -> Approximation {
    let error = naturals::unit(1);
    let lower = nearest(&naturals::difference(magnitude, &error));
    let upper = nearest(&naturals::add(magnitude, &error));
    agreed(negative, &lower, upper)
}

/// Zero (`CORE.md` 8.3).
fn nothing() -> Approximation {
    Approximation::Value(rationals::zero())
}

/// One (`CORE.md` 8.3).
fn unity() -> Approximation {
    Approximation::Value(rationals::one())
}

/// The square root of a quotient as a multiple of 10^-28, rounded to the nearest
/// (`CORE.md` 8.3).
fn rounded_square_root(a: &Rational) -> Approximation {
    let twice = naturals::double(&parts());
    let square = naturals::multiply(&naturals::multiply(&twice, &twice), &a.numerator);
    let root = roots::square_root(&naturals::divide(&square, &a.denominator).quotient);
    let more = naturals::add(&root, &naturals::one());
    multiple(false, naturals::divide(&more, &naturals::small(2)).quotient)
}

/// The quotient of two roots when there are both, or else the rounded root (`CORE.md` 8.3).
fn square_root_of(a: &Rational, above: Option<Natural>, below: Option<Natural>) -> Approximation {
    match above {
        None => rounded_square_root(a),
        Some(x) => match below {
            None => rounded_square_root(a),
            Some(y) => exactly(rationals::within(rationals::ratio(false, x, y))),
        },
    }
}

/// `sqrt` (`CORE.md` 8.3).
pub fn sqrt(a: &Rational) -> Approximation {
    if a.negative {
        Approximation::OutsideDomain
    } else {
        square_root_of(
            a,
            roots::exact_square_root(&a.numerator),
            roots::exact_square_root(&a.denominator),
        )
    }
}

/// The exponential of a quotient below 256 with the other sign, in units of 14 limbs
/// (`CORE.md` 8.3).
fn decay(x: &Fraction, size: usize) -> Natural {
    naturals::divide(&naturals::unit(28), &enclosures::exponential(x, size)).quotient
}

/// More limbs than the exponential of a number below a machine number has (`CORE.md` 8.3).
fn size_of(whole: &Natural) -> usize {
    (3 * naturals::lowest_limb(whole) as usize + 3) / 64 + 1
}

/// A number, below 2^15, is less than 2^exponent: whether the number is zero without its lowest
/// bits (`CORE.md` 8.3).
fn is_below(whole: &Natural, exponent: usize) -> bool {
    naturals::bit_length(whole) <= exponent
}

/// The exponential of a number that is not below zero, with the integer below it, and a sign
/// for the result (`CORE.md` 8.3).
fn growing(negative: bool, x: &Fraction, size: usize) -> Approximation {
    decided(negative, &enclosures::exponential(x, size))
}

/// The exponential of a number that is not above zero, from its distance to zero, with a sign
/// for the result (`CORE.md` 8.3).
fn shrinking(negative: bool, x: &Fraction, size: usize) -> Approximation {
    decided(negative, &decay(x, size))
}

/// The exponential of a number other than zero (`CORE.md` 8.3).
fn exp_of(a: &Rational) -> Approximation {
    let whole = naturals::divide(&a.numerator, &a.denominator).quotient;
    if a.negative {
        if is_below(&whole, 8) {
            let size = size_of(&whole);
            let x = enclosures::shortened(&a.numerator, &a.denominator, size + 17);
            shrinking(false, &x, size)
        } else {
            nothing()
        }
    } else if is_below(&whole, 15) {
        let size = size_of(&whole);
        let x = enclosures::shortened(&a.numerator, &a.denominator, size + 17);
        growing(false, &x, size)
    } else {
        Approximation::TooLarge
    }
}

/// `exp` (`CORE.md` 8.3).
pub fn exp(a: &Rational) -> Approximation {
    if rationals::is_zero(a) {
        unity()
    } else {
        exp_of(a)
    }
}

/// The logarithm of a quotient above 1, with a sign (`CORE.md` 8.3).
fn log_of(negative: bool, above: &Natural, below: &Natural) -> Approximation {
    let fine = enclosures::logarithm(above, below, 16);
    decided(negative, &naturals::without(&fine, 2))
}

/// The logarithm of a number above zero (`CORE.md` 8.3).
fn log_positive(a: &Rational) -> Approximation {
    match naturals::compare(&a.numerator, &a.denominator) {
        naturals::Order::Less => log_of(true, &a.denominator, &a.numerator),
        naturals::Order::Equal => nothing(),
        naturals::Order::Greater => log_of(false, &a.numerator, &a.denominator),
    }
}

/// Whether a number is above zero (`CORE.md` 8.3).
fn is_positive(a: &Rational) -> bool {
    if a.negative {
        false
    } else {
        !rationals::is_zero(a)
    }
}

/// `log` (`CORE.md` 8.3).
pub fn log(a: &Rational) -> Approximation {
    if is_positive(a) {
        log_positive(a)
    } else {
        Approximation::OutsideDomain
    }
}

/// The sine or the cosine of an angle after quarter turns, the one of an even number of them
/// first (`CORE.md` 8.3).
fn choice(crossed: bool, even: &Natural, odd: &Natural) -> Natural {
    if crossed {
        odd.clone()
    } else {
        even.clone()
    }
}

/// The sine of a number other than zero, from that of its distance to zero (`CORE.md` 8.3).
fn sin_of(negative: bool, x: &Angle) -> Approximation {
    decided(negative != x.turned, &choice(x.crossed, &x.sine, &x.cosine))
}

/// `sin` (`CORE.md` 8.3).
pub fn sin(a: &Rational) -> Approximation {
    if rationals::is_zero(a) {
        nothing()
    } else {
        sin_of(
            a.negative,
            &enclosures::turns(&a.numerator, &a.denominator, 14),
        )
    }
}

/// The cosine of a number other than zero (`CORE.md` 8.3).
fn cos_of(x: &Angle) -> Approximation {
    decided(
        x.crossed != x.turned,
        &choice(x.crossed, &x.cosine, &x.sine),
    )
}

/// `cos` (`CORE.md` 8.3).
pub fn cos(a: &Rational) -> Approximation {
    if rationals::is_zero(a) {
        unity()
    } else {
        cos_of(&enclosures::turns(&a.numerator, &a.denominator, 14))
    }
}

/// The quotient of a sine and a cosine, not decided when the cosine is too near to zero
/// (`CORE.md` 8.3).
fn tangent(negative: bool, sine: &Natural, cosine: &Natural) -> Approximation {
    if naturals::limb_count(cosine) <= 22 {
        Approximation::NotDecided
    } else {
        decided(negative, &enclosures::scaled(sine, cosine, 14))
    }
}

/// The tangent of a number other than zero, from the angle of its distance to zero
/// (`CORE.md` 8.3).
fn tan_of(negative: bool, x: &Angle) -> Approximation {
    tangent(
        negative != x.crossed,
        &choice(x.crossed, &x.sine, &x.cosine),
        &choice(x.crossed, &x.cosine, &x.sine),
    )
}

/// `tan` (`CORE.md` 8.3).
pub fn tan(a: &Rational) -> Approximation {
    if rationals::is_zero(a) {
        nothing()
    } else {
        tan_of(
            a.negative,
            &enclosures::turns(&a.numerator, &a.denominator, 30),
        )
    }
}

/// `atan` (`CORE.md` 8.3).
pub fn atan(a: &Rational) -> Approximation {
    if rationals::is_zero(a) {
        nothing()
    } else {
        decided(
            a.negative,
            &enclosures::arctangent(&a.numerator, &a.denominator, 14),
        )
    }
}

/// The arcsine of a number other than zero, from its distance to zero (`CORE.md` 8.3).
fn asin_of(a: &Rational) -> Approximation {
    let rest = enclosures::arccosine(&a.numerator, &a.denominator, 14);
    decided(
        a.negative,
        &naturals::difference(&enclosures::half_pi(14), &rest),
    )
}

/// `asin` (`CORE.md` 8.3).
pub fn asin(a: &Rational) -> Approximation {
    if !naturals::at_most(&a.numerator, &a.denominator) {
        Approximation::OutsideDomain
    } else if rationals::is_zero(a) {
        nothing()
    } else {
        asin_of(a)
    }
}

/// The arccosine of a number below zero from that of its distance to zero, or itself
/// (`CORE.md` 8.3).
fn reflected(negative: bool, arccosine: Natural) -> Natural {
    if negative {
        naturals::difference(&naturals::double(&enclosures::half_pi(14)), &arccosine)
    } else {
        arccosine
    }
}

/// The arccosine of a number from -1 to 1 other than 1 (`CORE.md` 8.3).
fn acos_of(a: &Rational) -> Approximation {
    let magnitude = enclosures::arccosine(&a.numerator, &a.denominator, 14);
    decided(false, &reflected(a.negative, magnitude))
}

/// Whether a number is one (`CORE.md` 8.3).
fn is_one(a: &Rational) -> bool {
    if a.negative {
        false
    } else {
        naturals::same(&a.numerator, &a.denominator)
    }
}

/// `acos` (`CORE.md` 8.3).
pub fn acos(a: &Rational) -> Approximation {
    if !naturals::at_most(&a.numerator, &a.denominator) {
        Approximation::OutsideDomain
    } else if is_one(a) {
        nothing()
    } else {
        acos_of(a)
    }
}

/// A number that is not less than the exponent times the logarithm of a quotient that is at
/// least 1, and at most twice as much (`CORE.md` 8.3).
fn growth(above: &Natural, below: &Natural, exponent: &Rational) -> Natural {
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

/// The limbs more that the units of a logarithm have for a product with an exponent
/// (`CORE.md` 8.3).
fn more_limbs(exponent: &Rational) -> usize {
    if naturals::limb_count(&exponent.numerator) < naturals::limb_count(&exponent.denominator) {
        0
    } else {
        naturals::limb_count(&exponent.numerator) - naturals::limb_count(&exponent.denominator) + 1
    }
}

/// The exponent times the logarithm of a quotient that is at least 1 (`CORE.md` 8.3).
fn exponent_of(above: &Natural, below: &Natural, exponent: &Rational, size: usize) -> Fraction {
    let precision = size + 17;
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
/// sign for the result (`CORE.md` 8.3).
fn power_above(
    negative: bool,
    inverted: bool,
    above: &Natural,
    below: &Natural,
    exponent: &Rational,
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

/// The power of a number, other than zero and not an exact power, as a real root
/// (`CORE.md` 8.3).
fn irrational_power(negative: bool, base: &Rational, exponent: &Rational) -> Approximation {
    match naturals::compare(&base.numerator, &base.denominator) {
        naturals::Order::Less => power_above(
            negative,
            !exponent.negative,
            &base.denominator,
            &base.numerator,
            exponent,
        ),
        naturals::Order::Equal => unity(),
        naturals::Order::Greater => power_above(
            negative,
            exponent.negative,
            &base.numerator,
            &base.denominator,
            exponent,
        ),
    }
}

/// The power of a root, to the numerator of an exponent (`CORE.md` 8.3).
fn power_of_root(
    above: Natural,
    below: Natural,
    base: &Rational,
    exponent: &Rational,
) -> Approximation {
    let root = rationals::ratio(base.negative, above, below);
    let numerator = rationals::whole(exponent.negative, exponent.numerator.clone());
    exactly(rationals::power(&root, &numerator))
}

/// Whether a power with a root is below zero (`CORE.md` 8.3).
fn is_negative_power(base: &Rational, exponent: &Rational) -> bool {
    base.negative && naturals::bit(&exponent.numerator, 0)
}

/// The power of a number other than zero, from the exact roots of its parts (`CORE.md` 8.3).
fn power_with_roots(
    base: &Rational,
    exponent: &Rational,
    above: Option<Natural>,
    below: Option<Natural>,
) -> Approximation {
    match above {
        None => irrational_power(is_negative_power(base, exponent), base, exponent),
        Some(x) => match below {
            None => irrational_power(is_negative_power(base, exponent), base, exponent),
            Some(y) => power_of_root(x, y, base, exponent),
        },
    }
}

/// The power of a number other than zero to an exponent that is not an integer
/// (`CORE.md` 8.3).
fn power_of_nonzero(base: &Rational, exponent: &Rational) -> Approximation {
    power_with_roots(
        base,
        exponent,
        roots::exact_root(&base.numerator, &exponent.denominator),
        roots::exact_root(&base.denominator, &exponent.denominator),
    )
}

/// Whether a root is outside the domain: an even one of a number below zero (`CORE.md` 8.3).
fn is_even_root(base: &Rational, exponent: &Rational) -> bool {
    base.negative && !naturals::bit(&exponent.denominator, 0)
}

/// Whether an exponent is 1/2 (`CORE.md` 8.3).
fn is_half(exponent: &Rational) -> bool {
    if exponent.negative {
        false
    } else if naturals::is_one(&exponent.numerator) {
        naturals::same(&exponent.denominator, &naturals::small(2))
    } else {
        false
    }
}

/// A power of zero to an exponent other than zero (`CORE.md` 8.3).
fn power_of_zero(exponent: &Rational) -> Approximation {
    if exponent.negative {
        Approximation::DivisionByZero
    } else {
        nothing()
    }
}

/// The power to an exponent that is not an integer (`CORE.md` 8.3).
fn root_power(base: &Rational, exponent: &Rational) -> Approximation {
    if rationals::is_zero(base) {
        power_of_zero(exponent)
    } else if is_even_root(base, exponent) {
        Approximation::OutsideDomain
    } else if is_half(exponent) {
        sqrt(base)
    } else {
        power_of_nonzero(base, exponent)
    }
}

/// Whether a power is one of zero to an exponent below zero (`CORE.md` 8.3).
fn divides_by_zero(base: &Rational, exponent: &Rational) -> bool {
    exponent.negative && rationals::is_zero(base)
}

/// The power to an exponent that is an integer (`CORE.md` 8.2).
fn integer_power(base: &Rational, exponent: &Rational) -> Approximation {
    if divides_by_zero(base, exponent) {
        Approximation::DivisionByZero
    } else {
        exactly(rationals::power(base, exponent))
    }
}

/// `pow` (`CORE.md` 8.2 and 8.3).
pub fn power(base: &Rational, exponent: &Rational) -> Approximation {
    if rationals::is_integer(exponent) {
        integer_power(base, exponent)
    } else {
        root_power(base, exponent)
    }
}
