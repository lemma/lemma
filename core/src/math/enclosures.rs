//! Enclosures of real values, for the approximate functions of `CORE.md` 8.3: natural numbers
//! of units, where a unit is a power of 2^-32, with an error that the proofs bound.

use crate::math::naturals;
use crate::math::naturals::Natural;
use crate::math::roots;

/// A quotient of two natural numbers, the second not zero (`CORE.md` 8.3).
pub struct Fraction {
    pub above: Natural,
    pub below: Natural,
}

/// The units of a quotient, rounded down (`CORE.md` 8.3).
pub fn scaled(above: &Natural, below: &Natural, precision: usize) -> Natural {
    let units = naturals::multiply(above, &naturals::unit(precision));
    naturals::divide(&units, below).quotient
}

/// A quotient, or its units when the divisor has more limbs than the units
/// (`CORE.md` 8.3).
pub fn shortened(above: &Natural, below: &Natural, precision: usize) -> Fraction {
    if naturals::limb_count(below) <= precision {
        Fraction {
            above: above.clone(),
            below: below.clone(),
        }
    } else {
        Fraction {
            above: scaled(above, below, precision),
            below: naturals::unit(precision),
        }
    }
}

/// A number times a quotient, rounded down (`CORE.md` 8.3).
fn times(a: &Natural, x: &Fraction) -> Natural {
    naturals::divide(&naturals::multiply(a, &x.above), &x.below).quotient
}

/// A number over a machine number, rounded down (`CORE.md` 8.3).
fn over(a: &Natural, divisor: u32) -> Natural {
    naturals::divide(a, &naturals::small(divisor)).quotient
}

/// The sums of the terms of the exponential series whose places leave 0, 1, 2 and 3 when divided
/// by 4, with the next term and its place (`CORE.md` 8.3).
pub struct Taylor {
    zeroth: Natural,
    first: Natural,
    second: Natural,
    third: Natural,
    term: Natural,
    count: u32,
}

/// The term of the exponential series after one, at a place (`CORE.md` 8.3).
fn next_term(term: &Natural, x: &Fraction, place: u32) -> Natural {
    over(&times(term, x), place)
}

/// The sums with four terms more (`CORE.md` 8.3).
fn taylor_round(sums: Taylor, x: &Fraction) -> Taylor {
    let first = next_term(&sums.term, x, sums.count + 1);
    let second = next_term(&first, x, sums.count + 2);
    let third = next_term(&second, x, sums.count + 3);
    let term = next_term(&third, x, sums.count + 4);
    Taylor {
        zeroth: naturals::add(&sums.zeroth, &sums.term),
        first: naturals::add(&sums.first, &first),
        second: naturals::add(&sums.second, &second),
        third: naturals::add(&sums.third, &third),
        term,
        count: sums.count + 4,
    }
}

/// The sums of the exponential series of a quotient up to 2 (`CORE.md` 8.3).
fn taylor(x: &Fraction, precision: usize) -> Taylor {
    let mut sums = Taylor {
        zeroth: naturals::zero(),
        first: naturals::zero(),
        second: naturals::zero(),
        third: naturals::zero(),
        term: naturals::unit(precision),
        count: 0,
    };
    while !naturals::is_zero(&sums.term) {
        sums = taylor_round(sums, x);
    }
    sums
}

/// The sums of the odd powers over their exponents, of every other power, with the next power
/// and its exponent (`CORE.md` 8.3).
struct Powers {
    even: Natural,
    odd: Natural,
    power: Natural,
    exponent: u32,
}

/// The sums with two powers more (`CORE.md` 8.3).
fn powers_round(sums: Powers, square: &Fraction) -> Powers {
    let next = times(&sums.power, square);
    Powers {
        even: naturals::add(&sums.even, &over(&sums.power, sums.exponent)),
        odd: naturals::add(&sums.odd, &over(&next, sums.exponent + 2)),
        power: times(&next, square),
        exponent: sums.exponent + 4,
    }
}

/// The sums of the odd powers of a quotient up to 1/2 (`CORE.md` 8.3).
fn powers(x: &Fraction, precision: usize) -> Powers {
    let square = Fraction {
        above: naturals::multiply(&x.above, &x.above),
        below: naturals::multiply(&x.below, &x.below),
    };
    let mut sums = Powers {
        even: naturals::zero(),
        odd: naturals::zero(),
        power: times(&naturals::unit(precision), x),
        exponent: 1,
    };
    while !naturals::is_zero(&sums.power) {
        sums = powers_round(sums, &square);
    }
    sums
}

/// The arctangent of a quotient up to 1/2 (`CORE.md` 8.3).
fn arctangent_series(x: &Fraction, precision: usize) -> Natural {
    let sums = powers(x, precision);
    naturals::difference(&sums.even, &sums.odd)
}

/// The inverse hyperbolic tangent of a quotient up to 1/2 (`CORE.md` 8.3).
fn area_tangent_series(x: &Fraction, precision: usize) -> Natural {
    let sums = powers(x, precision);
    naturals::add(&sums.even, &sums.odd)
}

/// One over a machine number (`CORE.md` 8.3).
fn inverse(x: u32) -> Fraction {
    Fraction {
        above: naturals::one(),
        below: naturals::small(x),
    }
}

/// Half of pi, by Machin's formula (`CORE.md` 8.3).
pub fn half_pi(precision: usize) -> Natural {
    let fifth = arctangent_series(&inverse(5), precision);
    let rest = arctangent_series(&inverse(239), precision);
    naturals::difference(
        &naturals::multiply(&fifth, &naturals::small(8)),
        &naturals::double(&rest),
    )
}

/// The arctangent of a quotient from 1/2 to 1 (`CORE.md` 8.3).
fn arctangent_upper(above: &Natural, below: &Natural, precision: usize) -> Natural {
    let x = shortened(
        &naturals::difference(&naturals::double(above), below),
        &naturals::add(&naturals::double(below), above),
        precision,
    );
    naturals::add(
        &arctangent_series(&inverse(2), precision),
        &arctangent_series(&x, precision),
    )
}

/// The arctangent of a quotient up to 1 (`CORE.md` 8.3).
fn arctangent_unit(above: &Natural, below: &Natural, precision: usize) -> Natural {
    if naturals::at_most(&naturals::double(above), below) {
        arctangent_series(&shortened(above, below, precision), precision)
    } else {
        arctangent_upper(above, below, precision)
    }
}

/// The arctangent of a quotient (`CORE.md` 8.3).
pub fn arctangent(above: &Natural, below: &Natural, precision: usize) -> Natural {
    if naturals::at_most(above, below) {
        arctangent_unit(above, below, precision)
    } else {
        naturals::difference(
            &half_pi(precision),
            &arctangent_unit(below, above, precision),
        )
    }
}

/// The arccosine of a quotient up to 1 (`CORE.md` 8.3).
pub fn arccosine(above: &Natural, below: &Natural, precision: usize) -> Natural {
    let square = scaled(
        &naturals::difference(below, above),
        &naturals::add(below, above),
        2 * precision,
    );
    let root = roots::square_root(&square);
    naturals::double(&arctangent_unit(
        &root,
        &naturals::unit(precision),
        precision,
    ))
}

/// The sine and the cosine of an angle, or of what is left of it after quarter turns: the
/// quarter turns are odd or not, and their halves are (`CORE.md` 8.3).
pub struct Angle {
    pub sine: Natural,
    pub cosine: Natural,
    pub crossed: bool,
    pub turned: bool,
}

/// The sine and the cosine of an angle in units, up to 2 (`CORE.md` 8.3).
fn angle(rest: Natural, crossed: bool, turned: bool, precision: usize) -> Angle {
    let x = Fraction {
        above: rest,
        below: naturals::unit(precision),
    };
    let sums = taylor(&x, precision);
    Angle {
        sine: naturals::difference(&sums.first, &sums.third),
        cosine: naturals::difference(&sums.zeroth, &sums.second),
        crossed,
        turned,
    }
}

/// The sine and the cosine of a quotient (`CORE.md` 8.3).
pub fn turns(above: &Natural, below: &Natural, precision: usize) -> Angle {
    let integers = naturals::limb_count(&naturals::divide(above, below).quotient);
    let fine = precision + integers;
    let division = naturals::divide(&scaled(above, below, fine), &half_pi(fine));
    angle(
        naturals::without(&division.remainder, integers),
        naturals::bit(&division.quotient, 0),
        naturals::bit(&division.quotient, 1),
        precision,
    )
}

/// The power of a number in units to a power of two (`CORE.md` 8.3).
fn squared(mut a: Natural, count: usize, precision: usize) -> Natural {
    let mut i = 0;
    while i < count {
        a = naturals::without(&naturals::multiply(&a, &a), precision);
        i += 1;
    }
    a
}

/// The sum of the exponential series of a quotient up to 2 (`CORE.md` 8.3).
fn exponential_series(x: &Fraction, precision: usize) -> Natural {
    let sums = taylor(x, precision);
    naturals::add(
        &naturals::add(&sums.zeroth, &sums.first),
        &naturals::add(&sums.second, &sums.third),
    )
}

/// The exponential of a quotient below 2^15 that is at most `size` limbs, in units of 15 limbs
/// (`CORE.md` 8.3).
pub fn exponential(x: &Fraction, size: usize) -> Natural {
    let precision = size + 18;
    let halvings = 23 + precision / 20;
    let reduced = Fraction {
        above: x.above.clone(),
        below: naturals::multiply(&x.below, &naturals::power_of_two(halvings)),
    };
    let series = exponential_series(&reduced, precision);
    naturals::without(&squared(series, halvings, precision), size + 3)
}

/// The quotient of two numbers as a power of two times what is left (`CORE.md` 8.3).
pub struct Mantissa {
    pub exponent: usize,
    pub divisor: Natural,
}

/// The second number times a power of two (`CORE.md` 8.3).
fn mantissa_of(below: &Natural, exponent: usize) -> Mantissa {
    Mantissa {
        exponent,
        divisor: naturals::multiply(below, &naturals::power_of_two(exponent)),
    }
}

/// The greatest power of two times the second number that is at most the first, which is not the
/// less (`CORE.md` 8.3).
pub fn mantissa(above: &Natural, below: &Natural) -> Mantissa {
    let bits = naturals::bit_length(above) - naturals::bit_length(below);
    let first = mantissa_of(below, bits);
    if naturals::at_most(&first.divisor, above) {
        first
    } else {
        mantissa_of(below, bits - 1)
    }
}

/// The inverse hyperbolic tangent of 1/3 as many times as the exponent: half the logarithm of
/// the power of two (`CORE.md` 8.3).
fn half_log_of_power(exponent: usize, precision: usize) -> Natural {
    if exponent == 0 {
        naturals::zero()
    } else {
        naturals::multiply(
            &area_tangent_series(&inverse(3), precision),
            &naturals::small(exponent as u32),
        )
    }
}

/// The logarithm of a quotient that is at least 1 (`CORE.md` 8.3).
pub fn logarithm(above: &Natural, below: &Natural, precision: usize) -> Natural {
    let parts = mantissa(above, below);
    let x = shortened(
        &naturals::difference(above, &parts.divisor),
        &naturals::add(above, &parts.divisor),
        precision,
    );
    naturals::double(&naturals::add(
        &half_log_of_power(parts.exponent, precision),
        &area_tangent_series(&x, precision),
    ))
}
