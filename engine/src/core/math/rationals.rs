//! Rational numbers, for the exact arithmetic of `Fits` and `exact` in
//! `engine/verification/lean/Specification/Ir/Primitives.lean`.
//!
//! A number has one representation: the small form when its numerator and its denominator in
//! lowest terms are below 2^127 in magnitude, the large form otherwise. Equal numbers are equal
//! representations. Arithmetic on small numbers works on machine numbers below 2^256
//! (`math::wide`) and allocates only when its result is large.

use crate::eval::storage::Stop;
use crate::math::naturals;
use crate::math::naturals::Natural;
use crate::math::orders::{is_less, Order};
use crate::math::wide;
use crate::math::wide::Wide;
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;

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
pub(crate) fn small_of(negative: bool, numerator: u128, denominator: u128) -> Rational {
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

fn direct_ratio(value: Result<Rational, Stop>) -> Rational {
    match value {
        Ok(number) => number,
        Err(_) => panic!("BUG: direct fraction reduction requires representable limb counts"),
    }
}

/// A number from parts below 2^256 in lowest terms, the denominator not zero.
fn lowest_wide(negative: bool, numerator: Wide, denominator: Wide) -> Rational {
    direct_ratio(try_lowest_wide(
        &mut Direct,
        negative,
        numerator,
        denominator,
    ))
}

fn try_lowest_wide<M: TableBuffer<u32>>(
    host: &mut M,
    negative: bool,
    numerator: Wide,
    denominator: Wide,
) -> Result<Rational, Stop> {
    if wide::below_top(numerator) && wide::below_top(denominator) {
        Ok(small_of(negative, numerator.low, denominator.low))
    } else {
        Ok(Rational::Large(Parts {
            negative,
            numerator: naturals::try_from_halves(host, numerator.low, numerator.high)?,
            denominator: naturals::try_from_halves(host, denominator.low, denominator.high)?,
        }))
    }
}

/// The quotient of two natural numbers with a sign, the second not zero.
pub fn ratio(negative: bool, numerator: Natural, denominator: Natural) -> Rational {
    direct_ratio(try_ratio(&mut Direct, negative, numerator, denominator))
}

pub(crate) fn try_ratio<M: TableBuffer<u32>>(
    host: &mut M,
    negative: bool,
    numerator: Natural,
    denominator: Natural,
) -> Result<Rational, Stop> {
    let divisor = naturals::try_gcd(host, &numerator, &denominator)?;
    if naturals::is_one(&divisor) {
        Ok(lowest(negative, numerator, denominator))
    } else {
        Ok(lowest(
            negative,
            naturals::try_divide(host, &numerator, &divisor)?.quotient,
            naturals::try_divide(host, &denominator, &divisor)?.quotient,
        ))
    }
}

/// The quotient of two numbers below 2^256 with a sign, the second not zero and below 2^255.
fn try_ratio_wide<M: TableBuffer<u32>>(
    host: &mut M,
    negative: bool,
    numerator: Wide,
    denominator: Wide,
) -> Result<Rational, Stop> {
    if wide::is_one(denominator) {
        return try_lowest_wide(host, negative, numerator, denominator);
    }
    let divisor = wide::gcd(numerator, denominator);
    if wide::is_one(divisor) {
        try_lowest_wide(host, negative, numerator, denominator)
    } else {
        try_lowest_wide(
            host,
            negative,
            wide::divide(numerator, divisor).quotient,
            wide::divide(denominator, divisor).quotient,
        )
    }
}

/// A natural number with a sign.
pub fn whole(negative: bool, magnitude: Natural) -> Rational {
    direct_ratio(try_whole(&mut Direct, negative, magnitude))
}

pub(crate) fn try_whole<M: TableBuffer<u32>>(
    host: &mut M,
    negative: bool,
    magnitude: Natural,
) -> Result<Rational, Stop> {
    Ok(lowest(negative, magnitude, naturals::try_small(host, 1)?))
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
    match try_parts(&mut Direct, a) {
        Ok(p) => p,
        Err(_) => panic!("BUG: direct access to an existing fraction cannot be refused"),
    }
}

pub(crate) fn try_parts<M: TableBuffer<u32>>(host: &mut M, a: &Rational) -> Result<Parts, Stop> {
    match a {
        Rational::Small(x) => try_small_parts(host, x),
        Rational::Large(x) => try_large_parts(host, x, x.negative),
    }
}

fn try_large_parts<M: TableBuffer<u32>>(
    host: &mut M,
    x: &Parts,
    negative: bool,
) -> Result<Parts, Stop> {
    Ok(Parts {
        negative,
        numerator: naturals::try_copy(host, &x.numerator.limbs)?,
        denominator: naturals::try_copy(host, &x.denominator.limbs)?,
    })
}

pub(crate) fn try_copy<M: TableBuffer<u32>>(host: &mut M, a: &Rational) -> Result<Rational, Stop> {
    match a {
        Rational::Small(x) => Ok(Rational::Small(*x)),
        Rational::Large(x) => Ok(Rational::Large(try_large_parts(host, x, x.negative)?)),
    }
}

fn try_small_parts<M: TableBuffer<u32>>(host: &mut M, x: &Small) -> Result<Parts, Stop> {
    Ok(Parts {
        negative: x.numerator < 0,
        numerator: naturals::try_from_u128(host, magnitude_of(x.numerator))?,
        denominator: naturals::try_from_u128(host, x.denominator as u128)?,
    })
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
    direct_ratio(try_negate(&mut Direct, a))
}

pub(crate) fn try_negate<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Rational,
) -> Result<Rational, Stop> {
    match a {
        Rational::Small(x) => Ok(Rational::Small(Small {
            numerator: -x.numerator,
            denominator: x.denominator,
        })),
        Rational::Large(x) => Ok(Rational::Large(try_large_parts(host, x, !x.negative)?)),
    }
}

/// The distance to zero, `abs`.
pub fn absolute(a: &Rational) -> Rational {
    direct_ratio(try_absolute(&mut Direct, a))
}

pub(crate) fn try_absolute<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Rational,
) -> Result<Rational, Stop> {
    match a {
        Rational::Small(x) => Ok(Rational::Small(Small {
            numerator: magnitude_of(x.numerator) as i128,
            denominator: x.denominator,
        })),
        Rational::Large(x) => Ok(Rational::Large(try_large_parts(host, x, false)?)),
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
fn try_compare_magnitudes<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Parts,
    b: &Parts,
) -> Result<Order, Stop> {
    let x = naturals::try_multiply(host, &a.numerator, &b.denominator)?;
    let y = naturals::try_multiply(host, &b.numerator, &a.denominator)?;
    Ok(naturals::compare(&x, &y))
}

fn try_compare_parts<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Parts,
    b: &Parts,
) -> Result<Order, Stop> {
    if a.negative {
        if b.negative {
            try_compare_magnitudes(host, b, a)
        } else {
            Ok(Order::Less)
        }
    } else if b.negative {
        Ok(Order::Greater)
    } else {
        try_compare_magnitudes(host, a, b)
    }
}

/// The order of two rational numbers.
pub fn compare(a: &Rational, b: &Rational) -> Order {
    match try_compare(&mut Direct, a, b) {
        Ok(order) => order,
        Err(_) => panic!("BUG: direct comparison requires representable products"),
    }
}

pub(crate) fn try_compare<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Rational,
    b: &Rational,
) -> Result<Order, Stop> {
    match (a, b) {
        (Rational::Small(x), Rational::Small(y)) => Ok(compare_small(x, y)),
        (Rational::Large(x), Rational::Large(y)) => try_compare_parts(host, x, y),
        (Rational::Small(x), Rational::Large(y)) => {
            let p = try_small_parts(host, x)?;
            try_compare_parts(host, &p, y)
        }
        (Rational::Large(x), Rational::Small(y)) => {
            let p = try_small_parts(host, y)?;
            try_compare_parts(host, x, &p)
        }
    }
}

/// The sum of two natural numbers with signs, over a denominator.
fn try_sum<M: TableBuffer<u32>>(
    host: &mut M,
    a_negative: bool,
    a: &Natural,
    b_negative: bool,
    b: &Natural,
    denominator: Natural,
) -> Result<Rational, Stop> {
    if a_negative == b_negative {
        let n = naturals::try_add(host, a, b)?;
        try_ratio(host, a_negative, n, denominator)
    } else {
        match naturals::compare(a, b) {
            Order::Less => {
                let n = naturals::try_subtract(host, b, a)?;
                try_ratio(host, b_negative, n, denominator)
            }
            Order::Equal => Ok(zero()),
            Order::Greater => {
                let n = naturals::try_subtract(host, a, b)?;
                try_ratio(host, a_negative, n, denominator)
            }
        }
    }
}

/// The sum of two numbers below 2^254 with signs, over a denominator below 2^254.
fn try_sum_wide<M: TableBuffer<u32>>(
    host: &mut M,
    a_negative: bool,
    a: Wide,
    b_negative: bool,
    b: Wide,
    denominator: Wide,
) -> Result<Rational, Stop> {
    if a_negative == b_negative {
        try_ratio_wide(host, a_negative, wide::add(a, b), denominator)
    } else {
        match wide::compare(a, b) {
            Order::Less => try_ratio_wide(host, b_negative, wide::subtract(b, a), denominator),
            Order::Equal => Ok(zero()),
            Order::Greater => try_ratio_wide(host, a_negative, wide::subtract(a, b), denominator),
        }
    }
}

fn try_sum_parts<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Parts,
    b: &Parts,
    flip: bool,
) -> Result<Exact, Stop> {
    let n = naturals::try_multiply(host, &a.numerator, &b.denominator)?;
    let m = naturals::try_multiply(host, &b.numerator, &a.denominator)?;
    let d = naturals::try_multiply(host, &a.denominator, &b.denominator)?;
    Ok(within(try_sum(
        host,
        a.negative,
        &n,
        b.negative != flip,
        &m,
        d,
    )?))
}

/// A sum or difference. Opposite signs can cancel before reduction.
pub(crate) fn try_sum_signed<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Rational,
    b: &Rational,
    flip: bool,
) -> Result<Exact, Stop> {
    match (a, b) {
        (Rational::Small(x), Rational::Small(y)) => Ok(within(try_sum_wide(
            host,
            x.numerator < 0,
            cross(x, y),
            (y.numerator < 0) != flip,
            cross(y, x),
            denominators(x, y),
        )?)),
        (Rational::Large(x), Rational::Large(y)) => try_sum_parts(host, x, y, flip),
        (Rational::Small(x), Rational::Large(y)) => {
            let p = try_small_parts(host, x)?;
            try_sum_parts(host, &p, y, flip)
        }
        (Rational::Large(x), Rational::Small(y)) => {
            let p = try_small_parts(host, y)?;
            try_sum_parts(host, x, &p, flip)
        }
    }
}

/// `add`.
pub fn add(a: &Rational, b: &Rational) -> Exact {
    direct_exact(try_sum_signed(&mut Direct, a, b, false))
}

/// `sub`.
pub fn subtract(a: &Rational, b: &Rational) -> Exact {
    direct_exact(try_sum_signed(&mut Direct, a, b, true))
}

/// Form both products at full width. Only the reduced fraction is
/// subject to the limit on an arithmetic result.
fn try_factors<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Parts,
    negative: bool,
    numerator: &Natural,
    denominator: &Natural,
) -> Result<Exact, Stop> {
    let n = naturals::try_multiply(host, &a.numerator, numerator)?;
    let d = naturals::try_multiply(host, &a.denominator, denominator)?;
    Ok(within(try_ratio(host, a.negative != negative, n, d)?))
}

fn try_product_parts<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Parts,
    b: &Parts,
    divide: bool,
) -> Result<Exact, Stop> {
    if divide {
        try_factors(host, a, b.negative, &b.denominator, &b.numerator)
    } else {
        try_factors(host, a, b.negative, &b.numerator, &b.denominator)
    }
}

/// A quotient uses the reciprocal of the second factor. The caller
/// establishes that the divisor is nonzero.
pub(crate) fn try_product<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Rational,
    b: &Rational,
    divide: bool,
) -> Result<Exact, Stop> {
    match (a, b) {
        (Rational::Small(x), Rational::Small(y)) => {
            let (n, d) = if divide {
                (cross(x, y), cross(y, x))
            } else {
                (
                    wide::product(magnitude_of(x.numerator), magnitude_of(y.numerator)),
                    denominators(x, y),
                )
            };
            Ok(within(try_ratio_wide(
                host,
                (x.numerator < 0) != (y.numerator < 0),
                n,
                d,
            )?))
        }
        (Rational::Large(x), Rational::Large(y)) => try_product_parts(host, x, y, divide),
        (Rational::Small(x), Rational::Large(y)) => {
            let p = try_small_parts(host, x)?;
            try_product_parts(host, &p, y, divide)
        }
        (Rational::Large(x), Rational::Small(y)) => {
            let p = try_small_parts(host, y)?;
            try_product_parts(host, x, &p, divide)
        }
    }
}

fn direct_exact(result: Result<Exact, Stop>) -> Exact {
    match result {
        Ok(value) => value,
        Err(_) => panic!("BUG: direct arithmetic requires representable limb counts"),
    }
}

/// `mul`.
pub fn multiply(a: &Rational, b: &Rational) -> Exact {
    direct_exact(try_product(&mut Direct, a, b, false))
}

/// `div`, with a divisor that is not zero.
pub fn divide(a: &Rational, b: &Rational) -> Exact {
    direct_exact(try_product(&mut Direct, a, b, true))
}

/// The remainder that goes with a quotient rounded down, for operands of the same sign or not.
fn try_floored<M: TableBuffer<u32>>(
    host: &mut M,
    same: bool,
    rest: Natural,
    divisor: &Natural,
) -> Result<Natural, Stop> {
    if same || naturals::is_zero(&rest) {
        Ok(rest)
    } else {
        naturals::try_subtract(host, divisor, &rest)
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
fn try_modulo_parts<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Parts,
    b: &Parts,
) -> Result<Exact, Stop> {
    let divisor = naturals::try_multiply(host, &b.numerator, &a.denominator)?;
    let dividend = naturals::try_multiply(host, &a.numerator, &b.denominator)?;
    let rest = naturals::try_divide(host, &dividend, &divisor)?.remainder;
    let n = try_floored(host, a.negative == b.negative, rest, &divisor)?;
    let d = naturals::try_multiply(host, &a.denominator, &b.denominator)?;
    Ok(within(try_ratio(host, b.negative, n, d)?))
}

pub(crate) fn try_modulo<M: TableBuffer<u32>>(
    host: &mut M,
    a: &Rational,
    b: &Rational,
) -> Result<Exact, Stop> {
    match (a, b) {
        (Rational::Small(x), Rational::Small(y)) => {
            let divisor = cross(y, x);
            let rest = wide::divide(cross(x, y), divisor).remainder;
            Ok(within(try_ratio_wide(
                host,
                y.numerator < 0,
                floored_wide((x.numerator < 0) == (y.numerator < 0), rest, divisor),
                denominators(x, y),
            )?))
        }
        (Rational::Large(x), Rational::Large(y)) => try_modulo_parts(host, x, y),
        (Rational::Small(x), Rational::Large(y)) => {
            let p = try_small_parts(host, x)?;
            try_modulo_parts(host, &p, y)
        }
        (Rational::Large(x), Rational::Small(y)) => {
            let p = try_small_parts(host, y)?;
            try_modulo_parts(host, x, &p)
        }
    }
}

/// `mod`, with a divisor that is not zero: `a - b * floor(a / b)`.
pub fn modulo(a: &Rational, b: &Rational) -> Exact {
    direct_exact(try_modulo(&mut Direct, a, b))
}

/// Whether a quotient is rounded away from zero.
fn try_goes_away<M: TableBuffer<u32>>(
    host: &mut M,
    rounding: Rounding,
    negative: bool,
    rest: &Natural,
    divisor: &Natural,
) -> Result<bool, Stop> {
    match rounding {
        Rounding::Down => Ok(negative && !naturals::is_zero(rest)),
        Rounding::Up => Ok(!negative && !naturals::is_zero(rest)),
        Rounding::Nearest => {
            let doubled = naturals::try_scale(host, &rest.limbs, 2, 0)?;
            Ok(!is_less(naturals::compare(&doubled, divisor)))
        }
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

/// Round a signed quotient to a whole number. An increment can carry
/// into one extra limb.
fn try_rounded<M: TableBuffer<u32>>(
    host: &mut M,
    rounding: Rounding,
    negative: bool,
    a: &Natural,
    b: &Natural,
) -> Result<Natural, Stop> {
    let division = naturals::try_divide(host, a, b)?;
    if try_goes_away(host, rounding, negative, &division.remainder, b)? {
        naturals::try_scale(host, &division.quotient.limbs, 1, 1)
    } else {
        Ok(division.quotient)
    }
}

fn rounded(rounding: Rounding, negative: bool, a: &Natural, b: &Natural) -> Natural {
    match try_rounded(&mut Direct, rounding, negative, a, b) {
        Ok(n) => n,
        Err(_) => panic!("BUG: direct arithmetic requires representable limb counts"),
    }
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
fn try_round_parts<M: TableBuffer<u32>>(
    host: &mut M,
    rounding: Rounding,
    a: &Parts,
    step: &Parts,
) -> Result<Exact, Stop> {
    let n = naturals::try_multiply(host, &a.numerator, &step.denominator)?;
    let d = naturals::try_multiply(host, &a.denominator, &step.numerator)?;
    let quotient = try_rounded(host, rounding, a.negative, &n, &d)?;
    let top = naturals::try_multiply(host, &quotient, &step.numerator)?;
    let bottom = naturals::try_copy(host, &step.denominator.limbs)?;
    Ok(within(try_ratio(host, a.negative, top, bottom)?))
}

/// A small number rounded to a whole multiple of a small step that is greater than zero, or none
/// when the result is large. The quotient is divided by its common divisor with the denominator
/// of the step first, so that it is below 2^128 when the result is small.
fn try_round_small<M: TableBuffer<u32>>(
    host: &mut M,
    rounding: Rounding,
    x: &Small,
    step: &Small,
) -> Result<Option<Rational>, Stop> {
    let quotient = rounded_wide(rounding, x.numerator < 0, cross(x, step), cross(step, x));
    let below = wide::from_u128(step.denominator as u128);
    let divisor = wide::gcd(quotient, below);
    let count = wide::divide(quotient, divisor).quotient;
    if count.high == 0 {
        Ok(Some(try_ratio_wide(
            host,
            x.numerator < 0,
            wide::product(count.low, step.numerator as u128),
            wide::divide(below, divisor).quotient,
        )?))
    } else {
        Ok(None)
    }
}

/// A number rounded to a whole multiple of a step that is greater than zero.
pub(crate) fn try_round_to<M: TableBuffer<u32>>(
    host: &mut M,
    rounding: Rounding,
    a: &Rational,
    step: &Rational,
) -> Result<Exact, Stop> {
    match (a, step) {
        (Rational::Small(x), Rational::Small(y)) => match try_round_small(host, rounding, x, y)? {
            Some(r) => Ok(within(r)),
            None => {
                let p = try_small_parts(host, x)?;
                let q = try_small_parts(host, y)?;
                try_round_parts(host, rounding, &p, &q)
            }
        },
        (Rational::Large(x), Rational::Large(y)) => try_round_parts(host, rounding, x, y),
        (Rational::Small(x), Rational::Large(y)) => {
            let p = try_small_parts(host, x)?;
            try_round_parts(host, rounding, &p, y)
        }
        (Rational::Large(x), Rational::Small(y)) => {
            let p = try_small_parts(host, y)?;
            try_round_parts(host, rounding, x, &p)
        }
    }
}

fn round_to(rounding: Rounding, a: &Rational, step: &Rational) -> Exact {
    direct_exact(try_round_to(&mut Direct, rounding, a, step))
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

/// Both powers use the exponent magnitude. A negative exponent
/// exchanges the numerator and denominator after exponentiation.
fn power_parts<M: TableBuffer<u32>>(
    host: &mut M,
    base: &Parts,
    exponent: &Parts,
) -> Result<Exact, Stop> {
    let above = naturals::try_power(host, &base.numerator, &exponent.numerator)?;
    if above.is_none() {
        return Ok(Exact::TooLarge);
    }
    let below = naturals::try_power(host, &base.denominator, &exponent.numerator)?;
    let negative = power_is_negative(base, exponent);
    if exponent.negative {
        Ok(power_of(negative, below, above))
    } else {
        Ok(power_of(negative, above, below))
    }
}

/// `pow` with an exponent that is an integer; not zero to a negative one.
pub fn power(base: &Rational, exponent: &Rational) -> Exact {
    direct_exact(try_power(&mut Direct, base, exponent))
}

pub(crate) fn try_power<M: TableBuffer<u32>>(
    host: &mut M,
    base: &Rational,
    exponent: &Rational,
) -> Result<Exact, Stop> {
    match (base, exponent) {
        (Rational::Small(x), Rational::Small(y)) => match power_small(x, y) {
            Some(r) => Ok(within(r)),
            None => {
                let b = try_small_parts(host, x)?;
                let e = try_small_parts(host, y)?;
                power_parts(host, &b, &e)
            }
        },
        (Rational::Large(x), Rational::Large(y)) => power_parts(host, x, y),
        (Rational::Small(x), Rational::Large(y)) => {
            let b = try_small_parts(host, x)?;
            power_parts(host, &b, y)
        }
        (Rational::Large(x), Rational::Small(y)) => {
            let e = try_small_parts(host, y)?;
            power_parts(host, x, &e)
        }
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
pub(crate) fn is_small_exact(x: &Small) -> bool {
    x.denominator > 0
        && x.numerator > -170141183460469231731687303715884105727 - 1
        && wide::is_one(wide::gcd(
            wide::from_u128(magnitude_of(x.numerator)),
            wide::from_u128(x.denominator as u128),
        ))
}

/// A large number does not fit the small form.
pub(crate) fn is_large(a: &Parts) -> bool {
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
    fn fraction_reduction_stops_at_the_first_refused_limb_buffer() {
        use crate::eval::storage::Reservations;

        let check = |trace: &[usize],
                     expected: Rational,
                     run: fn(&mut Reservations) -> Result<Rational, Stop>| {
            for grants in 0..=trace.len() {
                let mut host = Reservations {
                    sizes: vec![13],
                    grants: grants + 1,
                };
                let result = run(&mut host);
                assert_eq!(host.sizes[0], 13);
                assert_eq!(host.sizes[1..], trace[..(grants + 1).min(trace.len())]);
                if grants == trace.len() {
                    let r = result.unwrap();
                    assert!(is_exact(&r));
                    assert!(same(&r, &expected));
                } else {
                    assert!(matches!(result, Err(Stop::Refused)));
                }
            }
        };
        check(&[1], q(true, 7, 1), |host| {
            try_whole(host, true, natural(7))
        });
        check(&[1; 7], q(true, 3, 2), |host| {
            try_ratio(host, true, natural(6), natural(4))
        });
        check(&[], q(false, 3, 2), |host| {
            try_ratio_wide(host, false, wide::from_u128(6), wide::from_u128(4))
        });
        check(&[8, 5, 8, 1], whole(false, naturals::unit(4)), |host| {
            try_ratio_wide(
                host,
                false,
                wide::product(1 << 64, 1 << 64),
                wide::from_u128(1),
            )
        });
    }

    #[test]
    fn sums_remainders_and_rounding_preserve_each_allocation_prefix() {
        use crate::eval::storage::Reservations;

        fn check(expected: Rational, run: impl Fn(&mut Reservations) -> Result<Exact, Stop>) {
            let mut host = Reservations {
                sizes: vec![13],
                grants: usize::MAX,
            };
            let result = run(&mut host).unwrap();
            assert!(same_exact(&result, &Exact::Value(expected)));
            assert!(host.sizes.len() > 1);
            for grants in 1..host.sizes.len() {
                let mut stopped = Reservations {
                    sizes: vec![13],
                    grants,
                };
                assert!(matches!(run(&mut stopped), Err(Stop::Refused)));
                assert_eq!(stopped.sizes, host.sizes[..=grants]);
            }
        }

        let magnitude = naturals::unit(4);
        let big = whole(false, magnitude.clone());
        let negative = whole(true, magnitude.clone());
        let above = whole(false, naturals::add(&magnitude, &natural(1)));
        let below = whole(false, natural(u128::MAX));
        let three = q(false, 3, 1);
        check(above, |host| try_sum_signed(host, &one(), &big, false));
        check(below.clone(), |host| {
            try_sum_signed(host, &big, &one(), true)
        });
        check(zero(), |host| try_sum_signed(host, &big, &negative, false));
        check(q(false, 2, 1), |host| try_modulo(host, &negative, &three));
        check(below, |host| {
            try_round_to(host, Rounding::Nearest, &big, &three)
        });
        let step = q(false, 3, 1 << 126);
        let x = q(false, 1 << 126, 1);
        let numerator = naturals::subtract(
            &naturals::multiply(&natural(1 << 126), &natural(1 << 126)),
            &natural(1),
        );
        check(ratio(false, numerator, natural(1 << 126)), |host| {
            try_round_to(host, Rounding::Down, &x, &step)
        });
    }

    #[test]
    fn products_borrow_the_large_magnitudes_and_check_reduction() {
        use crate::eval::storage::Reservations;

        let big = whole(false, naturals::unit(4));
        let half = q(true, 1, 2);
        let twice = naturals::double(&naturals::unit(4));
        for (x, y, divide, expected) in [
            (&big, &big, true, one()),
            (&big, &half, false, whole(true, natural(1 << 127))),
            (&half, &big, false, whole(true, natural(1 << 127))),
            (&big, &half, true, whole(true, twice.clone())),
            (&half, &big, true, ratio(true, natural(1), twice)),
        ] {
            let mut host = Reservations {
                sizes: vec![13],
                grants: usize::MAX,
            };
            let result = try_product(&mut host, x, y, divide).unwrap();
            assert!(same_exact(&result, &Exact::Value(expected)));
            if matches!((x, y), (Rational::Large(_), Rational::Large(_))) {
                assert_eq!(&host.sizes[..3], &[13, 6, 5]);
            } else {
                assert_eq!(&host.sizes[..5], &[13, 4, 1, 4, 1]);
            }
            for grants in 1..host.sizes.len() {
                let mut stopped = Reservations {
                    sizes: vec![13],
                    grants,
                };
                assert!(matches!(
                    try_product(&mut stopped, x, y, divide),
                    Err(Stop::Refused)
                ));
                assert_eq!(stopped.sizes, host.sizes[..=grants]);
            }
        }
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
                assert!(same_exact(
                    &add(a, b),
                    &direct_exact(try_sum_parts(&mut Direct, &p, &r, false))
                ));
                assert!(same_exact(
                    &subtract(a, b),
                    &direct_exact(try_sum_parts(&mut Direct, &p, &r, true))
                ));
                assert!(same_order(
                    compare(a, b),
                    try_compare_parts(&mut Direct, &p, &r).expect("small operand products fit")
                ));
                assert_eq!(
                    same(a, b),
                    same_order(
                        try_compare_parts(&mut Direct, &p, &r).expect("small operand products fit"),
                        Order::Equal
                    )
                );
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
                    assert!(same_exact(
                        &modulo(a, b),
                        &direct_exact(try_modulo_parts(&mut Direct, &p, &r))
                    ));
                }
                if !is_zero(b) && !is_negative(b) {
                    for rounding in [Rounding::Down, Rounding::Up, Rounding::Nearest] {
                        assert!(same_exact(
                            &round_to(rounding, a, b),
                            &direct_exact(try_round_parts(&mut Direct, rounding, &p, &r))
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
    fn integer_powers_stop_at_the_first_denied_product_or_conversion() {
        use crate::eval::storage::Reservations;

        let base = whole(true, naturals::power_of_two(130));
        let big = whole(false, naturals::power_of_two(128));
        let two = from_i64(2);
        let cube = from_i64(-3);
        for (x, e, expected) in [
            (&two, &cube, Exact::Value(q(false, 1, 8))),
            (
                &two,
                &from_i64(130),
                Exact::Value(whole(false, naturals::power_of_two(130))),
            ),
            (
                &base,
                &cube,
                Exact::Value(ratio(true, natural(1), naturals::power_of_two(390))),
            ),
            (&base, &zero(), Exact::Value(one())),
            (&two, &big, Exact::TooLarge),
            (&base, &big, Exact::TooLarge),
            (&q(false, 1, 2), &from_i64(32768), Exact::TooLarge),
        ] {
            let mut host = Reservations {
                sizes: vec![13],
                grants: usize::MAX,
            };
            let result = try_power(&mut host, x, e).unwrap();
            assert!(same_exact(&result, &expected));
            if is_negative(e) && matches!(x, Rational::Small(_)) {
                assert_eq!(host.sizes, [13]);
            } else {
                assert!(host.sizes.len() > 1);
            }
            for grants in 1..host.sizes.len() {
                let mut stopped = Reservations {
                    sizes: vec![13],
                    grants,
                };
                assert!(matches!(try_power(&mut stopped, x, e), Err(Stop::Refused)));
                assert_eq!(stopped.sizes, host.sizes[..=grants]);
            }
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
                            &direct_exact(power_parts(&mut Direct, &parts(&a), &parts(&e)))
                        ));
                    }
                }
            }
        }
    }
}
