//! Approximate functions (`CORE.md` 8.1): `sqrt`, `exp`, `log`, `sin`, `cos`, `tan`,
//! `asin`, `acos`, `atan`, and `^` whose exact result is irrational.
//!
//! A result is the exact value when that is rational, else the value correctly rounded
//! to 28 decimal places: `N / 10^28` with `N` the integer nearest to `f(x) · 10^28`.
//! Everything is integer arithmetic. An enclosure ([`Ball`]) of `f(x)` at a precision
//! of `scale` bits is refined until both of its ends round to the same `N`
//! ([`correctly_rounded`]). That ends at every operand: `f(x)` is irrational there, so
//! it is not a rounding boundary.
//!
//! The only veto boundary besides the domain is [`MAX_RATIONAL_BITS`] on the result.

use std::cmp::Ordering;

use crate::bigint::{BigInt, BigUint};
use crate::rational::{
    rational_abs, rational_new, rational_one, rational_zero, try_sub, NumericFailure,
    RationalInteger, MAX_RATIONAL_BITS,
};

type Outcome<T> = Result<T, NumericFailure>;

/// Decimal places of a rounded result.
const RESULT_PLACES: u32 = 28;
/// `10^28 < 2^94`: the bits of an enclosure that the 28 places need.
const RESULT_BITS: u64 = 94;
/// Bits beyond [`RESULT_BITS`] at the first attempt; doubled at every retry.
const FIRST_GUARD_BITS: u64 = 32;
/// `exp(x)` vetoes for `x` from `EXP_VETO_FROM_HUNDREDTHS / 100 = 22713.05` on: that is
/// above `32768 · ln 2 = 22713.0468`, so `exp(x) > 2^32768`, and the numerator of
/// `N / 10^28` in lowest terms is at least `N / 10^28 > exp(x) - 10^-28`: more than
/// 32,768 bits. Below it the reduction by `10^28` may bring the numerator within the limit, so
/// only `N` decides (`CORE.md` 8.1): `exp(22649)` has a value, `exp(22650)` vetoes.
const EXP_VETO_FROM_HUNDREDTHS: i64 = 2_271_305;
/// `exp(x)` rounds to `0` for `x` up to here: `exp(-70) · 10^28 < 4 · 10^-3 < 1/2`.
const EXP_ZERO_UP_TO: i64 = -70;
/// The root path of `^` takes roots of degree at most this.
const ROOT_PATH_MAX_DEGREE: u64 = 64;
/// The root path of `^` is taken when its estimate of the bits of `x^p · 10^(28q)`,
/// `|p| · (b(n) + b(d)) + 94 · q`, is at most this (`CORE.md` 8.1).
const ROOT_PATH_MAX_BITS: u64 = 4 * MAX_RATIONAL_BITS;

fn int(value: i64) -> BigInt {
    BigInt::from_i64(value)
}

fn power_of_two(bits: u64) -> Outcome<BigInt> {
    Ok(BigInt::one().try_shl(bits)?)
}

fn ten_to_places() -> Outcome<BigInt> {
    Ok(int(10).try_pow(&BigUint::try_from_u32(RESULT_PLACES)?)?)
}

fn bits_of(value: u64) -> u64 {
    u64::from(u64::BITS - value.leading_zeros())
}

/// The integer nearest to `numerator / denominator` for a positive denominator; a half
/// goes away from zero. Only used to pick a reduction, so any near integer is correct.
fn nearest_quotient(numerator: &BigInt, denominator: &BigInt) -> Outcome<BigInt> {
    let (quotient, remainder) = numerator.try_abs()?.try_div_rem(denominator)?;
    let rounded = if remainder.try_shl(1)? >= *denominator {
        quotient.try_add(&BigInt::one())?
    } else {
        quotient
    };
    if numerator.is_negative() {
        Ok(rounded.try_neg()?)
    } else {
        Ok(rounded)
    }
}

fn small(value: &BigInt) -> i64 {
    value
        .to_i128()
        .and_then(|value| i64::try_from(value).ok())
        .expect("BUG: a reduction count of an operand within the bit limit fits i64")
}

// ---------------------------------------------------------------------------
// Enclosures
// ---------------------------------------------------------------------------

/// An enclosure: the real value lies in `[(mid - rad) / 2^scale, (mid + rad) / 2^scale]`.
/// Every operation adds its truncation error to `rad`, so the enclosure stays sound.
#[derive(Debug)]
struct Ball {
    mid: BigInt,
    rad: BigInt,
    scale: u64,
}

impl Ball {
    fn exact(mid: BigInt, scale: u64) -> Self {
        Ball {
            mid,
            rad: BigInt::zero(),
            scale,
        }
    }

    fn integer(value: i64, scale: u64) -> Outcome<Self> {
        Ok(Self::exact(int(value).try_shl(scale)?, scale))
    }

    fn rational(value: &RationalInteger, scale: u64) -> Outcome<Self> {
        let (mid, remainder) = value
            .to_big_numer()
            .try_shl(scale)?
            .try_div_rem(&value.to_big_denom())?;
        let rad = if remainder.is_zero() {
            BigInt::zero()
        } else {
            BigInt::one()
        };
        Ok(Ball { mid, rad, scale })
    }

    fn try_clone(&self) -> Outcome<Self> {
        Ok(Ball {
            mid: self.mid.try_clone()?,
            rad: self.rad.try_clone()?,
            scale: self.scale,
        })
    }

    fn same_scale(&self, other: &Ball) {
        assert_eq!(
            self.scale, other.scale,
            "BUG: enclosures combined at different scales"
        );
    }

    /// `|mid| + rad`: an upper bound of the magnitude, in units of `2^-scale`.
    fn upper(&self) -> Outcome<BigInt> {
        Ok(self.mid.try_abs()?.try_add(&self.rad)?)
    }

    fn upper_at_most(&self, units: i64) -> Outcome<bool> {
        Ok(self.upper()? <= int(units))
    }

    /// `|value| <= 2^-halvings` for every value in the enclosure.
    fn magnitude_at_most_half_power(&self, halvings: u64) -> Outcome<bool> {
        assert!(
            halvings <= self.scale,
            "BUG: bound finer than the enclosure"
        );
        Ok(self.upper()? <= power_of_two(self.scale - halvings)?)
    }

    fn contains_zero(&self) -> bool {
        self.mid.magnitude().cmp(self.rad.magnitude()) != Ordering::Greater
    }

    fn widen(self, extra: &BigInt) -> Outcome<Self> {
        Ok(Ball {
            rad: self.rad.try_add(extra)?,
            ..self
        })
    }

    fn add(&self, other: &Ball) -> Outcome<Self> {
        self.same_scale(other);
        Ok(Ball {
            mid: self.mid.try_add(&other.mid)?,
            rad: self.rad.try_add(&other.rad)?,
            scale: self.scale,
        })
    }

    fn sub(&self, other: &Ball) -> Outcome<Self> {
        self.add(&other.neg()?)
    }

    fn neg(&self) -> Outcome<Self> {
        Ok(Ball {
            mid: self.mid.try_neg()?,
            rad: self.rad.try_clone()?,
            scale: self.scale,
        })
    }

    fn mul(&self, other: &Ball) -> Outcome<Self> {
        self.same_scale(other);
        let mid = self.mid.try_mul(&other.mid)?.try_shr(self.scale)?;
        let error = self
            .mid
            .try_abs()?
            .try_mul(&other.rad)?
            .try_add(&other.mid.try_abs()?.try_mul(&self.rad)?)?
            .try_add(&self.rad.try_mul(&other.rad)?)?;
        Ok(Ball {
            mid,
            rad: error.try_shr(self.scale)?.try_add(&int(2))?,
            scale: self.scale,
        })
    }

    fn mul_int(&self, factor: &BigInt) -> Outcome<Self> {
        Ok(Ball {
            mid: self.mid.try_mul(factor)?,
            rad: self.rad.try_mul(&factor.try_abs()?)?,
            scale: self.scale,
        })
    }

    fn div_int(&self, divisor: &BigInt) -> Outcome<Self> {
        assert!(divisor.is_positive(), "BUG: enclosure divided by {divisor}");
        Ok(Ball {
            mid: self.mid.try_div_trunc(divisor)?,
            rad: self.rad.try_div_trunc(divisor)?.try_add(&int(2))?,
            scale: self.scale,
        })
    }

    fn mul_rational(&self, factor: &RationalInteger) -> Outcome<Self> {
        self.mul_int(&factor.to_big_numer())?
            .div_int(&factor.to_big_denom())
    }

    /// `None` when the divisor's enclosure contains zero: a finer one may not.
    fn div(&self, divisor: &Ball) -> Outcome<Option<Self>> {
        self.same_scale(divisor);
        if divisor.contains_zero() {
            return Ok(None);
        }
        // |(a + e1) / (b + e2) - a / b| <= (r1 |b| + |a| r2) / (|b| (|b| - r2)).
        let magnitude = divisor.mid.try_abs()?;
        let error = self
            .rad
            .try_mul(&magnitude)?
            .try_add(&self.mid.try_abs()?.try_mul(&divisor.rad)?)?
            .try_shl(self.scale)?;
        let bound = magnitude.try_mul(&magnitude.try_sub(&divisor.rad)?)?;
        Ok(Some(Ball {
            mid: self.mid.try_shl(self.scale)?.try_div_trunc(&divisor.mid)?,
            rad: error.try_div_trunc(&bound)?.try_add(&int(2))?,
            scale: self.scale,
        }))
    }

    /// The value times `2^exponent`.
    fn times_power_of_two(&self, exponent: i64) -> Outcome<Self> {
        let shift = exponent.unsigned_abs();
        if exponent >= 0 {
            Ok(Ball {
                mid: self.mid.try_shl(shift)?,
                rad: self.rad.try_shl(shift)?,
                scale: self.scale,
            })
        } else {
            Ok(Ball {
                mid: self.mid.try_shr(shift)?,
                rad: self.rad.try_shr(shift)?.try_add(&int(2))?,
                scale: self.scale,
            })
        }
    }

    /// The same value at another scale.
    fn at(&self, scale: u64) -> Outcome<Self> {
        match scale.cmp(&self.scale) {
            Ordering::Equal => self.try_clone(),
            Ordering::Greater => Ok(Ball {
                mid: self.mid.try_shl(scale - self.scale)?,
                rad: self.rad.try_shl(scale - self.scale)?,
                scale,
            }),
            Ordering::Less => {
                let shift = self.scale - scale;
                Ok(Ball {
                    mid: self.mid.try_shr(shift)?,
                    rad: self.rad.try_shr(shift)?.try_add(&int(2))?,
                    scale,
                })
            }
        }
    }

    /// The exact rational at the centre.
    fn centre(&self) -> Outcome<RationalInteger> {
        RationalInteger::try_new(self.mid.try_clone()?, power_of_two(self.scale)?)
    }

    /// `rad` expressed at `scale`, rounded up.
    fn radius_at(&self, scale: u64) -> Outcome<BigInt> {
        if scale >= self.scale {
            Ok(self.rad.try_shl(scale - self.scale)?)
        } else {
            Ok(self
                .rad
                .try_shr(self.scale - scale)?
                .try_add(&BigInt::one())?)
        }
    }
}

// ---------------------------------------------------------------------------
// Series and constants
// ---------------------------------------------------------------------------

/// `Σ z^(2j+1) / (2j+1)` (`atanh`), or with alternating signs (`atan`), for `|z| <= 1/2`.
/// The remainder after the last term is below `4/3` of the next power of `z`: at most
/// 16 units once that power is at most 8.
fn odd_series(z: &Ball, alternating: bool) -> Outcome<Ball> {
    assert!(
        z.magnitude_at_most_half_power(1)?,
        "BUG: series argument not reduced to at most 1/2"
    );
    let square = z.mul(z)?;
    let mut power = z.try_clone()?;
    let mut sum = Ball::exact(BigInt::zero(), z.scale);
    let mut index: i64 = 0;
    loop {
        let term = power.div_int(&int(2 * index + 1))?;
        sum = if alternating && index % 2 == 1 {
            sum.sub(&term)?
        } else {
            sum.add(&term)?
        };
        power = power.mul(&square)?;
        index += 1;
        if power.upper_at_most(8)? {
            return sum.widen(&int(16));
        }
    }
}

/// [`odd_series`] at `z = 1/m` for an integer `m >= 3`, by division only.
fn inverse_odd_series(m: i64, alternating: bool, scale: u64) -> Outcome<Ball> {
    let square = int(m * m);
    let mut power = Ball::rational(&rational_new(1, m), scale)?;
    let mut sum = Ball::exact(BigInt::zero(), scale);
    let mut index: i64 = 0;
    loop {
        let term = power.div_int(&int(2 * index + 1))?;
        sum = if alternating && index % 2 == 1 {
            sum.sub(&term)?
        } else {
            sum.add(&term)?
        };
        power = power.div_int(&square)?;
        index += 1;
        if power.upper_at_most(8)? {
            return sum.widen(&int(16));
        }
    }
}

/// `ln 2 = 2 · atanh(1/3)`.
fn ln_two(scale: u64) -> Outcome<Ball> {
    inverse_odd_series(3, false, scale + 8)?
        .mul_int(&int(2))?
        .at(scale)
}

/// `π = 16 · atan(1/5) - 4 · atan(1/239)` (Machin).
fn pi(scale: u64) -> Outcome<Ball> {
    let work = scale + 8;
    inverse_odd_series(5, true, work)?
        .mul_int(&int(16))?
        .sub(&inverse_odd_series(239, true, work)?.mul_int(&int(4))?)?
        .at(scale)
}

fn half_pi(scale: u64) -> Outcome<Ball> {
    pi(scale + 2)?.div_int(&int(2))?.at(scale)
}

// ---------------------------------------------------------------------------
// Enclosures of the functions
// ---------------------------------------------------------------------------

/// `exp(x) = 2^n · exp(r / 2^k)^(2^k)` with `r = x - n · ln 2`, `|r| <= 1/2`.
/// The caller keeps `x` near [`EXP_ZERO_UP_TO`, `EXP_VETO_FROM_HUNDREDTHS / 100`].
fn exp_enclosure(x: &RationalInteger, scale: u64) -> Outcome<Ball> {
    let n = nearest_quotient(&Ball::rational(x, 64)?.mid, &ln_two(64)?.mid)?;
    let shift = small(&n);
    assert!(
        shift.abs() <= 40_000,
        "BUG: exp operand {x} outside the range its callers check"
    );
    let squarings = scale.isqrt() / 2 + 2;
    let work = scale + shift.unsigned_abs() + squarings + 16;
    let multiple = ln_two(work + bits_of(shift.unsigned_abs()) + 8)?
        .mul_int(&n)?
        .at(work)?;
    let reduced = Ball::rational(x, work)?.sub(&multiple)?;
    assert!(
        reduced.magnitude_at_most_half_power(1)?,
        "BUG: exp reduction left more than 1/2"
    );
    let argument = reduced.times_power_of_two(-i64::try_from(squarings).expect("BUG: small"))?;
    // Taylor: after the term `t_k`, the remainder is at most `|t_k|` since `|argument| <= 1/2`.
    let mut term = Ball::integer(1, work)?;
    let mut sum = term.try_clone()?;
    let mut index: i64 = 1;
    loop {
        term = term.mul(&argument)?.div_int(&int(index))?;
        sum = sum.add(&term)?;
        index += 1;
        if term.upper_at_most(8)? {
            break;
        }
    }
    sum = sum.widen(&int(16))?;
    for _ in 0..squarings {
        sum = sum.mul(&sum)?;
    }
    sum.times_power_of_two(shift)?.at(scale)
}

/// `exp` of an enclosure of width below 1: `|exp(c + d) - exp(c)| <= 2 |d| exp(c)` for
/// `|d| <= 1`, by convexity.
fn exp_of_enclosure(t: &Ball, scale: u64) -> Outcome<Option<Ball>> {
    if t.rad >= power_of_two(t.scale)? {
        return Ok(None);
    }
    let at_centre = exp_enclosure(&t.centre()?, scale)?;
    let spread = at_centre
        .upper()?
        .try_mul(&t.rad)?
        .try_shl(1)?
        .try_shr(t.scale)?
        .try_add(&BigInt::one())?;
    Ok(Some(at_centre.widen(&spread)?))
}

/// `log(x) = k · ln 2 + 2 · atanh((m - 1) / (m + 1))` for `x = 2^k · m`, `1/2 < m < 2`.
fn log_enclosure(x: &RationalInteger, scale: u64) -> Outcome<Ball> {
    let numerator = x.to_big_numer();
    let denominator = x.to_big_denom();
    assert!(
        numerator.is_positive(),
        "BUG: log of {x}; callers check the domain"
    );
    let k = i64::try_from(numerator.bits()).expect("BUG: bit length fits i64")
        - i64::try_from(denominator.bits()).expect("BUG: bit length fits i64");
    let (top, bottom) = if k >= 0 {
        (numerator, denominator.try_shl(k.unsigned_abs())?)
    } else {
        (numerator.try_shl(k.unsigned_abs())?, denominator)
    };
    let z = RationalInteger::try_new(top.try_sub(&bottom)?, top.try_add(&bottom)?)?;
    let work = scale + 16;
    let series = odd_series(&Ball::rational(&z, work)?, false)?.mul_int(&int(2))?;
    let multiple = ln_two(work + bits_of(k.unsigned_abs()) + 8)?
        .mul_int(&int(k))?
        .at(work)?;
    multiple.add(&series)?.at(scale)
}

/// `sin(x)` and `cos(x)` from `r = x - q · π/2` and the quadrant `q mod 4`.
fn sin_cos_enclosure(x: &RationalInteger, scale: u64) -> Outcome<(Ball, Ball)> {
    let magnitude_bits = (i64::try_from(x.numer_magnitude_bits()).expect("BUG: fits i64")
        - i64::try_from(x.denom_magnitude_bits()).expect("BUG: fits i64")
        + 1)
    .max(0)
    .unsigned_abs();
    let work = scale + 16;
    let wide = work + magnitude_bits + 16;
    let quarter_turn = half_pi(wide)?;
    let operand = Ball::rational(x, wide)?;
    let quadrants = nearest_quotient(&operand.mid, &quarter_turn.mid)?;
    let r = operand.sub(&quarter_turn.mul_int(&quadrants)?)?.at(work)?;
    assert!(
        r.magnitude_at_most_half_power(0)?,
        "BUG: sin and cos reduction left more than 1"
    );
    let square = r.mul(&r)?;
    // Alternating series of decreasing terms: the remainder is below the last term.
    let mut term = r.try_clone()?;
    let mut sin = r.try_clone()?;
    let mut index: i64 = 1;
    loop {
        term = term
            .mul(&square)?
            .div_int(&int((2 * index) * (2 * index + 1)))?
            .neg()?;
        sin = sin.add(&term)?;
        index += 1;
        if term.upper_at_most(8)? {
            break;
        }
    }
    let sin = sin.widen(&int(16))?;
    let mut term = Ball::integer(1, work)?;
    let mut cos = term.try_clone()?;
    let mut index: i64 = 1;
    loop {
        term = term
            .mul(&square)?
            .div_int(&int((2 * index - 1) * (2 * index)))?
            .neg()?;
        cos = cos.add(&term)?;
        index += 1;
        if term.upper_at_most(8)? {
            break;
        }
    }
    let cos = cos.widen(&int(16))?;
    let quadrant = small(&quadrants.try_rem(&int(4))?).rem_euclid(4);
    let (sin, cos) = match quadrant {
        0 => (sin, cos),
        1 => (cos, sin.neg()?),
        2 => (sin.neg()?, cos.neg()?),
        3 => (cos.neg()?, sin),
        _ => unreachable!("BUG: a remainder modulo 4"),
    };
    Ok((sin.at(scale)?, cos.at(scale)?))
}

fn is_greater(value: &RationalInteger, bound: &RationalInteger) -> Outcome<bool> {
    Ok(value.try_cmp(bound)? == Ordering::Greater)
}

/// `atan(x)`: odd, `π/2 - atan(1/x)` above 1, `π/4 + atan((x - 1) / (x + 1))` from 1/2
/// up to 1, the series below 1/2.
fn atan_enclosure(x: &RationalInteger, scale: u64) -> Outcome<Ball> {
    let work = scale + 16;
    let magnitude = rational_abs(x)?;
    let one = rational_one();
    let value = if is_greater(&magnitude, &one)? {
        let reciprocal =
            RationalInteger::try_new(magnitude.to_big_denom(), magnitude.to_big_numer())?;
        half_pi(work)?.sub(&atan_of_at_most_one(&reciprocal, work)?)?
    } else {
        atan_of_at_most_one(&magnitude, work)?
    };
    let signed = if x.numer_is_negative() {
        value.neg()?
    } else {
        value
    };
    signed.at(scale)
}

fn atan_of_at_most_one(u: &RationalInteger, scale: u64) -> Outcome<Ball> {
    if u.try_cmp(&rational_new(1, 2))? == Ordering::Less {
        return odd_series(&Ball::rational(u, scale)?, true);
    }
    let numerator = u.to_big_numer();
    let denominator = u.to_big_denom();
    let z = RationalInteger::try_new(
        numerator.try_sub(&denominator)?,
        numerator.try_add(&denominator)?,
    )?;
    pi(scale + 2)?
        .div_int(&int(4))?
        .at(scale)?
        .add(&odd_series(&Ball::rational(&z, scale)?, true)?)
}

/// `atan` of an enclosure: `atan` is 1-Lipschitz.
fn atan_of_enclosure(t: &Ball, scale: u64) -> Outcome<Ball> {
    atan_enclosure(&t.centre()?, scale)?.widen(&t.radius_at(scale)?)
}

/// `sqrt(v)` for `v >= 0` from the integer square root: the value lies in `[s, s + 1)`
/// units for `s = ⌊sqrt(v · 2^(2 · scale))⌋`.
fn sqrt_enclosure(v: &RationalInteger, scale: u64) -> Outcome<Ball> {
    let floor = v
        .to_big_numer()
        .try_shl(2 * scale)?
        .try_div_trunc(&v.to_big_denom())?;
    let root = floor.try_nth_root(&BigUint::try_from_u32(2)?)?;
    Ok(Ball {
        mid: root,
        rad: BigInt::one(),
        scale,
    })
}

/// `asin(x)` for `|x| <= 1`: `atan(x / sqrt(1 - x²))` when `x² <= 1/2`, else
/// `sign(x) · (π/2 - atan(sqrt(1 - x²) / |x|))`.
fn asin_enclosure(x: &RationalInteger, scale: u64) -> Outcome<Option<Ball>> {
    let work = scale + 16;
    let magnitude = rational_abs(x)?;
    let square = crate::rational::try_mul(&magnitude, &magnitude)?;
    let complement = try_sub(&rational_one(), &square)?;
    let root = sqrt_enclosure(&complement, work)?;
    let operand = Ball::rational(&magnitude, work)?;
    let value = if square.try_cmp(&rational_new(1, 2))? != Ordering::Greater {
        let Some(tangent) = operand.div(&root)? else {
            return Ok(None);
        };
        atan_of_enclosure(&tangent, work)?
    } else {
        let Some(cotangent) = root.div(&operand)? else {
            return Ok(None);
        };
        half_pi(work)?.sub(&atan_of_enclosure(&cotangent, work)?)?
    };
    let signed = if x.numer_is_negative() {
        value.neg()?
    } else {
        value
    };
    Ok(Some(signed.at(scale)?))
}

// ---------------------------------------------------------------------------
// Correct rounding
// ---------------------------------------------------------------------------

/// `N` for the value `units / 2^scale`: the integer nearest to `value · 10^28`, a half
/// away from zero.
fn round_to_places(units: &BigInt, scale: u64) -> Outcome<BigInt> {
    let scaled = units.try_abs()?.try_mul(&ten_to_places()?)?;
    let half = power_of_two(scale - 1)?;
    let magnitude = scaled.try_add(&half)?.try_shr(scale)?;
    if units.is_negative() {
        Ok(magnitude.try_neg()?)
    } else {
        Ok(magnitude)
    }
}

/// A result within [`MAX_RATIONAL_BITS`], else the bit-limit veto.
fn within_limit(value: RationalInteger) -> Outcome<RationalInteger> {
    if value.numer_magnitude_bits() > MAX_RATIONAL_BITS
        || value.denom_magnitude_bits() > MAX_RATIONAL_BITS
    {
        return Err(NumericFailure::MagnitudeLimit);
    }
    Ok(value)
}

fn from_places(rounded: BigInt) -> Outcome<RationalInteger> {
    within_limit(RationalInteger::try_new(rounded, ten_to_places()?)?)
}

/// The value correctly rounded to 28 places, from enclosures that shrink to it as the
/// scale grows. `enclose` may return `None` when it cannot enclose at that scale.
fn correctly_rounded(
    mut enclose: impl FnMut(u64) -> Outcome<Option<Ball>>,
) -> Outcome<RationalInteger> {
    let mut guard = FIRST_GUARD_BITS;
    loop {
        let scale = RESULT_BITS + guard;
        if let Some(ball) = enclose(scale)? {
            assert_eq!(ball.scale, scale, "BUG: enclosure at the wrong scale");
            let low = ball.mid.try_sub(&ball.rad)?;
            let high = ball.mid.try_add(&ball.rad)?;
            // Every value in the enclosure is at least 2^(limit + 1) in magnitude, so the
            // rounded numerator has more than the limit's bits.
            let nearest_to_zero = if low.is_positive() {
                Some(&low)
            } else if high.is_negative() {
                Some(&high)
            } else {
                None
            };
            if nearest_to_zero.is_some_and(|end| end.bits() > MAX_RATIONAL_BITS + 1 + scale) {
                return Err(NumericFailure::MagnitudeLimit);
            }
            let low = round_to_places(&low, scale)?;
            if low == round_to_places(&high, scale)? {
                return from_places(low);
            }
        }
        guard *= 2;
    }
}

// ---------------------------------------------------------------------------
// The functions
// ---------------------------------------------------------------------------

pub(crate) fn exp(x: &RationalInteger) -> Outcome<RationalInteger> {
    match exp_without_enclosure(x)? {
        Some(outcome) => outcome,
        None => correctly_rounded(|scale| exp_enclosure(x, scale).map(Some)),
    }
}

/// The outcome of `exp(x)` where it is decided by comparisons of `x` alone, before any
/// enclosure: `1` at `0`, the veto from [`EXP_VETO_FROM_HUNDREDTHS`] on, `0` up to
/// [`EXP_ZERO_UP_TO`]. `None` where only an enclosure decides.
fn exp_without_enclosure(x: &RationalInteger) -> Outcome<Option<Outcome<RationalInteger>>> {
    if x.numer_is_zero() {
        return Ok(Some(Ok(rational_one())));
    }
    if x.try_cmp(&rational_new(EXP_VETO_FROM_HUNDREDTHS, 100))? != Ordering::Less {
        return Ok(Some(Err(NumericFailure::MagnitudeLimit)));
    }
    if x.try_cmp(&rational_new(EXP_ZERO_UP_TO, 1))? != Ordering::Greater {
        return Ok(Some(Ok(rational_zero())));
    }
    Ok(None)
}

pub(crate) fn log(x: &RationalInteger) -> Outcome<RationalInteger> {
    if !x.numer_is_positive() {
        return Err(NumericFailure::Domain);
    }
    if *x == rational_one() {
        return Ok(rational_zero());
    }
    correctly_rounded(|scale| log_enclosure(x, scale).map(Some))
}

pub(crate) fn sin(x: &RationalInteger) -> Outcome<RationalInteger> {
    if x.numer_is_zero() {
        return Ok(rational_zero());
    }
    correctly_rounded(|scale| Ok(Some(sin_cos_enclosure(x, scale)?.0)))
}

pub(crate) fn cos(x: &RationalInteger) -> Outcome<RationalInteger> {
    if x.numer_is_zero() {
        return Ok(rational_one());
    }
    correctly_rounded(|scale| Ok(Some(sin_cos_enclosure(x, scale)?.1)))
}

pub(crate) fn tan(x: &RationalInteger) -> Outcome<RationalInteger> {
    if x.numer_is_zero() {
        return Ok(rational_zero());
    }
    correctly_rounded(|scale| {
        let (sin, cos) = sin_cos_enclosure(x, scale)?;
        sin.div(&cos)
    })
}

pub(crate) fn atan(x: &RationalInteger) -> Outcome<RationalInteger> {
    if x.numer_is_zero() {
        return Ok(rational_zero());
    }
    correctly_rounded(|scale| atan_enclosure(x, scale).map(Some))
}

fn within_unit_interval(x: &RationalInteger) -> Outcome<()> {
    if is_greater(&rational_abs(x)?, &rational_one())? {
        return Err(NumericFailure::Domain);
    }
    Ok(())
}

pub(crate) fn asin(x: &RationalInteger) -> Outcome<RationalInteger> {
    within_unit_interval(x)?;
    if x.numer_is_zero() {
        return Ok(rational_zero());
    }
    correctly_rounded(|scale| asin_enclosure(x, scale))
}

pub(crate) fn acos(x: &RationalInteger) -> Outcome<RationalInteger> {
    within_unit_interval(x)?;
    if *x == rational_one() {
        return Ok(rational_zero());
    }
    correctly_rounded(|scale| {
        let Some(angle) = asin_enclosure(x, scale)? else {
            return Ok(None);
        };
        Ok(Some(half_pi(scale)?.sub(&angle)?))
    })
}

/// `x ^ y` whose exact value is irrational: `y = p/q` is not an integer and `x` is not
/// zero (the exact path of `rational::try_rational_power` settles both).
pub(crate) fn power(
    base: &RationalInteger,
    exponent: &RationalInteger,
) -> Outcome<RationalInteger> {
    assert!(
        !exponent.is_integer() && !base.numer_is_zero(),
        "BUG: {base} ^ {exponent} is exact"
    );
    let numerator = exponent.to_big_numer();
    let degree = exponent.to_big_denom();
    let negative = if base.numer_is_negative() {
        if !degree.magnitude().is_odd() {
            return Err(NumericFailure::Domain);
        }
        numerator.magnitude().is_odd()
    } else {
        false
    };
    let magnitude = rational_abs(base)?;
    let result = match root_path_degree(&magnitude, &numerator, &degree) {
        Some(degree) => root_power(&magnitude, &numerator, degree)?,
        None => exp_log_power(&magnitude, exponent)?,
    };
    if negative {
        try_sub(&rational_zero(), &result)
    } else {
        Ok(result)
    }
}

/// The root degree `q` when `|p| · (b(n) + b(d)) + 94 · q` is at most
/// [`ROOT_PATH_MAX_BITS`], with `b(n)` and `b(d)` the bit lengths of the numerator and
/// the denominator of `x`, and `q` is at most [`ROOT_PATH_MAX_DEGREE`].
fn root_path_degree(x: &RationalInteger, numerator: &BigInt, degree: &BigInt) -> Option<u64> {
    let degree = u64::from(degree.to_u32()?);
    let exponent = u64::from(numerator.magnitude().to_u32()?);
    if degree > ROOT_PATH_MAX_DEGREE {
        return None;
    }
    let bits = exponent
        .checked_mul(x.numer_magnitude_bits() + x.denom_magnitude_bits())?
        .checked_add(RESULT_BITS * degree)?;
    (bits <= ROOT_PATH_MAX_BITS).then_some(degree)
}

/// `x^(p/q)` for `x > 0` by integer roots: `N` is `k` or `k + 1` for
/// `k = ⌊(x^p · 10^(28q))^(1/q)⌋`, `k + 1` when `(k + 1/2)^q <= x^p · 10^(28q)`.
fn root_power(x: &RationalInteger, numerator: &BigInt, degree: u64) -> Outcome<RationalInteger> {
    let (top, bottom) = if numerator.is_negative() {
        (x.to_big_denom(), x.to_big_numer())
    } else {
        (x.to_big_numer(), x.to_big_denom())
    };
    let exponent = numerator.magnitude();
    let degree_big = BigUint::try_from_u64(degree)?;
    let places = int(10).try_pow(&BigUint::try_from_u64(u64::from(RESULT_PLACES) * degree)?)?;
    let top = top.try_pow(exponent)?.try_mul(&places)?;
    let bottom = bottom.try_pow(exponent)?;
    let floor = top.try_div_trunc(&bottom)?.try_nth_root(&degree_big)?;
    let boundary = floor
        .try_shl(1)?
        .try_add(&BigInt::one())?
        .try_pow(&degree_big)?
        .try_mul(&bottom)?;
    let rounded = if boundary <= top.try_shl(degree)? {
        floor.try_add(&BigInt::one())?
    } else {
        floor
    };
    from_places(rounded)
}

/// `exp(y · log(x))` for `x > 0`.
fn exp_log_power(x: &RationalInteger, exponent: &RationalInteger) -> Outcome<RationalInteger> {
    let exponent_bits = exponent.numer_magnitude_bits();
    // `t = y · log(x)` to within about 2^-59. The second attempt is needed only for a
    // large `y`, and then the first one shows that `x` is within 2^-58 of 1, where the
    // series converges fast.
    let mut coarse = None;
    for extra in [0, exponent_bits] {
        let t = log_enclosure(x, 64 + extra)?
            .mul_rational(exponent)?
            .at(64)?;
        if t.mid.try_sub(&t.rad)?.try_mul(&int(100))?
            >= int(EXP_VETO_FROM_HUNDREDTHS).try_shl(64)?
        {
            return Err(NumericFailure::MagnitudeLimit);
        }
        if t.mid.try_add(&t.rad)? <= int(EXP_ZERO_UP_TO).try_shl(64)? {
            return Ok(rational_zero());
        }
        coarse = Some(t);
    }
    let coarse = coarse.expect("BUG: the loop runs at least once");
    // `exp(t) < 2^(3t/2)`: bits of the result above the binary point.
    let whole = coarse.mid.try_add(&coarse.rad)?.try_shr(64)?;
    let result_bits = if whole.is_positive() {
        u64::try_from(small(&whole)).expect("BUG: positive") * 3 / 2 + 2
    } else {
        0
    };
    let extra = result_bits + exponent_bits + 16;
    correctly_rounded(|scale| {
        let t = log_enclosure(x, scale + extra)?.mul_rational(exponent)?;
        exp_of_enclosure(&t, scale)
    })
}

/// `sqrt(x) = x ^ (1/2)`: exact when rational.
pub(crate) fn sqrt(x: &RationalInteger) -> Outcome<RationalInteger> {
    crate::rational::rational_operation_with_fallback(
        x,
        crate::rational::NumericOperation::Power,
        &rational_new(1, 2),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rational::{rational_operation_with_fallback, try_add, try_mul, NumericOperation};

    /// An exact decimal such as `-1.25` as a rational.
    fn decimal(text: &str) -> RationalInteger {
        let (whole, places) = text.split_once('.').unwrap_or((text, ""));
        let places_count = u64::try_from(places.len()).expect("places");
        let denominator = int(10)
            .try_pow(&BigUint::try_from_u64(places_count).expect("places"))
            .expect("power of ten");
        RationalInteger::try_new(
            format!("{whole}{places}").parse().expect("digits"),
            denominator,
        )
        .expect("decimal")
    }

    fn fraction(numerator: i64, denominator: i64) -> RationalInteger {
        rational_new(numerator, denominator)
    }

    fn integer(value: BigInt) -> RationalInteger {
        RationalInteger::try_new(value, BigInt::one()).expect("integer")
    }

    fn reciprocal(value: BigInt) -> RationalInteger {
        RationalInteger::try_new(BigInt::one(), value).expect("fraction")
    }

    fn two_to(exponent: u64) -> BigInt {
        power_of_two(exponent).expect("power of two")
    }

    fn ten_to(exponent: u32) -> BigInt {
        int(10)
            .try_pow(&BigUint::try_from_u32(exponent).expect("exponent"))
            .expect("power of ten")
    }

    fn pow(base: &RationalInteger, exponent: &RationalInteger) -> Outcome<RationalInteger> {
        rational_operation_with_fallback(base, NumericOperation::Power, exponent)
    }

    type Function = fn(&RationalInteger) -> Outcome<RationalInteger>;

    /// Reference values from an independent computation: Python's `decimal` module
    /// (correctly rounded `sqrt`, `exp` and `ln`; Taylor series with a 600 to 12,000
    /// digit `π` for the trigonometric functions), quantized to 28 places with
    /// `ROUND_HALF_UP`.
    #[test]
    fn golden_values_of_the_functions() {
        let ten_to_40 = integer(ten_to(40));
        let ten_to_30 = integer(ten_to(30));
        let cases: Vec<(&str, Function, RationalInteger, &str)> = vec![
            (
                "sqrt",
                sqrt,
                fraction(2, 1),
                "1.4142135623730950488016887242",
            ),
            (
                "sqrt",
                sqrt,
                fraction(1, 3),
                "0.5773502691896257645091487805",
            ),
            (
                "sqrt",
                sqrt,
                fraction(10, 1),
                "3.1622776601683793319988935444",
            ),
            (
                "sqrt",
                sqrt,
                try_add(&ten_to_40, &rational_one()).expect("exact"),
                "100000000000000000000.0000000000000000000050000000",
            ),
            ("exp", exp, fraction(1, 1), "2.7182818284590452353602874714"),
            (
                "exp",
                exp,
                fraction(-1, 1),
                "0.3678794411714423215955237702",
            ),
            (
                "exp",
                exp,
                fraction(1, 1000),
                "1.0010005001667083416680557540",
            ),
            (
                "exp",
                exp,
                fraction(-65, 1),
                "0.0000000000000000000000000001",
            ),
            ("exp", exp, fraction(-66, 1), "0"),
            ("exp", exp, fraction(-69, 1), "0"),
            (
                "exp",
                exp,
                fraction(100, 1),
                "26881171418161354484126255515800135873611118.7737419224151916086152802870",
            ),
            (
                "exp",
                exp,
                fraction(1000, 1),
                concat!(
                    "1970071114017046993888879352243323125316937985323845789952802991385063",
                    "8507824411934749780765630268899309638179875202269359829817305446128992",
                    "3262783660152825232320535169584566756192271567602788071422466826314006",
                    "8551685086534979416603160453678179380929052997285801328699458564702865",
                    "3437590045656435558915622042232026051882611228863835837224872472521450",
                    "6150418881937494100871264232248436315760560377439930623959705844189509",
                    "050047074217568.2267578083308102070668818912"
                ),
            ),
            ("log", log, fraction(2, 1), "0.6931471805599453094172321215"),
            (
                "log",
                log,
                fraction(10, 1),
                "2.3025850929940456840179914547",
            ),
            (
                "log",
                log,
                fraction(1, 3),
                "-1.0986122886681096913952452369",
            ),
            (
                "log",
                log,
                ten_to_40.clone(),
                "92.1034037197618273607196581874",
            ),
            (
                "log",
                log,
                reciprocal(two_to(1000)),
                "-693.1471805599453094172321214582",
            ),
            (
                "log",
                log,
                integer(two_to(32767)),
                "22712.3536654077279536744449238201",
            ),
            (
                "log",
                log,
                reciprocal(two_to(32767)),
                "-22712.3536654077279536744449238201",
            ),
            ("sin", sin, fraction(1, 1), "0.8414709848078965066525023216"),
            (
                "sin",
                sin,
                fraction(-1, 2),
                "-0.4794255386042030002732879352",
            ),
            (
                "sin",
                sin,
                fraction(355, 1),
                "-0.0000301443533594884492143303",
            ),
            (
                "sin",
                sin,
                ten_to_30.clone(),
                "-0.0901169019121380580303864290",
            ),
            (
                "sin",
                sin,
                integer(two_to(20000)),
                "0.9999911238315251443148474922",
            ),
            ("cos", cos, fraction(1, 1), "0.5403023058681397174009366074"),
            (
                "cos",
                cos,
                fraction(3, 1),
                "-0.9899924966004454572715727947",
            ),
            ("cos", cos, ten_to_30, "-0.9959311944053957023942485880"),
            (
                "cos",
                cos,
                RationalInteger::try_new(two_to(20000).try_mul(&int(3)).expect("exact"), int(7))
                    .expect("fraction"),
                "-0.9753281338482291863338267056",
            ),
            ("tan", tan, fraction(1, 1), "1.5574077246549022305069748075"),
            (
                "tan",
                tan,
                fraction(11, 7),
                "-1581.6660411069837079729290816982",
            ),
            (
                "atan",
                atan,
                fraction(1, 1),
                "0.7853981633974483096156608458",
            ),
            (
                "atan",
                atan,
                fraction(-1, 2),
                "-0.4636476090008061162142562315",
            ),
            (
                "atan",
                atan,
                fraction(3, 1),
                "1.2490457723982544258299170773",
            ),
            ("atan", atan, ten_to_40, "1.5707963267948966192313216916"),
            (
                "asin",
                asin,
                fraction(1, 2),
                "0.5235987755982988730771072305",
            ),
            (
                "asin",
                asin,
                fraction(-1, 1),
                "-1.5707963267948966192313216916",
            ),
            (
                "asin",
                asin,
                fraction(9, 10),
                "1.1197695149986341866866770558",
            ),
            (
                "acos",
                acos,
                fraction(0, 1),
                "1.5707963267948966192313216916",
            ),
            (
                "acos",
                acos,
                fraction(-1, 1),
                "3.1415926535897932384626433833",
            ),
            (
                "acos",
                acos,
                fraction(1, 3),
                "1.2309594173407746821349291782",
            ),
        ];
        for (name, function, operand, expected) in cases {
            assert_eq!(
                function(&operand),
                Ok(decimal(expected)),
                "{name}({operand})"
            );
        }
    }

    #[test]
    fn golden_values_of_powers() {
        let cases = [
            (
                fraction(2, 1),
                fraction(-1, 2),
                "0.7071067811865475244008443621",
            ),
            (
                fraction(104, 100),
                fraction(28, 365),
                "1.0030132429593083028624370706",
            ),
            (
                fraction(2, 1),
                fraction(1, 3),
                "1.2599210498948731647672106073",
            ),
            (
                fraction(2, 1),
                fraction(2, 3),
                "1.5874010519681994747517056393",
            ),
            (
                fraction(2, 1),
                fraction(1, 65),
                "1.0107208637713760264524664482",
            ),
            (
                fraction(3, 1),
                fraction(7, 100),
                "1.0799371664241661446317831882",
            ),
            (
                fraction(1, 7),
                fraction(-3, 128),
                "1.0466632732390327152207317939",
            ),
            // Negative bases with an odd root degree: the real root, signed by `p`.
            (
                fraction(-9, 1),
                fraction(1, 3),
                "-2.0800838230519041145300568244",
            ),
            (
                fraction(-2, 1),
                fraction(2, 3),
                "1.5874010519681994747517056393",
            ),
        ];
        for (base, exponent, expected) in cases {
            assert_eq!(
                pow(&base, &exponent),
                Ok(decimal(expected)),
                "{base} ^ {exponent}"
            );
        }
    }

    #[test]
    fn rational_values_are_exact() {
        let one = rational_one();
        let zero = rational_zero();
        assert_eq!(sqrt(&fraction(4, 1)), Ok(fraction(2, 1)));
        assert_eq!(sqrt(&fraction(1, 9)), Ok(fraction(1, 3)));
        assert_eq!(sqrt(&zero), Ok(zero.clone()));
        assert_eq!(pow(&fraction(-8, 1), &fraction(1, 3)), Ok(fraction(-2, 1)));
        assert_eq!(pow(&fraction(-8, 27), &fraction(2, 3)), Ok(fraction(4, 9)));
        assert_eq!(pow(&zero, &fraction(1, 2)), Ok(zero.clone()));
        assert_eq!(exp(&zero), Ok(one.clone()));
        assert_eq!(log(&one), Ok(zero.clone()));
        assert_eq!(sin(&zero), Ok(zero.clone()));
        assert_eq!(cos(&zero), Ok(one.clone()));
        assert_eq!(tan(&zero), Ok(zero.clone()));
        assert_eq!(asin(&zero), Ok(zero.clone()));
        assert_eq!(acos(&one), Ok(zero.clone()));
        assert_eq!(atan(&zero), Ok(zero));
    }

    #[test]
    fn operands_outside_the_domain_veto() {
        assert_eq!(sqrt(&fraction(-1, 1)), Err(NumericFailure::Domain));
        assert_eq!(log(&rational_zero()), Err(NumericFailure::Domain));
        assert_eq!(log(&fraction(-1, 1)), Err(NumericFailure::Domain));
        assert_eq!(asin(&fraction(2, 1)), Err(NumericFailure::Domain));
        assert_eq!(acos(&fraction(-3, 2)), Err(NumericFailure::Domain));
        assert_eq!(
            pow(&fraction(-2, 1), &fraction(1, 2)),
            Err(NumericFailure::Domain)
        );
        assert_eq!(
            pow(&fraction(-2, 1), &fraction(3, 4)),
            Err(NumericFailure::Domain)
        );
        assert_eq!(
            pow(&rational_zero(), &fraction(-1, 2)),
            Err(NumericFailure::DivisionByZero)
        );
    }

    /// `t = 1 + 5 · 10^-29` is the boundary between `1` and `1 + 10^-28`. A square
    /// root just above or below `t` rounds to the side it is on, and `t` itself goes
    /// away from zero.
    #[test]
    fn values_next_to_a_rounding_boundary_round_to_their_side() {
        let t = try_add(
            &rational_one(),
            &reciprocal(int(2).try_mul(&ten_to(28)).unwrap()),
        )
        .unwrap();
        let square = try_mul(&t, &t).unwrap();
        let nudge = reciprocal(ten_to(60));
        let above = try_add(&square, &nudge).unwrap();
        let below = try_sub(&square, &nudge).unwrap();
        let up = decimal("1.0000000000000000000000000001");
        let half = fraction(1, 2);
        assert_eq!(sqrt(&above), Ok(up.clone()));
        assert_eq!(sqrt(&below), Ok(rational_one()));
        assert_eq!(exp_log_power(&above, &half), Ok(up.clone()));
        assert_eq!(exp_log_power(&below, &half), Ok(rational_one()));
        let numerator = int(1);
        assert_eq!(root_power(&square, &numerator, 2), Ok(up.clone()));
        let cube = try_mul(&square, &t).unwrap();
        let negative_cube = try_sub(&rational_zero(), &try_add(&cube, &nudge).unwrap()).unwrap();
        assert_eq!(
            pow(&negative_cube, &fraction(1, 3)),
            Ok(try_sub(&rational_zero(), &up).unwrap()),
            "the rounding is symmetric in the sign"
        );
    }

    #[test]
    fn root_path_and_exp_log_path_agree() {
        for (base, exponent) in [
            (fraction(2, 1), fraction(1, 2)),
            (fraction(2, 1), fraction(-1, 2)),
            (fraction(3, 7), fraction(5, 3)),
            (fraction(1_000_003, 1_000), fraction(-7, 4)),
            (fraction(5, 1), fraction(13, 64)),
            (decimal("123456.789"), fraction(1, 5)),
        ] {
            let numerator = exponent.to_big_numer();
            let degree = root_path_degree(&base, &numerator, &exponent.to_big_denom())
                .expect("small enough for the root path");
            assert_eq!(
                root_power(&base, &numerator, degree),
                exp_log_power(&base, &exponent),
                "{base} ^ {exponent}"
            );
        }
    }

    /// The result's numerator may have at most 32,768 bits. For
    /// `x_j = 2^21743 · (2^40 + j)`, `x_j ^ (3/2)` reaches exactly that at
    /// `j = 1009785724375` and exceeds it at the next `j` (found with Python's exact
    /// integer square root).
    #[test]
    fn the_bit_limit_on_the_result_is_the_only_size_limit() {
        let x = |j: i64| {
            integer(
                two_to(40)
                    .try_add(&int(j))
                    .unwrap()
                    .try_mul(&two_to(21743))
                    .unwrap(),
            )
        };
        let at_limit = pow(&x(1_009_785_724_375), &fraction(3, 2)).expect("at the limit");
        assert_eq!(at_limit.numer_magnitude_bits(), MAX_RATIONAL_BITS);
        let rounded = at_limit
            .to_big_numer()
            .try_mul(&ten_to(28))
            .unwrap()
            .try_div_trunc(&at_limit.to_big_denom())
            .unwrap();
        assert_eq!(
            rounded.try_rem(&ten_to(40)).unwrap(),
            "1014002591225115707402917139731450773942".parse().unwrap()
        );
        assert_eq!(rounded.to_string().len(), 9865);
        assert_eq!(
            pow(&x(1_009_785_724_376), &fraction(3, 2)),
            Err(NumericFailure::MagnitudeLimit)
        );
        // Operands far beyond the range of a 96-bit decimal have values.
        let huge = integer(two_to(32767).try_mul(&int(3)).unwrap());
        let root = sqrt(&huge).expect("the root of a value has a value");
        let scaled = |value: &RationalInteger| {
            value
                .to_big_numer()
                .try_mul(&ten_to(28))
                .unwrap()
                .try_div_trunc(&value.to_big_denom())
                .unwrap()
        };
        let n = scaled(&root);
        let doubled_square = |value: &BigInt| value.try_mul(value).unwrap();
        let target = huge
            .to_big_numer()
            .try_mul(&ten_to(56))
            .unwrap()
            .try_mul(&int(4))
            .unwrap();
        assert!(doubled_square(&n.try_shl(1).unwrap().try_sub(&int(1)).unwrap()) <= target);
        assert!(doubled_square(&n.try_shl(1).unwrap().try_add(&int(1)).unwrap()) > target);
        assert_eq!(
            exp(&fraction(EXP_VETO_FROM_HUNDREDTHS, 100)),
            Err(NumericFailure::MagnitudeLimit)
        );
        assert_eq!(
            exp(&integer(two_to(32767))),
            Err(NumericFailure::MagnitudeLimit)
        );
        assert_eq!(
            exp(&integer(two_to(32767).try_neg().unwrap())),
            Ok(rational_zero())
        );
        assert_eq!(
            pow(&fraction(2, 1), &fraction(65_541, 2)),
            Err(NumericFailure::MagnitudeLimit)
        );
        assert_eq!(
            pow(&fraction(2, 1), &fraction(-1_011, 10)),
            Ok(rational_zero())
        );
    }

    #[test]
    fn huge_exponents_near_one_are_decided_without_overflow() {
        // `(1 + 2^-200) ^ (2^200 / 3)` is within `2^-200` of `e^(1/3)`, so both round to
        // the same 28 places.
        let base = try_add(&rational_one(), &reciprocal(two_to(200))).unwrap();
        let exponent = RationalInteger::try_new(two_to(200), int(3)).unwrap();
        assert_eq!(
            pow(&base, &exponent),
            Ok(decimal("1.3956124250860895286281253196"))
        );
        assert_eq!(
            exp(&fraction(1, 3)),
            Ok(decimal("1.3956124250860895286281253196"))
        );
    }

    #[test]
    fn exp_vetoes_from_the_quick_threshold_on_without_an_enclosure() {
        // `22713.05 > 32768 · ln 2`: decided before any enclosure is computed.
        let threshold = fraction(EXP_VETO_FROM_HUNDREDTHS, 100);
        assert!(threshold.try_cmp(&fraction(227_130_468, 10_000)) == Ok(Ordering::Greater));
        // `exp_without_enclosure` only compares `x` with constants: it decides the veto
        // from the threshold on, and leaves the operand just below it to an enclosure.
        for vetoed in [
            threshold.clone(),
            fraction(22_714, 1),
            integer(two_to(32767)),
        ] {
            assert_eq!(
                exp_without_enclosure(&vetoed),
                Ok(Some(Err(NumericFailure::MagnitudeLimit)))
            );
        }
        assert_eq!(
            exp_without_enclosure(&fraction(EXP_VETO_FROM_HUNDREDTHS - 1, 100)),
            Ok(None)
        );
        assert_eq!(exp(&threshold), Err(NumericFailure::MagnitudeLimit));
        assert_eq!(
            exp(&fraction(22_714, 1)),
            Err(NumericFailure::MagnitudeLimit)
        );
        // An enclosure of `exp(2^32767)` would need about `2^32767` bits: it returns at
        // once only because it is never computed.
        assert_eq!(
            exp(&integer(two_to(32767))),
            Err(NumericFailure::MagnitudeLimit)
        );
    }

    #[test]
    fn exp_has_a_value_at_22649_whose_numerator_is_reduced_within_the_limit() {
        let value = exp(&fraction(22_649, 1)).expect("exp(22649) has a value");
        assert_eq!(value.numer_magnitude_bits(), 32_766);
    }

    #[test]
    fn exp_vetoes_at_22650_below_the_quick_threshold() {
        assert_eq!(
            exp(&fraction(22_650, 1)),
            Err(NumericFailure::MagnitudeLimit)
        );
    }
}
