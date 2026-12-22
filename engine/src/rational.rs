//! Public conveniences for the same exact numbers used by Core.
use crate::math::{naturals as n, rationals as q};
use crate::Rational;
use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RationalError {
    Malformed,
    ZeroDenominator,
    OutOfRange,
}

impl fmt::Display for RationalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Malformed => "expected a decimal or an integer fraction",
            Self::ZeroDenominator => "a fraction requires a nonzero denominator",
            Self::OutOfRange => "the numerator or denominator exceeds 32768 bits",
        })
    }
}

impl std::error::Error for RationalError {}

impl Rational {
    /// Construct a reduced fraction. For larger terms parse an integer fraction.
    pub fn fraction(numerator: i64, denominator: u64) -> Result<Self, RationalError> {
        if denominator == 0 {
            return Err(RationalError::ZeroDenominator);
        }
        Ok(q::ratio(
            numerator < 0,
            n::from_u64(numerator.unsigned_abs()),
            n::from_u64(denominator),
        ))
    }

    pub fn is_negative(&self) -> bool {
        q::is_negative(self)
    }

    /// The unsigned numerator in lowest terms.
    pub fn numerator(&self) -> n::Natural {
        match self {
            Self::Small(x) => n::from_u128(x.numerator.unsigned_abs()),
            Self::Large(x) => x.numerator.clone(),
        }
    }

    pub fn denominator(&self) -> n::Natural {
        match self {
            Self::Small(x) => n::from_u128(x.denominator as u128),
            Self::Large(x) => x.denominator.clone(),
        }
    }
}

impl From<i64> for Rational {
    fn from(value: i64) -> Self {
        q::from_i64(value)
    }
}
impl From<i32> for Rational {
    fn from(value: i32) -> Self {
        i64::from(value).into()
    }
}
impl From<u32> for Rational {
    fn from(value: u32) -> Self {
        i64::from(value).into()
    }
}
impl From<u64> for Rational {
    fn from(value: u64) -> Self {
        q::whole(false, n::from_u64(value))
    }
}

impl PartialEq for Rational {
    fn eq(&self, other: &Self) -> bool {
        q::same(self, other)
    }
}
impl Eq for Rational {}
impl fmt::Debug for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Rational")
            .field("negative", &self.is_negative())
            .field("numerator", &self.numerator().limbs)
            .field("denominator", &self.denominator().limbs)
            .finish()
    }
}

#[cfg(feature = "compiler")]
impl From<crate::DecimalNumber> for Rational {
    fn from(value: crate::DecimalNumber) -> Self {
        value.rational()
    }
}

#[cfg(feature = "compiler")]
impl From<rust_decimal::Decimal> for Rational {
    fn from(value: rust_decimal::Decimal) -> Self {
        crate::DecimalNumber::from(value).into()
    }
}

#[cfg(feature = "compiler")]
impl std::str::FromStr for Rational {
    type Err = RationalError;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        use crate::{DecimalNumber, DecimalNumberError};
        let decimal = |s: &str| {
            s.parse::<DecimalNumber>()
                .map(Rational::from)
                .map_err(|e| match e {
                    DecimalNumberError::Malformed => RationalError::Malformed,
                    DecimalNumberError::OutOfRange => RationalError::OutOfRange,
                })
        };
        let Some((num, den)) = text.split_once('/') else {
            return decimal(text);
        };
        let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
        if !digits(num.strip_prefix(['+', '-']).unwrap_or(num)) || !digits(den) {
            return Err(RationalError::Malformed);
        }
        let denominator = decimal(den)?;
        if q::is_zero(&denominator) {
            return Err(RationalError::ZeroDenominator);
        }
        match q::divide(&decimal(num)?, &denominator) {
            q::Exact::Value(value) => Ok(value),
            q::Exact::TooLarge => Err(RationalError::OutOfRange),
        }
    }
}
