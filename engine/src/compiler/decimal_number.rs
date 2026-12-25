//! A number as it is written: a sign, decimal digits and the place of the point. It has the range
//! of the calculations, and keeps the digits for the formatter.
use crate::runtime::math::{
    naturals::{from_decimal, one},
    rationals::{self, compare, fits, ratio, Rational},
};
use std::{cmp::Ordering, fmt, str::FromStr};

/// A number below this many digits, on both sides of the point, is within 32,768 bits: a digit has
/// less than 3.5 bits.
const SURELY_WITHIN: usize = 9_000;
/// The most bits of a numerator and a denominator. `q` digits after the point, the last one not
/// zero, need a denominator of at least `2^q`, and `p` digits before it a numerator of `2^(3p - 3)`.
const MOST_BITS: usize = 32_768;

/// A decimal number of the length that it is written in.
#[derive(Clone)]
pub struct DecimalNumber {
    negative: bool,
    /// The digits without the zeros before the first other one: none for zero.
    digits: String,
    /// How many digits are after the point, which can be more than there are in `digits`.
    scale: usize,
}

/// Why a text is no [`DecimalNumber`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DecimalNumberError {
    /// The text is not a decimal number.
    Malformed,
    /// The numerator or the denominator has more than 32,768 bits.
    OutOfRange,
}

impl fmt::Display for DecimalNumberError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Malformed => "expected a decimal number",
            Self::OutOfRange => {
                "the number is outside the range of calculations (a numerator and a denominator of at most 32768 bits)"
            }
        })
    }
}

impl std::error::Error for DecimalNumberError {}

/// The power of ten after the `e` of a number. One that is too long for an `i64` is the largest.
fn power_of_ten(text: &str) -> Result<i64, DecimalNumberError> {
    let (negative, digits) = match text.as_bytes().first() {
        Some(b'-') => (true, &text[1..]),
        Some(b'+') => (false, &text[1..]),
        _ => (false, text),
    };
    if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(DecimalNumberError::Malformed);
    }
    let power = digits.parse::<i64>().unwrap_or(i64::MAX);
    Ok(if negative { -power } else { power })
}

impl FromStr for DecimalNumber {
    type Err = DecimalNumberError;

    /// An optional sign, digits with at most one point, and an optional power of ten (`1.5e6`).
    /// `_` can separate the digits.
    fn from_str(text: &str) -> Result<Self, Self::Err> {
        let (negative, unsigned) = match text.as_bytes().first() {
            Some(b'-') => (true, &text[1..]),
            Some(b'+') => (false, &text[1..]),
            _ => (false, text),
        };
        let (unsigned, power) = match unsigned.split_once(['e', 'E']) {
            Some((coefficient, power)) => (coefficient, power_of_ten(power)?),
            None => (unsigned, 0),
        };
        let mut digits = String::with_capacity(unsigned.len());
        let mut point = None;
        for character in unsigned.chars() {
            match character {
                '0'..='9' => digits.push(character),
                '_' if !digits.is_empty() => {}
                '.' if point.is_none() => point = Some(digits.len()),
                _ => return Err(DecimalNumberError::Malformed),
            }
        }
        if digits.is_empty() {
            return Err(DecimalNumberError::Malformed);
        }
        let scale = point.map_or(0, |whole| digits.len() - whole);
        let mut digits = digits.trim_start_matches('0').to_owned();
        if digits.is_empty() && power != 0 {
            return Ok(Self {
                negative,
                digits,
                scale: 0,
            });
        }
        // A power beyond this is outside the range with any digits that fit a source.
        if power.unsigned_abs() > u64::from(u32::MAX) {
            return Err(DecimalNumberError::OutOfRange);
        }
        let shift = usize::try_from(power.unsigned_abs()).expect("BUG: a u32 fits an index");
        let scale = if power < 0 {
            scale + shift
        } else if shift <= scale {
            scale - shift
        } else if shift - scale > MOST_BITS {
            return Err(DecimalNumberError::OutOfRange);
        } else {
            digits.push_str(&"0".repeat(shift - scale));
            0
        };
        let number = Self {
            negative,
            digits,
            scale,
        };
        if number.within() {
            Ok(number)
        } else {
            Err(DecimalNumberError::OutOfRange)
        }
    }
}

impl DecimalNumber {
    /// The number 1 with a number of decimals after the point: `None` outside the range.
    pub(crate) fn step(decimals: usize) -> Option<Self> {
        let step = Self {
            negative: false,
            digits: "1".into(),
            scale: decimals,
        };
        step.within().then_some(step)
    }

    pub fn is_zero(&self) -> bool {
        self.digits.is_empty()
    }

    /// Whether it is written with a minus sign, also before a zero.
    pub fn is_sign_negative(&self) -> bool {
        self.negative
    }

    /// The same number without the zeros at the end of its decimals.
    #[must_use]
    pub fn normalize(&self) -> Self {
        let (digits, scale) = self.shortest();
        Self {
            negative: self.negative && !self.is_zero(),
            digits: digits.to_owned(),
            scale,
        }
    }

    /// The number when it is whole and within `u32`.
    pub fn to_u32(&self) -> Option<u32> {
        let (digits, scale) = self.shortest();
        if digits.is_empty() {
            return Some(0);
        }
        if scale != 0 || self.negative {
            return None;
        }
        digits.parse().ok()
    }

    pub(crate) fn rational(&self) -> Rational {
        let (digits, scale) = self.shortest();
        if digits.is_empty() {
            return rationals::zero();
        }
        // A whole number of machine size needs no division by a common factor.
        if let (0, Ok(whole)) = (scale, digits.parse::<i64>()) {
            return rationals::from_i64(if self.negative { -whole } else { whole });
        }
        let natural = |text: &str| {
            let values: Vec<u8> = text.bytes().map(|byte| byte - b'0').collect();
            from_decimal(&values)
        };
        let denominator = if scale == 0 {
            one()
        } else {
            natural(&format!("1{}", "0".repeat(scale)))
        };
        ratio(self.negative, natural(digits), denominator)
    }

    /// The digits and the place of the point without the zeros at the end of the decimals.
    fn shortest(&self) -> (&str, usize) {
        if self.digits.is_empty() {
            return ("", 0);
        }
        let zeros = self.digits.len() - self.digits.trim_end_matches('0').len();
        let dropped = zeros.min(self.scale);
        (
            &self.digits[..self.digits.len() - dropped],
            self.scale - dropped,
        )
    }

    /// Whether the calculations take the number.
    fn within(&self) -> bool {
        let (digits, scale) = self.shortest();
        if digits.len() <= SURELY_WITHIN && scale <= SURELY_WITHIN {
            return true;
        }
        if scale > MOST_BITS || digits.len().saturating_sub(scale) > MOST_BITS {
            return false;
        }
        fits(&self.rational())
    }

    /// The digits before and after the point.
    fn split(&self) -> (String, String) {
        let digits = format!("{:0>width$}", self.digits, width = self.scale + 1);
        let (whole, fraction) = digits.split_at(digits.len() - self.scale);
        (whole.to_owned(), fraction.to_owned())
    }

    /// The digits in source: without decimals when they are all zero.
    pub(crate) fn source_digits(&self) -> String {
        let (whole, fraction) = self.split();
        let sign = if self.negative { "-" } else { "" };
        if fraction.bytes().all(|digit| digit == b'0') {
            format!("{sign}{whole}")
        } else {
            format!("{sign}{whole}.{fraction}")
        }
    }
}

impl fmt::Display for DecimalNumber {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (whole, fraction) = self.split();
        if self.negative {
            f.write_str("-")?;
        }
        f.write_str(&whole)?;
        if !fraction.is_empty() {
            write!(f, ".{fraction}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for DecimalNumber {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl serde::Serialize for DecimalNumber {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

impl PartialEq for DecimalNumber {
    fn eq(&self, other: &Self) -> bool {
        self.shortest() == other.shortest() && (self.negative == other.negative || self.is_zero())
    }
}

impl Eq for DecimalNumber {}

impl std::hash::Hash for DecimalNumber {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.shortest().hash(state);
        (self.negative && !self.is_zero()).hash(state);
    }
}

impl Ord for DecimalNumber {
    fn cmp(&self, other: &Self) -> Ordering {
        use crate::runtime::math::orders::Order;
        match compare(&self.rational(), &other.rational()) {
            Order::Less => Ordering::Less,
            Order::Equal => Ordering::Equal,
            Order::Greater => Ordering::Greater,
        }
    }
}

impl PartialOrd for DecimalNumber {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl std::ops::Neg for DecimalNumber {
    type Output = Self;

    fn neg(self) -> Self {
        Self {
            negative: !self.negative,
            ..self
        }
    }
}

macro_rules! from_integers {
    ($($integer:ty),*) => {$(
        impl From<$integer> for DecimalNumber {
            fn from(value: $integer) -> Self {
                value
                    .to_string()
                    .parse()
                    .expect("BUG: an integer is a decimal number within the range")
            }
        }
    )*};
}
from_integers!(i32, i64, u32, u64);

impl From<rust_decimal::Decimal> for DecimalNumber {
    fn from(value: rust_decimal::Decimal) -> Self {
        value
            .to_string()
            .parse()
            .expect("BUG: a Decimal is a decimal number within the range")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn number(text: &str) -> DecimalNumber {
        text.parse().expect("decimal number")
    }

    /// `2^exponent` in decimal digits.
    fn power_of_two(exponent: usize) -> String {
        let mut digits = vec![1u8];
        for _ in 0..exponent {
            let mut carry = 0;
            for digit in &mut digits {
                let doubled = *digit * 2 + carry;
                *digit = doubled % 10;
                carry = doubled / 10;
            }
            if carry > 0 {
                digits.push(carry);
            }
        }
        digits
            .iter()
            .rev()
            .map(|digit| char::from(b'0' + digit))
            .collect()
    }

    #[test]
    fn keeps_the_digits_that_are_written() {
        for text in [
            "0", "0.00", "42.50", "-0.001", "007", "1_000.5", "+3", "-0", "100.00",
        ] {
            let plain = text.replace('_', "");
            let expected = match plain.trim_start_matches('+') {
                "007" => "7",
                other => other,
            };
            assert_eq!(number(text).to_string(), expected, "{text}");
        }
        assert_eq!(number("42.50").normalize().to_string(), "42.5");
        assert_eq!(number("100").normalize().to_string(), "100");
        assert_eq!(number("100.00").source_digits(), "100");
        assert_eq!(number(".5").to_string(), "0.5");
        assert_eq!(number("42.50").source_digits(), "42.50");
    }

    #[test]
    fn reads_a_power_of_ten() {
        for (text, expected) in [
            ("1.23e10", "12300000000"),
            ("5e-3", "0.005"),
            ("1.5E+1", "15"),
            ("12.50e1", "125.0"),
            ("0e99999999999999999999", "0"),
        ] {
            assert_eq!(number(text).to_string(), expected, "{text}");
        }
        for text in [
            "1e9865",
            "1e-9865",
            "1e99999999999999999999",
            "1e-4294967296",
        ] {
            assert_eq!(
                text.parse::<DecimalNumber>(),
                Err(DecimalNumberError::OutOfRange),
                "{text}"
            );
        }
        assert!("1e9864".parse::<DecimalNumber>().is_ok());
        assert!("1e-9864".parse::<DecimalNumber>().is_ok());
    }

    #[test]
    fn rejects_what_is_no_decimal_number() {
        for text in [
            "", "-", ".", "e5", "1e", "1e+", "1e1.5", "1e5e5", "1.2.3", "a", "_1", "é", "--1", " 1",
        ] {
            assert_eq!(
                text.parse::<DecimalNumber>(),
                Err(DecimalNumberError::Malformed),
                "{text}"
            );
        }
    }

    #[test]
    fn equal_numbers_are_equal_however_they_are_written() {
        assert_eq!(number("1.50"), number("1.5"));
        assert_eq!(number("-0"), number("0.0"));
        assert_ne!(number("-1"), number("1"));
        assert!(number("-2") < number("-1.5"));
        assert!(number("10") > number("9.99"));
        assert_eq!(number("12.0").to_u32(), Some(12));
        assert_eq!(number("12.5").to_u32(), None);
        assert_eq!(number("-1").to_u32(), None);
    }

    #[test]
    fn numerators_have_at_most_32768_bits() {
        let above = power_of_two(32_768);
        let mut most = above.clone();
        let last = most.pop().expect("digits");
        most.push(char::from(last as u8 - 1));
        assert_eq!(number(&most).to_string(), most);
        assert_eq!(
            above.parse::<DecimalNumber>(),
            Err(DecimalNumberError::OutOfRange)
        );
        assert_eq!(
            "9".repeat(1_000_000).parse::<DecimalNumber>(),
            Err(DecimalNumberError::OutOfRange)
        );
    }

    #[test]
    fn denominators_have_at_most_32768_bits() {
        // 0.00...5 with q decimals is 1 / (2^q * 5^(q - 1)): the denominator has 3.32 bits for each.
        let small = |decimals: usize| format!("0.{}5", "0".repeat(decimals - 1));
        let most = (9_000..10_000)
            .take_while(|&decimals| {
                let bits = decimals as f64 + (decimals - 1) as f64 * 5f64.log2();
                (bits.floor() as usize) < MOST_BITS
            })
            .last()
            .expect("a length within the range");
        assert!(small(most).parse::<DecimalNumber>().is_ok());
        assert_eq!(
            small(most + 1).parse::<DecimalNumber>(),
            Err(DecimalNumberError::OutOfRange)
        );
        // Zeros at the end are no part of the number.
        assert_eq!(number(&format!("0.5{}", "0".repeat(50_000))), number("0.5"));
    }

    #[test]
    fn whole_numbers_around_the_machine_limit_have_the_reduced_fraction() {
        for text in [
            "1",
            "-1",
            "1200",
            "-7.0",
            "9223372036854775807",
            "-9223372036854775807",
            "9223372036854775808",
            "-9223372036854775808",
        ] {
            let digits: Vec<u8> = text
                .trim_start_matches('-')
                .trim_end_matches(".0")
                .bytes()
                .map(|byte| byte - b'0')
                .collect();
            let reduced = ratio(text.starts_with('-'), from_decimal(&digits), one());
            assert!(
                rationals::same(&number(text).rational(), &reduced),
                "{text}"
            );
        }
    }
}
