//! Rational numbers (`CORE.md` 3.1).

use crate::naturals::Natural;

/// A rational number in lowest terms.
#[derive(Clone)]
pub struct Rational {
    pub negative: bool,
    pub numerator: Natural,
    pub denominator: Natural,
}

/// The number is in lowest terms and within the limit of exact arithmetic (8.2).
pub fn is_exact(q: &Rational) -> bool {
    todo!()
}
