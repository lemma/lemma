//! Numbers, and the vector helpers of the crate. It knows nothing of Lemma.

/// Stop a bounded calculation when an intermediate cannot be represented.
macro_rules! available {
    ($value:expr) => {
        match $value {
            Some(value) => value,
            None => return None,
        }
    };
}

pub(crate) mod approximate;
pub mod biquadratic;
pub(crate) mod enclosures;
pub mod naturals;
pub(crate) mod orders;
pub mod quadratic;
pub(crate) mod radical_order;
pub mod rationals;
pub(crate) mod roots;
pub(crate) mod vectors;
pub(crate) mod wide;
