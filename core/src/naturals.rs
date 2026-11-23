//! Natural numbers (`CORE.md` 3.1).

/// A natural number: limbs of 32 bits, the least first, the last not zero.
#[derive(Clone)]
pub struct Natural {
    pub limbs: Vec<u32>,
}
