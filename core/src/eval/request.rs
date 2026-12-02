//! The request of an evaluation: values in a table of nodes, and the entries, a
//! key (the id of a path of the heap) with a value (an id of this table).
//!
//! A value holds the ids of earlier values only. The keys of the entries are interned in the heap
//! of the evaluation, so a lookup of a key is by the id of its path. When two entries have one key
//! the first is the value of the key (the Lean request is a function of keys).

use crate::math::naturals;
use crate::math::rationals::{self, Rational};

/// The units of the ratio.
#[derive(Clone, Copy)]
pub enum RatioUnit {
    Percent,
    Permille,
}

/// The size of a unit of the ratio: Lean `RatioUnit.size`.
pub fn ratio_unit_size(u: RatioUnit) -> Rational {
    match u {
        RatioUnit::Percent => rationals::ratio(false, naturals::one(), naturals::small(100)),
        RatioUnit::Permille => rationals::ratio(false, naturals::one(), naturals::small(1000)),
    }
}

/// A unit that an amount names in full: the path of an instance (the id of a path of the heap), a
/// measure, a unit and an exponent.
pub struct ReqFactor {
    pub path: usize,
    pub measure: usize,
    pub unit: usize,
    pub exponent: i64,
}

/// A request value (Lean `ReqVal`).
pub enum ReqVal {
    Bool(bool),
    Num(Rational),
    /// The code points of a text.
    Text(Vec<u32>),
    Amount(Rational, Vec<ReqFactor>),
    Ratio(Rational, RatioUnit),
    /// The ids of the two ends.
    Range(usize, usize),
    /// The ids of the items.
    List(Vec<usize>),
    Rows(usize),
}

/// The request: its values and its entries (a path id and a value id).
pub struct Request {
    pub values: Vec<ReqVal>,
    pub entries: Vec<(usize, usize)>,
}

impl Request {
    /// The request that supplies nothing.
    pub fn new() -> Request {
        Request {
            values: Vec::new(),
            entries: Vec::new(),
        }
    }

    /// Add a value, whose parts are ids of this table; its id.
    pub fn add(&mut self, value: ReqVal) -> usize {
        self.values.push(value);
        self.values.len() - 1
    }

    /// Supply the value of a key: the id of its path, and the id of a value.
    pub fn supply(&mut self, key: usize, value: usize) {
        self.entries.push((key, value));
    }

    /// The id of the value that the request gives a key: Lean `c.req k`.
    pub fn lookup(&self, key: usize) -> Option<usize> {
        let mut found = None;
        let mut i = 0;
        while found.is_none() && i < self.entries.len() {
            if self.entries[i].0 == key {
                found = Some(self.entries[i].1);
            }
            i += 1;
        }
        found
    }
}

impl Default for Request {
    fn default() -> Request {
        Request::new()
    }
}
