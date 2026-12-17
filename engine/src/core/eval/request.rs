//! The request of an evaluation: values in a table of nodes, and the entries, a
//! key (the id of a path of the heap) with a value (an id of this table).
//!
//! A value holds the ids of earlier values only. The keys of the entries are interned in the heap
//! of the evaluation, so a lookup of a key is by the id of its path. When two entries have one key
//! the first is the value of the key (the Lean request is a function of keys). Path ids are small
//! and dense, so the first entry of a key is found in a table indexed by the key.

use crate::eval::storage::{self, Stop, Storage};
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

/// The request: its values, its entries (a path id and a value id), and the first entry of each
/// key: `first[key]` is the index of the first entry of the key plus one, or 0 (or no slot) when
/// no entry has the key.
pub struct Request {
    pub values: Vec<ReqVal>,
    pub entries: Vec<(usize, usize)>,
    pub first: Vec<usize>,
}

impl Request {
    /// The request that supplies nothing.
    pub fn new() -> Request {
        Request {
            values: Vec::new(),
            entries: Vec::new(),
            first: Vec::new(),
        }
    }

    /// Add a value, whose parts are ids of this table; its id.
    pub fn add(&mut self, value: ReqVal) -> usize {
        self.values.push(value);
        self.values.len() - 1
    }

    /// Supply the value of a key: the id of its path, and the id of a value.
    pub fn supply(&mut self, key: usize, value: usize) {
        while self.first.len() <= key {
            self.first.push(0);
        }
        if self.first[key] == 0 {
            self.first[key] = self.entries.len() + 1;
        }
        self.entries.push((key, value));
    }

    /// Reserve both tables before changing either the first entry or the entry list.
    pub fn try_supply<M: Storage>(
        &mut self,
        host: &mut M,
        key: usize,
        value: usize,
    ) -> Result<(), Stop> {
        let index = self.entries.len();
        storage::reserve_index(host, &mut self.entries, index)?;
        storage::reserve_index(host, &mut self.first, key)?;
        self.supply(key, value);
        Ok(())
    }

    /// The index of the first entry of a key.
    pub fn first_entry(&self, key: usize) -> Option<usize> {
        if key < self.first.len() && self.first[key] != 0 {
            Some(self.first[key] - 1)
        } else {
            None
        }
    }

    /// The id of the value that the request gives a key: Lean `c.req k`.
    pub fn lookup(&self, key: usize) -> Option<usize> {
        match self.first_entry(key) {
            Some(i) => {
                let value = self.entries[i].1;
                Some(value)
            }
            None => None,
        }
    }
}

impl Default for Request {
    fn default() -> Request {
        Request::new()
    }
}
