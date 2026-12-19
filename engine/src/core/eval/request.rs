//! The request of an evaluation: values in a table of nodes, and the entries, a
//! key (the id of a path of the heap) with a value (an id of this table).
//!
//! A value holds the ids of earlier values only. The keys of the entries are interned in the heap
//! of the evaluation, so a lookup of a key is by the id of its path. When two entries have one key
//! the first is the value of the key (the Lean request is a function of keys). Path ids are small
//! and dense, so the first entry of a key is found in a table indexed by the key.

use crate::eval::stacks::IdStack;
use crate::eval::storage::{self, Stop, Storage};
use crate::math::naturals;
use crate::math::rationals::{self, Rational};

/// The items of a list pushed on the stack of a walk, while the stack has room.
fn push_items(work: &mut IdStack, items: &[usize]) -> Result<(), Stop> {
    let mut i = 0;
    while i < items.len() {
        storage::room(work.len())?;
        work.push(items[i]);
        i += 1;
    }
    Ok(())
}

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

    /// Whether one step can read each value. A step adds at most eight cells for each row, item and
    /// unit of the value it reads, and sixteen for each number.
    pub fn step_room(&self) -> Result<(), Stop> {
        let mut i = 0;
        while i < self.values.len() {
            self.value_room(&self.values[i])?;
            i += 1;
        }
        Ok(())
    }

    /// Whether one step can read a value and the values inside it (`value_room` of each one). A
    /// value with no value inside it needs no walk.
    pub fn tree_room(&self, value: usize) -> Result<(), Stop> {
        match &self.values[value] {
            ReqVal::Range(_, _) | ReqVal::List(_) => self.nested_room(value),
            single => self.value_room(single),
        }
    }

    /// `tree_room` of a value with values inside it: a walk with a stack, which holds no more
    /// values than the value has.
    fn nested_room(&self, value: usize) -> Result<(), Stop> {
        let mut work = IdStack::new();
        work.push(value);
        while !work.is_empty() {
            let v = work.pop();
            self.value_room(&self.values[v])?;
            match &self.values[v] {
                ReqVal::Range(a, b) => {
                    storage::room(work.len())?;
                    work.push(*a);
                    work.push(*b);
                }
                ReqVal::List(items) => push_items(&mut work, items)?,
                _ => {}
            }
        }
        Ok(())
    }

    fn value_room(&self, value: &ReqVal) -> Result<(), Stop> {
        match value {
            ReqVal::Rows(n) => storage::step_room(*n),
            ReqVal::List(items) => self.items_room(items),
            ReqVal::Amount(_, fs) => storage::step_room(fs.len()),
            _ => Ok(()),
        }
    }

    fn items_room(&self, items: &[usize]) -> Result<(), Stop> {
        storage::step_room(items.len())?;
        let mut units = 0;
        let mut i = 0;
        while i < items.len() {
            units += self.item_units(items[i])?;
            storage::step_room(units)?;
            i += 1;
        }
        Ok(())
    }

    /// The number of units that an item of a list names.
    fn item_units(&self, item: usize) -> Result<usize, Stop> {
        match &self.values[item] {
            ReqVal::Range(a, b) => Ok(self.amount_units(*a)? + self.amount_units(*b)?),
            _ => self.amount_units(item),
        }
    }

    /// The number of units that a value names when it is an amount.
    fn amount_units(&self, value: usize) -> Result<usize, Stop> {
        match &self.values[value] {
            ReqVal::Amount(_, fs) => {
                storage::step_room(fs.len())?;
                Ok(fs.len())
            }
            _ => Ok(0),
        }
    }

    /// The amounts of a value that can be read: itself, or an end of a range, or an item of a list or
    /// an end of an item, in order.
    pub fn amounts(&self, value: usize) -> Vec<usize> {
        let mut found = Vec::new();
        match &self.values[value] {
            ReqVal::List(items) => {
                let mut i = 0;
                while i < items.len() {
                    self.amounts_of_item(items[i], &mut found);
                    i += 1;
                }
            }
            _ => self.amounts_of_item(value, &mut found),
        }
        found
    }

    /// The amounts of a value that is no list.
    fn amounts_of_item(&self, value: usize, found: &mut Vec<usize>) {
        match &self.values[value] {
            ReqVal::Amount(_, _) => found.push(value),
            ReqVal::Range(a, b) => {
                if matches!(self.values[*a], ReqVal::Amount(_, _)) {
                    found.push(*a);
                }
                if matches!(self.values[*b], ReqVal::Amount(_, _)) {
                    found.push(*b);
                }
            }
            _ => {}
        }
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
