//! The request of an evaluation: values in a table of nodes, and the entries, a
//! key (the id of a path of the heap) with a value (an id of this table).
//!
//! A value holds the ids of earlier values only. The keys of the entries are interned in the heap
//! of the evaluation, so a lookup of a key is by the id of its path. When two entries have one key
//! the first is the value of the key (the Lean request is a function of keys). Path ids are small
//! and dense, so the first entry of a key is found in a table indexed by the key.

use crate::eval::context::{DirectSearch, SearchBuffer};
use crate::eval::heap::{Heap, Seg};
use crate::eval::stacks::IdStack;
use crate::eval::storage::{self, Stop, Storage};
use crate::math::rationals::{Rational, Small};
use crate::plan::occurrences::Direct;
use crate::plan::typing::Slot;

/// Labels and application names have the same representation on both targets.
pub fn named(n: usize) -> bool {
    (n as u64) < 4_294_967_296
}

fn valid_suffix(parts: &[Seg]) -> bool {
    let mut i = 0;
    while i < parts.len() {
        let valid = match &parts[i] {
            Seg::Application(n) | Seg::Label(n) => named(*n),
            Seg::Position(_) => true,
        };
        if !valid {
            return false;
        }
        i += 1;
    }
    true
}

fn try_suffix<M: Storage>(
    heap: &mut Heap,
    parent: usize,
    parts: &[Seg],
    host: &mut M,
) -> Result<usize, Stop> {
    let mut path = parent;
    let mut i = 0;
    loop {
        if i >= parts.len() {
            return Ok(path);
        }
        path = heap.try_path_push(path, parts[i], host)?;
        i += 1;
    }
}

fn path_parent(prefixes: &[Option<usize>], ids: &[usize], i: usize) -> Option<usize> {
    if i >= prefixes.len() {
        return Some(0);
    }
    match &prefixes[i] {
        Some(p) => {
            if *p >= i {
                None
            } else {
                Some(ids[*p])
            }
        }
        None => Some(0),
    }
}

/// Resolve each input path from the root or an earlier path. Report the
/// first invalid path before interning any part of its suffix.
pub fn try_paths<M: Storage>(
    heap: &mut Heap,
    parts: &[Vec<Seg>],
    prefixes: &[Option<usize>],
    ids: &mut [usize],
    host: &mut M,
) -> Result<Option<usize>, Stop> {
    if ids.len() != parts.len() {
        panic!("BUG: each input path has one output slot");
    }
    if prefixes.len() > parts.len() {
        return Ok(Some(parts.len()));
    }
    let mut i = 0;
    loop {
        if i >= parts.len() {
            return Ok(None);
        }
        let parent = match path_parent(prefixes, ids, i) {
            Some(id) => id,
            None => return Ok(Some(i)),
        };
        if !valid_suffix(&parts[i]) {
            return Ok(Some(i));
        }
        let path = try_suffix(heap, parent, &parts[i], host)?;
        ids[i] = path;
        i += 1;
    }
}

/// The offending index in a binding, before translating it to a heap id.
pub enum BindingError {
    Path(usize),
    Duplicate(usize),
    Value(usize),
}

/// The items of a list pushed on the stack of a walk, while the stack has room.
fn push_items<M: SearchBuffer>(
    work: &mut IdStack,
    items: &[usize],
    host: &mut M,
) -> Result<(), Stop> {
    let mut i = 0;
    while i < items.len() {
        storage::room(work.len())?;
        host.push(work, items[i])?;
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
    let denominator = match u {
        RatioUnit::Percent => 100,
        RatioUnit::Permille => 1000,
    };
    Rational::Small(Small {
        numerator: 1,
        denominator,
    })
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

    /// Resolve keys before checking for duplicates. A repeated key can
    /// be spelled with two different prefixes.
    pub fn try_bindings<M: Storage>(
        &mut self,
        paths: &[usize],
        bindings: &[(usize, usize)],
        host: &mut M,
    ) -> Result<Option<BindingError>, Stop> {
        let mut i = 0;
        loop {
            if i >= bindings.len() {
                return Ok(None);
            }
            let (path, value) = bindings[i];
            if path >= paths.len() {
                return Ok(Some(BindingError::Path(path)));
            }
            let key = paths[path];
            if self.first_entry(key).is_some() {
                return Ok(Some(BindingError::Duplicate(path)));
            }
            if value >= self.values.len() {
                return Ok(Some(BindingError::Value(value)));
            }
            self.try_supply(host, key, value)?;
            i += 1;
        }
    }

    /// Whether one step can read a value and the values inside it (`value_room` of each one). A step
    /// adds at most eight cells for each row, item and unit of the value it reads, and sixteen for
    /// each number. A value with no value inside it needs no walk.
    pub fn tree_room(&self, value: usize) -> Result<(), Stop> {
        self.try_tree_room(value, &mut DirectSearch)
    }

    pub(super) fn try_tree_room<M: SearchBuffer>(
        &self,
        value: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        match &self.values[value] {
            ReqVal::Range(_, _) | ReqVal::List(_) => self.nested_room(value, host),
            single => self.value_room(single),
        }
    }

    /// `tree_room` of a value with values inside it: a walk with a stack, which holds no more
    /// values than the value has.
    fn nested_room<M: SearchBuffer>(&self, value: usize, host: &mut M) -> Result<(), Stop> {
        let mut work = IdStack::new();
        host.push(&mut work, value)?;
        self.walk_values(work, host)
    }

    fn walk_values<M: SearchBuffer>(&self, mut work: IdStack, host: &mut M) -> Result<(), Stop> {
        while !work.is_empty() {
            let v = work.pop();
            self.value_room(&self.values[v])?;
            match &self.values[v] {
                ReqVal::Range(a, b) => {
                    storage::room(work.len())?;
                    host.push(&mut work, *a)?;
                    host.push(&mut work, *b)?;
                }
                ReqVal::List(items) => push_items(&mut work, items, host)?,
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
        match self.try_amounts(value, &mut Direct) {
            Ok(found) => found,
            Err(_) => panic!("BUG: direct storage cannot refuse an amount ID"),
        }
    }

    pub(super) fn try_amounts<M: Slot<usize>>(
        &self,
        value: usize,
        host: &mut M,
    ) -> Result<Vec<usize>, Stop> {
        let mut found = Vec::new();
        match &self.values[value] {
            ReqVal::List(items) => self.scan_items(items, &mut found, host)?,
            _ => self.amounts_of_item(value, &mut found, host)?,
        }
        Ok(found)
    }

    fn scan_items<M: Slot<usize>>(
        &self,
        items: &[usize],
        found: &mut Vec<usize>,
        host: &mut M,
    ) -> Result<(), Stop> {
        let mut i = 0;
        while i < items.len() {
            self.amounts_of_item(items[i], found, host)?;
            i += 1;
        }
        Ok(())
    }

    fn amounts_of_item<M: Slot<usize>>(
        &self,
        value: usize,
        found: &mut Vec<usize>,
        host: &mut M,
    ) -> Result<(), Stop> {
        match &self.values[value] {
            ReqVal::Range(a, b) => {
                self.record_amount(*a, found, host)?;
                self.record_amount(*b, found, host)
            }
            ReqVal::Amount(_, _) => host.store(found, value),
            _ => Ok(()),
        }
    }

    fn record_amount<M: Slot<usize>>(
        &self,
        value: usize,
        found: &mut Vec<usize>,
        host: &mut M,
    ) -> Result<(), Stop> {
        match &self.values[value] {
            ReqVal::Amount(_, _) => host.store(found, value),
            _ => Ok(()),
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
