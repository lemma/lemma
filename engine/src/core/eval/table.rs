//! A table from keys of three numbers to a number, with an open-addressing index on the keys and
//! the fixed hash of the heap (`mix`). A key has at most one entry: an insert keeps the value of
//! the first entry of its key. A key with fewer parts has 0 in the parts it lacks.

use crate::eval::heap::{empty_slot, mix};
use crate::eval::storage::{clear_slots, grown_count, reserve, reserve_index, Stop, Storage};

use crate::plan::occurrences::Direct;
use crate::plan::typing::Slot;

/// Index entries and their ordered positions share the caller's storage.
pub(crate) trait IndexBuffer:
    Slot<usize> + crate::plan::premises::TableBuffer<usize>
{
    fn index(&mut self) -> Result<KeyTable, Stop>;
    fn remember(
        &mut self,
        seen: &mut KeyTable,
        key: (usize, usize, usize),
        value: usize,
    ) -> Result<bool, Stop>;
}

impl IndexBuffer for Direct {
    fn index(&mut self) -> Result<KeyTable, Stop> {
        Ok(KeyTable::new())
    }

    fn remember(
        &mut self,
        seen: &mut KeyTable,
        key: (usize, usize, usize),
        value: usize,
    ) -> Result<bool, Stop> {
        Ok(seen.insert(key, value))
    }
}

impl<M: Storage> IndexBuffer for M {
    fn index(&mut self) -> Result<KeyTable, Stop> {
        KeyTable::try_new(self)
    }

    fn remember(
        &mut self,
        seen: &mut KeyTable,
        key: (usize, usize, usize),
        value: usize,
    ) -> Result<bool, Stop> {
        seen.try_insert(key, value, self)
    }
}

/// An entry: a key and its value.
#[derive(Clone, Copy)]
pub struct KeyEntry {
    pub key: (usize, usize, usize),
    pub value: usize,
}

/// The entries, in the order they were added, and the index: a slot holds none (0) or the index
/// of an entry plus one.
pub struct KeyTable {
    pub entries: Vec<KeyEntry>,
    pub slots: Vec<usize>,
}

/// The hash of a key: a function of its parts, independent of addresses.
pub fn hash_key(key: (usize, usize, usize)) -> usize {
    mix(mix(mix(2166136261, key.0), key.1), key.2)
}

/// Two keys are equal.
fn same_key(a: (usize, usize, usize), b: (usize, usize, usize)) -> bool {
    a.0 == b.0 && a.1 == b.1 && a.2 == b.2
}

impl KeyTable {
    pub fn new() -> KeyTable {
        KeyTable {
            entries: Vec::new(),
            slots: vec![0; 16],
        }
    }

    pub(crate) fn try_new<M: Storage>(host: &mut M) -> Result<Self, Stop> {
        let mut slots = Vec::new();
        reserve(host, &mut slots, 16)?;
        Ok(KeyTable {
            entries: Vec::new(),
            slots: clear_slots(slots, 16),
        })
    }

    /// The same initial slots as a successful checked reservation.
    pub(crate) fn sized(members: usize) -> KeyTable {
        let count = if members <= usize::MAX / 2 {
            2 * members + 1
        } else {
            usize::MAX
        };
        KeyTable {
            entries: Vec::new(),
            slots: vec![0; count],
        }
    }

    /// Reserve once for a bounded sequence of insertions. The caller has
    /// checked room for both the entries and the half-full index.
    pub(crate) fn try_empty<M: Storage>(members: usize, host: &mut M) -> Result<Self, Stop> {
        let mut entries = Vec::new();
        let mut slots = Vec::new();
        reserve(host, &mut entries, members)?;
        // A nonempty index keeps lookup defined even for an empty table.
        let count = 2 * members + 1;
        reserve(host, &mut slots, count)?;
        let slots = clear_slots(slots, count);
        Ok(KeyTable { entries, slots })
    }

    /// The index of the entry of a key.
    #[inline]
    fn position(&self, key: (usize, usize, usize)) -> Option<usize> {
        let n = self.slots.len();
        let mut k = crate::eval::heap::hash_slot(hash_key(key), n);
        let mut found = None;
        let mut steps = 0;
        while found.is_none() && steps < n && self.slots[k] != 0 {
            let i = self.slots[k] - 1;
            if same_key(self.entries[i].key, key) {
                found = Some(i);
            }
            k = if k + 1 == n { 0 } else { k + 1 };
            steps += 1;
        }
        found
    }

    /// The value of a key.
    #[inline]
    pub fn get(&self, key: (usize, usize, usize)) -> Option<usize> {
        match self.position(key) {
            Some(i) => {
                let value = self.entries[i].value;
                Some(value)
            }
            None => None,
        }
    }

    /// The index with twice the slots (or all that a `usize` counts), every entry in it again.
    fn grow(&mut self) {
        self.reindex(vec![0; grown_count(self.slots.len())]);
    }

    fn reindex(&mut self, mut slots: Vec<usize>) {
        let mut i = 0;
        while i < self.entries.len() {
            let k = empty_slot(&slots, hash_key(self.entries[i].key));
            slots[k] = i + 1;
            i += 1;
        }
        self.slots = slots;
    }

    /// Give a key a value, unless it has one: the first value of a key is kept. Whether the key
    /// had none.
    pub fn insert(&mut self, key: (usize, usize, usize), value: usize) -> bool {
        let added = self.position(key).is_none();
        if added {
            if self.entries.len() + 1 > self.slots.len() / 2 {
                self.grow();
            }
            self.insert_new(key, value);
        }
        added
    }

    fn insert_new(&mut self, key: (usize, usize, usize), value: usize) {
        self.entries.push(KeyEntry { key, value });
        let k = empty_slot(&self.slots, hash_key(key));
        self.slots[k] = self.entries.len();
    }

    /// Check the entry and any replacement index before publishing the key.
    pub(crate) fn try_insert<M: Storage>(
        &mut self,
        key: (usize, usize, usize),
        value: usize,
        host: &mut M,
    ) -> Result<bool, Stop> {
        if self.position(key).is_some() {
            return Ok(false);
        }
        let index = self.entries.len();
        reserve_index(host, &mut self.entries, index)?;
        if index + 1 > self.slots.len() / 2 {
            let count = grown_count(self.slots.len());
            let mut slots = Vec::new();
            reserve(host, &mut slots, count)?;
            self.reindex(clear_slots(slots, count));
        }
        self.insert_new(key, value);
        Ok(true)
    }
}

impl Default for KeyTable {
    fn default() -> KeyTable {
        KeyTable::new()
    }
}

#[cfg(test)]
mod tests {
    use super::KeyTable;

    #[test]
    fn the_first_value_of_a_key_is_kept() {
        let mut t = KeyTable::new();
        let mut i = 0;
        while i < 100 {
            t.insert((i % 7, i % 5, 0), i);
            i += 1;
        }
        let mut a = 0;
        while a < 7 {
            let mut b = 0;
            while b < 5 {
                let mut first = None;
                let mut j = 0;
                while first.is_none() && j < 100 {
                    if j % 7 == a && j % 5 == b {
                        first = Some(j);
                    }
                    j += 1;
                }
                assert_eq!(t.get((a, b, 0)), first);
                assert_eq!(t.get((a, b, 1)), None);
                b += 1;
            }
            a += 1;
        }
    }
}
