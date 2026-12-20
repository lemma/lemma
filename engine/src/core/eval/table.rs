//! A table from keys of three numbers to a number, with an open-addressing index on the keys and
//! the fixed hash of the heap (`mix`). A key has at most one entry: an insert keeps the value of
//! the first entry of its key. A key with fewer parts has 0 in the parts it lacks.

use crate::eval::heap::{empty_slot, mix};
use crate::eval::storage::{reserve, Stop, Storage};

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

    /// Reserve once for a bounded sequence of insertions. The caller has
    /// checked room for both the entries and the half-full index.
    pub(crate) fn try_empty<M: Storage>(members: usize, host: &mut M) -> Result<Self, Stop> {
        let mut entries = Vec::new();
        let mut slots = Vec::new();
        reserve(host, &mut entries, members)?;
        // A nonempty index keeps lookup defined even for an empty table.
        let count = 2 * members + 1;
        reserve(host, &mut slots, count)?;
        while slots.len() < count {
            slots.push(0);
        }
        Ok(KeyTable { entries, slots })
    }

    /// The index of the entry of a key.
    #[inline]
    fn position(&self, key: (usize, usize, usize)) -> Option<usize> {
        let n = self.slots.len();
        let mut k = hash_key(key) % n;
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
        let n = self.slots.len();
        let size = if n <= usize::MAX / 2 {
            n * 2
        } else {
            usize::MAX
        };
        let mut slots = vec![0; size];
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
            self.entries.push(KeyEntry { key, value });
            let k = empty_slot(&self.slots, hash_key(key));
            self.slots[k] = self.entries.len();
        }
        added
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
