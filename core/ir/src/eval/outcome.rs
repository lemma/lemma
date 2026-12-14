//! Places, outcomes, entries and the memo of an evaluation.

use crate::eval::heap::{empty_slot, mix};

/// A place: an expression of the program in a frame of the heap.
#[derive(Clone, Copy)]
pub struct Place {
    pub frame: usize,
    pub expr: usize,
}

/// Two places are equal.
pub fn same_place(a: Place, b: Place) -> bool {
    a.frame == b.frame && a.expr == b.expr
}

/// The hash of a place: a function of its frame and its expression, independent of addresses.
fn hash_place(p: Place) -> usize {
    mix(mix(2166136261, p.frame), p.expr)
}

/// The outcome of a place: a value id, or the id of a violation cell (its sources, in the order
/// they were first read, without duplicates, and not none).
#[derive(Clone, Copy)]
pub enum Outcome {
    Val(usize),
    Violation(usize),
}

/// An entry of an answer: a place and its outcome. The places its rule reads are not kept: `step`
/// gives them again on the memo (`explain`).
#[derive(Clone, Copy)]
pub struct Entry {
    pub place: Place,
    pub outcome: Outcome,
}

/// The entries of an answer, in the order they were made, and an open-addressing index on their
/// places: a slot holds none (0) or the index of an entry plus one.
pub struct Memo {
    pub entries: Vec<Entry>,
    pub slots: Vec<usize>,
}

impl Memo {
    pub fn new() -> Memo {
        Self::with_capacity(0)
    }

    pub(super) fn with_capacity(entries: usize) -> Memo {
        Memo {
            entries: Vec::with_capacity(entries),
            slots: vec![0; 16],
        }
    }

    /// The index of the entry of a place.
    #[inline]
    pub fn index_of(&self, place: Place) -> Option<usize> {
        let n = self.slots.len();
        let mut k = hash_place(place) % n;
        let mut steps = 0;
        while steps < n && self.slots[k] != 0 {
            let i = self.slots[k] - 1;
            if same_place(self.entries[i].place, place) {
                return Some(i);
            }
            k = if k + 1 == n { 0 } else { k + 1 };
            steps += 1;
        }
        None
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
            let k = empty_slot(&slots, hash_place(self.entries[i].place));
            slots[k] = i + 1;
            i += 1;
        }
        self.slots = slots;
    }

    /// Add the entry of a place that has none.
    pub fn push(&mut self, entry: Entry) {
        if self.index_of(entry.place).is_some() {
            panic!("BUG: a place has at most one entry");
        }
        if self.entries.len() + 1 > self.slots.len() / 2 {
            self.grow();
        }
        self.entries.push(entry);
        let k = empty_slot(&self.slots, hash_place(entry.place));
        self.slots[k] = self.entries.len();
    }

    /// Remove the entry that was added last, and give it: the memo then has the entries it had
    /// before that entry was added. Its slot is the first empty slot of the run from the hash of
    /// its place when it was added, so no entry added before it is found through that slot, and
    /// emptying it leaves every other entry found.
    pub fn pop(&mut self) -> Entry {
        let n = self.entries.len();
        if n == 0 {
            panic!("BUG: pop of a memo with no entry");
        }
        let entry = self.entries[n - 1];
        let size = self.slots.len();
        let mut k = hash_place(entry.place) % size;
        let mut steps = 0;
        while steps < size && self.slots[k] != n {
            k = if k + 1 == size { 0 } else { k + 1 };
            steps += 1;
        }
        if self.slots[k] != n {
            panic!("BUG: the last entry of a memo is in its index");
        }
        self.slots[k] = 0;
        self.entries.resize(n - 1, entry);
        entry
    }
}

impl Default for Memo {
    fn default() -> Memo {
        Memo::new()
    }
}

/// An entry of an explanation: a place, its outcome and the places its rule reads, in order.
pub struct Explained {
    pub place: Place,
    pub outcome: Outcome,
    pub reads: Vec<Place>,
}

/// What a rule gives for a place (`Step`): the places it reads and the outcome from them,
/// or the first place it reads that has no outcome in the memo yet and a cursor. The cursor
/// counts the list elements or logical operands that can be skipped on retry. A completed
/// step returns its full ordered reads, including those skipped on retry.
pub enum Stepped {
    Done(Vec<Place>, Outcome),
    Need(Place, usize),
}

#[cfg(test)]
mod tests {
    use super::{Entry, Memo, Outcome, Place};

    #[test]
    fn pop_gives_back_the_memo_before_the_last_push() {
        let mut memo = Memo::new();
        let mut i = 0;
        while i < 40 {
            memo.push(Entry {
                place: Place {
                    frame: i % 3,
                    expr: i,
                },
                outcome: Outcome::Val(i),
            });
            i += 1;
        }
        while i > 0 {
            let e = memo.pop();
            i -= 1;
            assert_eq!(e.place.expr, i);
            assert_eq!(memo.entries.len(), i);
            assert!(memo.index_of(e.place).is_none());
            let mut k = 0;
            while k < i {
                let p = Place {
                    frame: k % 3,
                    expr: k,
                };
                assert_eq!(memo.index_of(p), Some(k));
                k += 1;
            }
        }
        // a place popped may be pushed again
        let p = Place { frame: 1, expr: 1 };
        memo.push(Entry {
            place: p,
            outcome: Outcome::Val(2),
        });
        assert_eq!(memo.index_of(p), Some(0));
    }
}
