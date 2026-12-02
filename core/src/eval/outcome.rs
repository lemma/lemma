//! Places, outcomes, entries and the memo of an evaluation.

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

/// The outcome of a place: a value id, or the source ids of a violation, in the order they
/// were first read, without duplicates, and not none.
pub enum Outcome {
    Val(usize),
    Violation(Vec<usize>),
}

/// An entry of an answer: a place, its outcome and the places its rule reads, in order.
pub struct Entry {
    pub place: Place,
    pub outcome: Outcome,
    pub reads: Vec<Place>,
}

/// The entries of an answer, in the order they were made.
pub struct Memo {
    pub entries: Vec<Entry>,
}

impl Memo {
    pub fn new() -> Memo {
        Memo {
            entries: Vec::new(),
        }
    }

    /// The index of the entry of a place.
    pub fn index_of(&self, place: Place) -> Option<usize> {
        let mut found = None;
        let mut i = 0;
        while found.is_none() && i < self.entries.len() {
            if same_place(self.entries[i].place, place) {
                found = Some(i);
            }
            i += 1;
        }
        found
    }
}

impl Default for Memo {
    fn default() -> Memo {
        Memo::new()
    }
}

/// What a rule gives for a place (`Step`): the places it reads and the outcome from them,
/// or the first place it reads that has no outcome in the memo yet.
pub enum Stepped {
    Done(Vec<Place>, Outcome),
    Need(Place),
}
