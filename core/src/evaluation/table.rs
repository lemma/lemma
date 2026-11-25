//! The frames and the entries so far (`CORE.md` 7.1).

use crate::evaluation::answer::{Entry, Frame};
use crate::evaluation::values::{Outcome, Place};
use crate::planning::layout::Layout;

/// The frames and the entries so far.
pub struct Table {
    pub frames: Vec<Frame>,
    /// Where the slots of every frame start.
    pub bases: Vec<usize>,
    pub entries: Vec<Entry>,
    /// The entry of every place, when it has one.
    pub slots: Vec<Option<usize>>,
}

/// The slot of a place.
pub fn slot(layout: &Layout, table: &Table, place: Place) -> usize {
    table.bases[place.frame] + layout.positions[place.term]
}

pub fn find(layout: &Layout, table: &Table, place: Place) -> Option<usize> {
    table.slots[slot(layout, table, place)]
}

/// What a place has, and the entries it read.
pub struct Conclusion {
    pub outcome: Outcome,
    pub reads: Vec<usize>,
}
