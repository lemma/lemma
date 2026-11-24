//! The frames and the entries so far, and the reads of a rule (`CORE.md` 7.1).

use crate::evaluation::answer::{Entry, Frame, Read};
use crate::evaluation::values::{Analysis, Place};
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

pub fn with_read(mut reads: Vec<Read>, entry: usize, demanded: bool) -> Vec<Read> {
    reads.push(Read { entry, demanded });
    reads
}

/// An analysis and the reads it is from.
pub struct Conclusion {
    pub analysis: Analysis,
    pub reads: Vec<Read>,
}
