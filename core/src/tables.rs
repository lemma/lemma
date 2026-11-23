//! The entries so far, and the reads of a rule (`CORE.md` 7.1).

use crate::answers::{Analysis, Entry, Place, Read};

/// The entries so far.
pub struct Table {
    pub entries: Vec<Entry>,
    /// The entry of every place, when it has one.
    pub slots: Vec<Option<usize>>,
}

pub fn find(table: &Table, place: Place) -> Option<usize> {
    table.slots[place.term]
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
