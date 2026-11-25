//! Frames, entries and answers (`CORE.md` 7.1).

use crate::evaluation::values::{Outcome, Place, Value};

/// An entry of an answer (7.1): a place, what it has, and the entries it read, in order.
pub struct Entry {
    pub place: Place,
    pub outcome: Outcome,
    pub reads: Vec<usize>,
}

/// What an implicit parameter is bound to (7.1).
#[derive(Clone, Copy)]
pub enum Binding {
    /// Its root binding.
    Root,
    /// A term in a frame.
    Place(Place),
}

/// How a frame is made (7.1).
#[derive(Clone, Copy)]
pub enum Origin {
    /// It is of the root.
    Root,
    /// It is of the instance of an application at a place.
    Application(Place),
    /// It is for the predicates of the parameter of a place.
    Predicate(Place),
    /// It is of the instance of a row of the request value at a place.
    Row(Place, usize),
    /// It is for an element of the list operator at a place.
    Element(Place, usize),
}

/// What a variable is bound to (7.1).
#[derive(Clone)]
pub enum Bound {
    Ready(Value),
    Place(Place),
}

/// A frame (7.1).
pub struct Frame {
    pub scope: usize,
    /// The instance frame of its instance.
    pub instance: usize,
    pub origin: Origin,
    /// The binding of every implicit parameter.
    pub implicits: Vec<Binding>,
    /// What every variable of its scope is bound to.
    pub variables: Vec<Bound>,
    /// The part of the request for its instance.
    pub part: Option<usize>,
    /// How deep it is among providers (6.2): more than the frames it is made from.
    pub depth: usize,
}

/// An answer (7.1): its frames, its entries, and its outlets: of `eval`, the entry of every result of
/// the root definition; of `sweep`, the swept entries, each once (10.4).
pub struct Answer {
    pub frames: Vec<Frame>,
    pub entries: Vec<Entry>,
    pub outlets: Vec<usize>,
}
