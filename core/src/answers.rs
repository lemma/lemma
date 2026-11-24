//! Values, outcomes, analyses and answers (`CORE.md` 3, 7.1, 10.2).

use crate::calendar::{Date, Time};
use crate::rationals::Rational;

/// A measure (3.1): its magnitude in the base unit of its family, and the instance frame of its
/// owner.
pub struct Measure {
    pub magnitude: Rational,
    pub family: usize,
    pub owner: Option<usize>,
}

impl Clone for Measure {
    fn clone(&self) -> Measure {
        Measure {
            magnitude: self.magnitude.clone(),
            family: self.family,
            owner: self.owner,
        }
    }
}

/// An end of a range (3.1).
#[derive(Clone)]
pub enum End {
    Number(Rational),
    Ratio(Rational),
    Date(Date),
    Time(Time),
    Measure(Measure),
}

/// A range, from its lower end up to its upper end (3.1).
#[derive(Clone)]
pub struct Range {
    pub lower: End,
    pub upper: End,
}

/// A part of a key (3.1): the base of a value, or of the ends of a range.
#[derive(Clone)]
pub enum KeyItem {
    Boolean(bool),
    /// The code points of a text.
    Text(Vec<u32>),
    End(End),
    Range(Range),
}

/// An entry of an index: the instance frame of a row, and its key.
#[derive(Clone)]
pub struct KeyEntry {
    pub row: usize,
    pub key: Vec<KeyItem>,
}

/// An index (3.1): its entries, and the positions of the entries in the order of their keys.
#[derive(Clone)]
pub struct Index {
    pub entries: Vec<KeyEntry>,
    pub order: Vec<usize>,
}

/// A value that is no list (3.1).
#[derive(Clone)]
pub enum Item {
    Boolean(bool),
    Number(Rational),
    Ratio(Rational),
    /// The instance of a frame.
    Instance(usize),
    Measure(Measure),
    /// The code points of a text.
    Text(Vec<u32>),
    Date(Date),
    Time(Time),
    Range(Range),
    Index(Index),
}

/// An element of a list: a thunk (7.1).
#[derive(Clone)]
pub enum Element {
    Ready(Item),
    Place(Place),
}

/// A value (3.1).
#[derive(Clone)]
pub enum Value {
    Item(Item),
    List(Vec<Element>),
}

/// The message of a computation veto (3.2).
#[derive(Clone, Copy)]
pub enum Message {
    /// A message of the program.
    Program(usize),
    /// "division by zero" (8.2).
    DivisionByZero,
    /// "beyond the limit of exact arithmetic" (8.2).
    BeyondExact,
    /// "the step is not positive" (8.2).
    StepNotPositive,
    /// "the list is empty" (7.10).
    ListEmpty,
    /// "the count is not a whole number" (7.10).
    CountNotWhole,
    /// "no element matches" (7.10).
    NoMatch,
    /// "the scale of the unit is not positive" (7.11).
    ScaleNotPositive,
    /// "duplicate key" (7.10).
    DuplicateKey,
    /// "the key contains no value" (7.10).
    EmptyKey,
    /// "the values have no ordering" (3.4).
    NoOrdering,
    /// "the seconds are not a whole number of microseconds" (8.4).
    NotMicroseconds,
    /// "the months are not a whole number" (8.4).
    NotMonths,
    /// "the date is out of range" (8.4).
    DateOutOfRange,
    /// "outside the domain of the function" (8.3).
    OutsideDomain,
    /// "the precision is not enough" (8.3).
    NotDecided,
}

/// A place (7.1): a term in a frame. The place of a parameter is its request key (5.3).
#[derive(Clone, Copy)]
pub struct Place {
    pub frame: usize,
    pub term: usize,
}

/// The reason of a veto (3.2). The keys of `Missing` ascend.
#[derive(Clone)]
pub enum Reason {
    Missing(Vec<Place>),
    Computation(Message),
    InvalidData(Place, usize),
    User(usize),
}

/// An outcome (3.2).
#[derive(Clone)]
pub enum Outcome {
    Value(Value),
    Veto(Reason),
}

/// An analysis (10.2). Both key lists ascend.
#[derive(Clone)]
pub struct Analysis {
    pub outcome: Outcome,
    pub open: Vec<Place>,
    pub asked: Vec<Place>,
}

/// A read of an entry (7.1): the entry it read, and whether evaluation demanded it (10.1).
#[derive(Clone, Copy)]
pub struct Read {
    pub entry: usize,
    pub demanded: bool,
}

/// An entry of an answer (7.1).
pub struct Entry {
    pub place: Place,
    pub analysis: Analysis,
    pub reads: Vec<Read>,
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
    /// Where its places start among the slots.
    pub base: usize,
}

/// An answer (7.1): its frames, its entries, and the entry of every result of the root
/// definition.
pub struct Answer {
    pub frames: Vec<Frame>,
    pub entries: Vec<Entry>,
    pub outlets: Vec<usize>,
}
