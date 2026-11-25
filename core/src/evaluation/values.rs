//! Values and outcomes (`CORE.md` 3).

use crate::math::calendar::{Date, Time};
use crate::math::rationals::Rational;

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

/// The message of a veto (3.2).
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

/// What is wrong with a key that is waited for (3.2).
#[derive(Clone, Copy)]
pub enum Lack {
    /// The request gives nothing.
    Missing,
    /// What the request gives has not the shape of the parameter.
    Shape,
    /// A predicate with the message is false for what the request gives.
    Refused(usize),
}

/// A key that is waited for, and what is wrong there (3.2).
#[derive(Clone, Copy)]
pub struct Need {
    pub place: Place,
    pub lack: Lack,
}

/// What a term has (3.2): a value, a veto, or what it waits for, ascending.
#[derive(Clone)]
pub enum Outcome {
    Value(Value),
    Veto(Message),
    Waits(Vec<Need>),
}
