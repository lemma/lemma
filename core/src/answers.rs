//! Values, outcomes, analyses and answers (`CORE.md` 3, 7.1, 10.2).

use crate::rationals::Rational;

/// A value (3.1).
#[derive(Clone)]
pub enum Value {
    Boolean(bool),
    Number(Rational),
    Ratio(Rational),
    /// The instance of a frame.
    Instance(usize),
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
}

/// A frame (7.1).
pub struct Frame {
    pub scope: usize,
    /// The instance frame of its instance.
    pub instance: usize,
    pub origin: Origin,
    /// The binding of every implicit parameter.
    pub implicits: Vec<Binding>,
    /// The value of the binder.
    pub binder: Option<Value>,
    /// The part of the request for its instance.
    pub part: Option<usize>,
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
