//! Values, outcomes, analyses and answers (`CORE.md` 3, 7.1, 10.2).

/// A value (3.1).
#[derive(Clone, Copy)]
pub enum Value {
    Boolean(bool),
}

/// The message of a computation veto (3.2).
#[derive(Clone, Copy)]
pub enum Message {
    /// A message of the program.
    Program(usize),
}

/// The request key of a parameter of an instance (5.3).
#[derive(Clone, Copy)]
pub struct Key {
    pub frame: usize,
    pub parameter: usize,
}

/// The reason of a veto (3.2). The keys of `Missing` ascend.
#[derive(Clone)]
pub enum Reason {
    Missing(Vec<Key>),
    Computation(Message),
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
    pub open: Vec<Key>,
    pub asked: Vec<Key>,
}

/// A place (7.1): a term in a frame.
#[derive(Clone, Copy)]
pub struct Place {
    pub frame: usize,
    pub term: usize,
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

/// An answer (7.1): its entries, and the entry of every result of the root definition.
pub struct Answer {
    pub entries: Vec<Entry>,
    pub outlets: Vec<usize>,
}
