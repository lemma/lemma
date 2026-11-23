//! Programs (`CORE.md` 5) and requests (7.2).

use crate::rationals::Rational;

/// A type (4.1).
#[derive(Clone, Copy)]
pub enum Ty {
    Boolean,
    Number,
    Ratio,
}

/// A parameter of the definition (5.1).
pub struct Parameter {
    pub declared: Ty,
}

/// A result of the definition (5.1).
pub struct Outlet {
    pub declared: Ty,
    pub body: usize,
}

/// The kind of a veto term (5.2).
#[derive(Clone, Copy)]
pub enum VetoKind {
    User,
    Computation,
}

/// A primitive operator (8.2).
#[derive(Clone, Copy)]
pub enum Operator {
    Add,
    Subtract,
    Multiply,
    Divide,
    Modulo,
    Absolute,
    Round,
    Floor,
    Ceiling,
    Less,
    AtMost,
    Greater,
    AtLeast,
    Is,
    Not,
    ToNumber,
    ToRatio,
}

/// A branch of a choice: a condition and the body it selects (5.2).
#[derive(Clone, Copy)]
pub struct Branch {
    pub condition: usize,
    pub body: usize,
}

/// A term (5.2). Its parts are terms that come before it in the program.
pub enum Term {
    Boolean(bool),
    Number(Rational),
    Ratio(Rational),
    Parameter(usize),
    Primitive(Operator, Vec<usize>),
    /// `or` with `true` absorbing, `and` with `false`.
    Junction(bool, Vec<usize>),
    Choose(usize, Vec<Branch>),
    /// A veto with its message, and the type it stands for.
    Veto(VetoKind, usize, Ty),
    Probe(usize),
}

/// A program (5.1). A message is an index below `messages`; the front end has the texts.
pub struct Program {
    pub parameters: Vec<Parameter>,
    pub outlets: Vec<Outlet>,
    pub terms: Vec<Term>,
    pub messages: usize,
}

/// A request value (7.2).
pub enum Given {
    Boolean(bool),
    Number(Rational),
    Ratio(Rational),
}

/// A request (7.2): what it gives each parameter of the root definition.
pub struct Request {
    pub values: Vec<Option<Given>>,
}
