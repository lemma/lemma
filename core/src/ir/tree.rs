//! The IR as a tree (`CORE.md` 5): what a front end gives.

use crate::ir::program::{Operator, Ty, VetoKind};
use crate::math::rationals::Rational;

/// A term with its type (5.2).
pub struct Term {
    pub ty: Ty,
    pub form: Form,
}

/// A branch of a choice: a condition and the body it selects (5.2).
pub struct Branch {
    pub condition: Term,
    pub body: Term,
}

/// What a term is (5.2).
pub enum Form {
    Boolean(bool),
    Number(Rational),
    /// A read of a field: a parameter, or after the parameters a result.
    Read(usize),
    Primitive(Operator, Vec<Term>),
    /// `or` with `true` absorbing, `and` with `false`.
    Junction(bool, Vec<Term>),
    Choose(Box<Term>, Vec<Branch>),
    /// A veto with its message.
    Veto(VetoKind, usize),
    Probe(Box<Term>),
}

/// A parameter of a definition (5.1).
pub struct Parameter {
    pub label: usize,
    pub declared: Ty,
    pub default: Option<Term>,
}

/// A result of a definition (5.1).
pub struct Outlet {
    pub label: usize,
    pub declared: Ty,
    pub body: Term,
}

/// A definition (5.1).
pub struct Definition {
    pub parameters: Vec<Parameter>,
    pub outlets: Vec<Outlet>,
}
