//! The IR as a tree (`CORE.md` 5): what a front end gives.
//!
//! A tree is its terms in postfix order: the parts of a term are the trees right before it. So
//! nothing here contains itself, and nothing that builds a tree, reads it or drops it calls itself.

use crate::ir::program::{Operator, Ty, VetoKind};
use crate::math::rationals::Rational;

/// A term with its type (5.2).
pub struct Term {
    pub ty: Ty,
    pub form: Form,
}

/// What a term is, with the number of its parts where that differs (5.2).
pub enum Form {
    Boolean(bool),
    Number(Rational),
    /// A read of a field: a parameter, or after the parameters a result.
    Read(usize),
    /// A read of a variable of the scope: what a predicate binds.
    Binder(usize),
    /// Of so many operands.
    Primitive(Operator, usize),
    /// `or` with `true` absorbing, `and` with `false`, of so many operands.
    Junction(bool, usize),
    /// The default, then so many branches: a condition and a body each.
    Choose(usize),
    /// A veto with its message.
    Veto(VetoKind, usize),
    /// Of one operand.
    Probe,
}

/// A predicate of a parameter: a condition on its value, and a message (4.4).
pub struct Predicate {
    pub condition: Vec<Term>,
    pub message: usize,
}

/// A parameter of a definition (5.1).
pub struct Parameter {
    pub label: usize,
    pub declared: Ty,
    pub default: Option<Vec<Term>>,
    pub predicates: Vec<Predicate>,
}

/// A result of a definition (5.1).
pub struct Outlet {
    pub label: usize,
    pub declared: Ty,
    pub body: Vec<Term>,
}

/// A definition (5.1).
pub struct Definition {
    pub parameters: Vec<Parameter>,
    pub outlets: Vec<Outlet>,
}
