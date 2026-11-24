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

/// An application (5.3): of a definition, with a name and the parameters that its parts bind, which
/// ascend. The names of the applications of a definition count up, in the order of its terms.
pub struct Application {
    pub definition: usize,
    pub name: usize,
    pub parameters: Vec<usize>,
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
    /// The instance of the frame.
    Own,
    /// A field of one operand, an instance of one of the definitions, which ascend.
    Project(usize, Vec<usize>),
    /// Of the terms that bind parameters.
    Apply(Application),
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

/// A definition (5.1). Its terms are those of its parameters, a default before the predicates, and
/// then those of its results.
pub struct Definition {
    pub parameters: Vec<Parameter>,
    pub outlets: Vec<Outlet>,
}

/// A program (5.1). An application is of a definition listed before the one it is in.
pub struct Program {
    pub definitions: Vec<Definition>,
    pub root: usize,
}
