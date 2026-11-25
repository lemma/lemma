//! The IR as a tree (`CORE.md` 5): what a front end gives.
//!
//! A tree is its terms in postfix order: the parts of a term are the trees right before it. The body
//! of a list operator is a tree of its own, which the definition lists. So nothing here contains
//! itself, and nothing that builds a tree, reads it or drops it calls itself.

use crate::ir::program::{Amount, FamilyKind, Operator, Ty, VetoKind, WrittenDate, WrittenTime};
use crate::math::rationals::Rational;

/// A term with its type (5.2).
pub struct Term {
    pub ty: Ty,
    pub form: Form,
}

/// An argument of an application (5.3): a parameter, bound by the next part of the application, or by
/// a literal argument that the definition which is applied lists.
pub struct Argument {
    pub parameter: usize,
    pub literal: Option<usize>,
}

/// An application (5.3): of a definition, with a name, its arguments, which ascend by parameter, and
/// the implicit parameters that its last parts bind, which ascend. The names of the applications of
/// a definition count up, in the order of its terms.
pub struct Application {
    pub definition: usize,
    pub name: usize,
    pub arguments: Vec<Argument>,
    pub implicits: Vec<usize>,
}

/// A list operator with a body (5.2).
#[derive(Clone, Copy)]
pub enum ListOperator {
    Map,
    Filter,
    /// Its keys descend, or ascend.
    Sort(bool),
    Find,
    /// `any` with `true` absorbing, `all` with `false`.
    Junction(bool),
    Sum(Amount),
    Product(Amount),
    /// The entries of a list have distinct keys.
    Unique,
    /// The index of the entries of a list.
    Index,
}

/// A measure literal (5.2): a number in a unit of a family, with a part that is its owner, or none.
pub struct Quantity {
    pub number: Rational,
    pub family: usize,
    pub unit: usize,
    pub owned: bool,
}

/// A primitive whose result is a measure of a family (5.2), with a part that is its owner, or none,
/// before its operands.
#[derive(Clone, Copy)]
pub struct Fresh {
    pub operator: Operator,
    pub operands: usize,
    pub family: usize,
    pub owned: bool,
}

/// A sum of measures of a family (5.2), of a list, and then a part that is their owner, or none. The
/// definition lists its body.
#[derive(Clone, Copy)]
pub struct Sum {
    pub family: usize,
    pub owned: bool,
    pub body: usize,
}

/// What a term is, with the number of its parts where that differs (5.2).
pub enum Form {
    Boolean(bool),
    Number(Rational),
    Ratio(Rational),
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
    /// A read of an implicit parameter.
    Implicit(usize),
    /// A field of one operand, an instance of one of the definitions, which ascend.
    Project(usize, Vec<usize>),
    /// A list of so many elements.
    List(usize),
    /// The last element of one operand, or the first.
    End(bool),
    /// A list operator on one operand, with a body that the definition lists.
    Each(ListOperator, usize),
    Quantity(Quantity),
    /// The magnitude of one operand, a measure, in a unit of a family.
    Magnitude(usize, usize),
    /// Of so many operands, with the family and the owner of one of them.
    Keep(Operator, usize, usize),
    Fresh(Fresh),
    Sum(Sum),
    /// Of the terms that bind parameters, and then those that bind implicit parameters.
    Apply(Application),
    /// The code points of a text.
    Text(Vec<u32>),
    Date(WrittenDate),
    Time(WrittenTime),
    /// The instant of the request (7.2).
    Instant,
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
    /// The path of the origin of its type. Only a type with measures has one.
    pub owner: Option<Vec<Term>>,
    pub predicates: Vec<Predicate>,
}

/// A result of a definition (5.1).
pub struct Outlet {
    pub label: usize,
    pub declared: Ty,
    pub body: Vec<Term>,
}

/// A binding of an implicit parameter to a term (5.4).
pub struct Provider {
    pub implicit: usize,
    pub term: Vec<Term>,
}

/// The body of a list operator, with the types of its variables, the outermost first (5.2).
pub struct Body {
    pub variables: Vec<Ty>,
    pub terms: Vec<Term>,
}

/// The scale that a definition gives a unit of a family (3.3), which is dynamic.
pub struct DefinedScale {
    pub family: usize,
    pub unit: usize,
    pub term: Vec<Term>,
}

/// A literal argument that applications of a definition have, one at least: a term of the definition
/// (5.3).
pub struct Literal {
    pub terms: Vec<Term>,
}

/// The scale of a unit (3.3): a literal, or given by definitions.
pub enum Scale {
    Literal(Rational),
    Dynamic,
}

/// A measure family (3.3), with the scales of its units.
pub struct Family {
    pub kind: FamilyKind,
    pub units: Vec<Scale>,
}

/// A definition (5.1). Its terms are those of its bodies, then those of its parameters, a default
/// and an owner before the predicates, then those of its results, then its providers, which ascend
/// by implicit, then its scales, and then its literal arguments. A body has only operators with
/// bodies before it, and the operators have the bodies in the order of the terms, each body once.
pub struct Definition {
    pub bodies: Vec<Body>,
    pub parameters: Vec<Parameter>,
    pub outlets: Vec<Outlet>,
    pub providers: Vec<Provider>,
    pub scales: Vec<DefinedScale>,
    pub literals: Vec<Literal>,
}

/// An implicit parameter (5.1), with its root binding.
pub struct Implicit {
    pub declared: Ty,
    /// No provider binds it (6.1).
    pub fixed: bool,
    pub root: Vec<Term>,
}

/// A program (5.1). An application is of a definition listed before the one it is in, or is in a
/// root binding. The terms of the definitions come first, and then those of the root bindings.
pub struct Program {
    pub families: Vec<Family>,
    pub implicits: Vec<Implicit>,
    pub definitions: Vec<Definition>,
    pub root: usize,
}
