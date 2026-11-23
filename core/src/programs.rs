//! Programs (`CORE.md` 5) and requests (7.2).

use crate::rationals::Rational;

/// What a type is, but for its lists (4.1).
#[derive(Clone)]
pub enum Base {
    Boolean,
    Number,
    Ratio,
    /// An instance of one of these definitions, which ascend.
    Instance(Vec<usize>),
}

/// A type (4.1): a base under a number of lists.
#[derive(Clone)]
pub struct Ty {
    pub lists: usize,
    pub base: Base,
}

/// A predicate of a refinement (4.4).
#[derive(Clone, Copy)]
pub struct Predicate {
    pub condition: usize,
    pub message: usize,
}

/// A parameter of a definition (5.1). Its own term is `Parameter`, and its predicates have a
/// scope.
pub struct Parameter {
    pub label: usize,
    pub declared: Ty,
    pub term: usize,
    pub default: Option<usize>,
    pub predicates: Vec<Predicate>,
    pub scope: usize,
}

/// A result of a definition (5.1).
pub struct Outlet {
    pub label: usize,
    pub declared: Ty,
    pub body: usize,
}

/// A binding of an implicit parameter to a term (5.4).
#[derive(Clone, Copy)]
pub struct Provider {
    pub implicit: usize,
    pub term: usize,
}

/// A definition (5.1). Its providers ascend by implicit. Its applications are named by their
/// position.
pub struct Definition {
    pub scope: usize,
    pub provider_scope: usize,
    pub parameters: Vec<Parameter>,
    pub outlets: Vec<Outlet>,
    pub providers: Vec<Provider>,
    pub applications: Vec<usize>,
}

/// An implicit parameter (5.1), with its rank (6.2) and its root binding.
pub struct Implicit {
    pub declared: Ty,
    pub rank: usize,
    pub root: usize,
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

/// An argument of an application: a parameter and the term that binds it (5.3).
#[derive(Clone, Copy)]
pub struct Argument {
    pub parameter: usize,
    pub term: usize,
}

/// An application (5.3). Its arguments ascend by parameter, its providers by implicit.
pub struct Application {
    pub definition: usize,
    pub name: usize,
    pub arguments: Vec<Argument>,
    pub providers: Vec<Provider>,
}

/// A term (5.2).
pub enum Term {
    Boolean(bool),
    Number(Rational),
    Ratio(Rational),
    /// The place of a parameter (7.1).
    Parameter(usize),
    /// A read of a field: a parameter, or after the parameters a result.
    Read(usize),
    /// A read of the binder of a predicate.
    Binder,
    Implicit(usize),
    /// A field of an instance of one of the definitions, which ascend.
    Project(usize, usize, Vec<usize>),
    Apply(Application),
    Primitive(Operator, Vec<usize>),
    /// `or` with `true` absorbing, `and` with `false`.
    Junction(bool, Vec<usize>),
    Choose(usize, Vec<Branch>),
    /// A veto with its message.
    Veto(VetoKind, usize),
    Probe(usize),
}

/// A term with its scope, its rank (6.2) and its type.
pub struct Node {
    pub scope: usize,
    pub rank: usize,
    pub ty: Ty,
    pub term: Term,
}

/// A scope of terms (6.3).
#[derive(Clone, Copy)]
pub enum Scope {
    /// The root binding terms. It is the first scope.
    Root,
    /// The terms of a definition.
    Definition(usize),
    /// The provider terms of a definition.
    Provider(usize),
    /// The predicates of a parameter of a definition.
    Predicate(usize, usize),
}

/// A program (5.1). An application is of a definition listed before the one it is in. A message
/// is an index below `messages`; the front end has the texts.
pub struct Program {
    pub definitions: Vec<Definition>,
    pub implicits: Vec<Implicit>,
    pub scopes: Vec<Scope>,
    pub terms: Vec<Node>,
    pub root: usize,
    /// The applications in the root binding terms.
    pub applications: Vec<usize>,
    pub messages: usize,
}

/// A request value (7.2).
pub enum Given {
    Boolean(bool),
    Number(Rational),
    Ratio(Rational),
}

/// What a request gives an instance: a value per parameter, and a node per application.
pub struct Part {
    pub values: Vec<Option<Given>>,
    pub children: Vec<Option<usize>>,
}

/// A request (7.2). The first part is of the root binding terms, the second of the root
/// instance.
pub struct Request {
    pub parts: Vec<Part>,
}
