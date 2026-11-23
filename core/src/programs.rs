//! Programs (`CORE.md` 5) and requests (7.2).

/// A type (4.1).
#[derive(Clone, Copy)]
pub enum Ty {
    Boolean,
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
    Not,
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
    Parameter(usize),
    Primitive(Operator, Vec<usize>),
    Choose(usize, Vec<Branch>),
    Veto(VetoKind, usize),
}

/// A program (5.1). A message is an index below `messages`; the front end has the texts.
pub struct Program {
    pub parameters: Vec<Parameter>,
    pub outlets: Vec<Outlet>,
    pub terms: Vec<Term>,
    pub messages: usize,
}

/// A request value (7.2).
#[derive(Clone, Copy)]
pub enum Given {
    Boolean(bool),
}

/// A request (7.2): what it gives each parameter of the root definition.
pub struct Request {
    pub values: Vec<Option<Given>>,
}
