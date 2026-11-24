//! Programs (`CORE.md` 5) and requests (7.2).

use crate::calendar::{Date, Time};
use crate::rationals::Rational;

/// Where a path starts (3.3): the instance of the scope, a field of it, or a variable.
#[derive(Clone, Copy)]
pub enum Root {
    Own,
    Field(usize),
    Variable(usize),
}

/// A path (3.3), from the labels that are read, with the definitions its instance is of, which
/// ascend.
pub struct Path {
    pub root: Root,
    pub labels: Vec<usize>,
    pub definitions: Vec<usize>,
}

/// The origin of a measure type (3.3): which instance sizes its values.
pub enum Owned {
    None,
    By(Path),
    Several,
}

/// A measure type (4.1): a family, some units of it, which ascend, and an origin.
pub struct MeasureType {
    pub family: usize,
    pub units: Vec<usize>,
    pub owned: Owned,
}

/// The type of the ends of a range (4.1).
pub enum EndType {
    Number,
    Ratio,
    Date,
    Time,
    Measure(MeasureType),
}

/// The kind of a part of a key (4.1).
#[derive(Clone, Copy)]
pub enum KeyKind {
    Boolean,
    Number,
    Ratio,
    Text,
    Date,
    Time,
    /// Measures of a family.
    Measure(usize),
}

/// The type of a part of a key (4.1): values of a kind, or ranges of them.
#[derive(Clone, Copy)]
pub struct KeyPart {
    pub kind: KeyKind,
    pub range: bool,
}

/// An index type (4.1): of at most a number of rows that are instances of these definitions, which
/// ascend, by keys of these parts.
pub struct IndexType {
    pub length: usize,
    pub definitions: Vec<usize>,
    pub key: Vec<KeyPart>,
}

/// What a type is, but for its lists (4.1).
pub enum Base {
    Boolean,
    Number,
    Ratio,
    /// An instance of one of these definitions, which ascend.
    Instance(Vec<usize>),
    /// A row of the instance, of its definition (5.5).
    Row(usize),
    Measure(MeasureType),
    Text,
    Date,
    Time,
    Range(EndType),
    Index(IndexType),
}

/// A date as it is written: with its offset, or to be placed in that of the request (3.4).
#[derive(Clone, Copy)]
pub struct WrittenDate {
    pub date: Date,
    pub placed: bool,
}

/// A time as it is written: with its offset, or to be placed in that of the request (3.4).
#[derive(Clone, Copy)]
pub struct WrittenTime {
    pub time: Time,
    pub placed: bool,
}

/// A type (4.1): a base, or the lists of at most a number of elements of it.
pub struct Ty {
    pub list: Option<usize>,
    pub base: Base,
}

/// A predicate of a refinement (4.4).
#[derive(Clone, Copy)]
pub struct Predicate {
    pub condition: usize,
    pub message: usize,
}

/// A parameter of a definition (5.1). Its own term is `Parameter`, the term of its request value
/// is `Given`, and its predicates have a scope. Its rank is its value rank (6.2).
pub struct Parameter {
    pub label: usize,
    pub declared: Ty,
    pub rank: usize,
    pub term: usize,
    pub given: usize,
    /// The path of the origin of its type.
    pub owner: Option<usize>,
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
    /// Its bindings are all applications (6.2, pass-through).
    pub applied: bool,
    /// No provider binds it (6.1).
    pub fixed: bool,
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
    Append,
    Top,
    /// An index of one instance, by a key (7.10).
    Entry,
    /// The instance in an index whose key matches (7.10).
    Lookup,
    Sqrt,
    Sin,
    Cos,
    Tan,
    Asin,
    Acos,
    Atan,
    Log,
    Exp,
    Power,
    TextLength,
    ToTime,
    /// A range of two ends (7.12).
    Range,
    Lower,
    Upper,
    Member,
    ShiftDuration,
    ShiftCalendar,
    SpanDuration,
    SpanCalendar,
    CalendarYear,
    CalendarMonth,
    CalendarWeek,
}

/// The kind of an amount.
#[derive(Clone, Copy)]
pub enum Amount {
    Number,
    Ratio,
}

/// What a sum is of (5.2).
#[derive(Clone, Copy)]
pub enum Total {
    Amount(Amount),
    /// Measures of a family, of several owners or none.
    Loose(usize),
    /// Measures of a family, of the owner that a term is.
    Owned(usize, usize),
}

/// How a primitive result is a measure (5.2, 7.11): with the family and the owner of an operand, or
/// of a family with an owner or none.
#[derive(Clone, Copy)]
pub enum Sizing {
    Keep(usize),
    Fresh(usize, Option<usize>),
}

/// A measure literal: a number in a unit of a family, with its owner (5.2).
pub struct Quantity {
    pub number: Rational,
    pub family: usize,
    pub unit: usize,
    pub owner: Option<usize>,
}

/// The magnitude of a measure in a unit of its family (5.2).
#[derive(Clone, Copy)]
pub struct Magnitude {
    pub measure: usize,
    pub family: usize,
    pub unit: usize,
}

/// A list operator with a body (5.2).
#[derive(Clone, Copy)]
pub enum ListOperator {
    Map,
    Filter,
    /// Its keys descend, or ascend.
    Sort(bool),
    /// With the term that is the element.
    Find(usize),
    /// `any` with `true` absorbing, `all` with `false`.
    Junction(bool),
    Sum(Total),
    Product(Amount),
    /// The entries of a list have distinct keys.
    Unique,
    /// The index of the entries of a list.
    Index,
}

/// A branch of a choice: a condition and the body it selects (5.2).
#[derive(Clone, Copy)]
pub struct Branch {
    pub condition: usize,
    pub body: usize,
}

/// An argument of an application: a parameter and the term that binds it (5.3). A literal argument
/// is a term of the definition that is applied.
#[derive(Clone, Copy)]
pub struct Argument {
    pub parameter: usize,
    pub term: usize,
    pub literal: bool,
}

/// An application (5.3). Its arguments ascend by parameter, its providers by implicit.
pub struct Application {
    pub definition: usize,
    pub name: usize,
    pub arguments: Vec<Argument>,
    pub providers: Vec<Provider>,
}

/// A list operator on a list, with a body, which has a scope of its own (5.2).
#[derive(Clone, Copy)]
pub struct Each {
    pub operator: ListOperator,
    pub list: usize,
    pub body: usize,
    pub scope: usize,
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
    /// The request value of a parameter (7.8).
    Given(usize),
    /// A read of a variable of the scope: the binder of a predicate or of a list operator.
    Binder(usize),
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
    List(Vec<usize>),
    Each(Each),
    /// The last element of a list, or the first.
    End(bool, usize),
    /// The instance of the frame: the path `self` (3.3).
    Own,
    Quantity(Quantity),
    Magnitude(Magnitude),
    /// A primitive whose result is a measure.
    Sized(Operator, Vec<usize>, Sizing),
    /// The code points of a text.
    Text(Vec<u32>),
    Date(WrittenDate),
    Time(WrittenTime),
    /// The instant of the request (7.2).
    Instant,
}

/// A term with its scope, its rank and layer (6.2) and its type.
pub struct Node {
    pub scope: usize,
    pub rank: usize,
    pub layer: usize,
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
    /// The body of the list operator of a term, in a definition.
    Body(usize, usize),
}

/// A variable of a scope: its type, and the rank and layer that what it is bound to is below
/// (6.2).
pub struct Variable {
    pub declared: Ty,
    pub rank: usize,
    pub layer: usize,
}

/// A definition that gives a unit its scale, by a term (3.3).
#[derive(Clone, Copy)]
pub struct Declarer {
    pub definition: usize,
    pub term: usize,
}

/// The scale of a unit (3.3).
pub enum Scale {
    Literal(Rational),
    /// By the definition of the owner. The definitions ascend.
    Dynamic(Vec<Declarer>),
}

/// A unit of a family, with its rank (6.2).
pub struct Unit {
    pub scale: Scale,
    pub rank: usize,
}

/// The kind of a measure family (3.3).
#[derive(Clone, Copy)]
pub enum FamilyKind {
    Plain,
    Duration,
    Calendar,
}

/// A measure family (3.3).
pub struct Family {
    pub kind: FamilyKind,
    pub units: Vec<Unit>,
}

/// A program (5.1). An application is of a definition listed before the one it is in. A message
/// is an index below `messages`; the front end has the texts.
pub struct Program {
    pub definitions: Vec<Definition>,
    pub families: Vec<Family>,
    pub implicits: Vec<Implicit>,
    pub scopes: Vec<Scope>,
    /// The variables of every scope, the outermost first.
    pub variables: Vec<Vec<Variable>>,
    pub terms: Vec<Node>,
    pub root: usize,
    /// The applications in the root binding terms.
    pub applications: Vec<usize>,
    pub messages: usize,
}

/// An end of a request range (7.2).
pub enum GivenEnd {
    Number(Rational),
    Ratio(Rational),
    Date(WrittenDate),
    Time(WrittenTime),
    /// A number in a unit.
    Magnitude(Rational, usize),
}

/// A request value that is no list (7.2).
pub enum GivenItem {
    Boolean(bool),
    Number(Rational),
    Ratio(Rational),
    /// A number in a unit.
    Magnitude(Rational, usize),
    /// The code points of a text.
    Text(Vec<u32>),
    Date(WrittenDate),
    Time(WrittenTime),
    /// Two ends, in either order.
    Range(GivenEnd, GivenEnd),
}

/// A request value (7.2). Rows are parts of the request.
pub enum Given {
    Item(GivenItem),
    List(Vec<GivenItem>),
    Rows(Vec<usize>),
}

/// What a request gives an instance: a value per parameter, and a part per application.
pub struct Part {
    pub values: Vec<Option<Given>>,
    pub children: Vec<Option<usize>>,
}

/// A request (7.2). The first part is of the root binding terms, the second of the root
/// instance.
pub struct Request {
    /// With the request's offset (3.4).
    pub instant: Date,
    pub parts: Vec<Part>,
}
