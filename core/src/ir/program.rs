//! Expressions in a table, and programs.
//!
//! An expression is a node whose parts are ids of earlier nodes, so an id is greater than the ids
//! of its parts. The table is hash-consed: an expression is found before it is added, so two ids
//! are equal exactly when the expressions are.

use crate::ir::syntax::{
    same_direction, same_elem, same_ids, same_op, same_ty, Direction, Elem, Op, Ty,
};
use crate::math::naturals;
use crate::math::rationals::Rational;

/// A factor of a unit: the instance expression, the measure, the unit and the exponent.
pub struct Factor {
    pub instance: usize,
    pub measure: usize,
    pub unit: usize,
    pub exponent: i64,
}

/// An argument of an application: the label of the member it binds and its expression.
pub struct Argument {
    pub label: usize,
    pub expr: usize,
}

/// A branch of a `choose`: its condition and its value.
pub struct Branch {
    pub condition: usize,
    pub value: usize,
}

/// An expression. A binder is read by its position among the binders in scope.
pub enum Node {
    Boolean(bool),
    Number(Rational),
    /// The code points of a text.
    Text(Vec<u32>),
    /// The external value of the member with this label, and its fallback.
    Given(usize, Option<usize>),
    SelfInstance,
    Name(usize),
    Binder(usize),
    /// The operand, the label, the definitions the operand may be an instance of, the type.
    Project(usize, usize, Vec<usize>, Ty),
    /// The definition, the name, the arguments.
    Apply(usize, usize, Vec<Argument>),
    Unit(Vec<Factor>),
    Prim(Op, Vec<usize>),
    Range(usize, usize),
    Lower(usize),
    Upper(usize),
    Member(usize, usize),
    And(Vec<usize>),
    Or(Vec<usize>),
    /// The default, the branches in order, the type.
    Choose(usize, Vec<Branch>, Ty),
    /// The goal, the arguments, the type.
    Violate(usize, Vec<usize>, Ty),
    List(Vec<usize>, Elem),
    Append(usize, usize),
    Map(usize, usize),
    Filter(usize, usize),
    Sort(usize, usize, Direction),
    Find(usize, usize),
    Any(usize, usize),
    All(usize, usize),
    Sum(usize, usize, Elem),
    Product(usize, usize),
    Top(usize, usize),
    First(usize),
    Last(usize),
    Unique(usize),
    Index(usize),
    Lookup(usize, Vec<usize>),
    /// The size of a unit of a measure in the instance of the frame.
    SizeOf(usize, usize),
}

fn same_words(a: &[u32], b: &[u32]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        same = a[i] == b[i];
        i += 1;
    }
    same
}

fn same_option(a: Option<usize>, b: Option<usize>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => x == y,
        _ => false,
    }
}

fn same_arguments(a: &[Argument], b: &[Argument]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        same = a[i].label == b[i].label && a[i].expr == b[i].expr;
        i += 1;
    }
    same
}

fn same_factors(a: &[Factor], b: &[Factor]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        same = a[i].instance == b[i].instance
            && a[i].measure == b[i].measure
            && a[i].unit == b[i].unit
            && a[i].exponent == b[i].exponent;
        i += 1;
    }
    same
}

fn same_branches(a: &[Branch], b: &[Branch]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        same = a[i].condition == b[i].condition && a[i].value == b[i].value;
        i += 1;
    }
    same
}

/// Two well formed numbers are equal when their fields are: the representation is canonical.
pub fn same_rational(x: &Rational, y: &Rational) -> bool {
    x.negative == y.negative
        && naturals::same(&x.numerator, &y.numerator)
        && naturals::same(&x.denominator, &y.denominator)
}

/// Two expressions are equal when they are of one form with the same fields; the parts are ids.
pub fn same_node(a: &Node, b: &Node) -> bool {
    match (a, b) {
        (Node::Boolean(x), Node::Boolean(y)) => x == y,
        (Node::Number(x), Node::Number(y)) => same_rational(x, y),
        (Node::Text(x), Node::Text(y)) => same_words(x, y),
        (Node::Given(l, f), Node::Given(m, g)) => l == m && same_option(*f, *g),
        (Node::SelfInstance, Node::SelfInstance) => true,
        (Node::Name(x), Node::Name(y)) => x == y,
        (Node::Binder(x), Node::Binder(y)) => x == y,
        (Node::Project(e, l, s, t), Node::Project(f, m, r, u)) => {
            e == f && l == m && same_ids(s, r) && same_ty(t, u)
        }
        (Node::Apply(d, n, x), Node::Apply(f, m, y)) => d == f && n == m && same_arguments(x, y),
        (Node::Unit(x), Node::Unit(y)) => same_factors(x, y),
        (Node::Prim(o, x), Node::Prim(p, y)) => same_op(*o, *p) && same_ids(x, y),
        (Node::Range(a1, b1), Node::Range(a2, b2)) => a1 == a2 && b1 == b2,
        (Node::Lower(x), Node::Lower(y)) => x == y,
        (Node::Upper(x), Node::Upper(y)) => x == y,
        (Node::Member(a1, b1), Node::Member(a2, b2)) => a1 == a2 && b1 == b2,
        (Node::And(x), Node::And(y)) => same_ids(x, y),
        (Node::Or(x), Node::Or(y)) => same_ids(x, y),
        (Node::Choose(d, x, t), Node::Choose(e, y, u)) => {
            d == e && same_branches(x, y) && same_ty(t, u)
        }
        (Node::Violate(g, x, t), Node::Violate(h, y, u)) => {
            g == h && same_ids(x, y) && same_ty(t, u)
        }
        (Node::List(x, t), Node::List(y, u)) => same_ids(x, y) && same_elem(t, u),
        (Node::Append(a1, b1), Node::Append(a2, b2)) => a1 == a2 && b1 == b2,
        (Node::Map(a1, b1), Node::Map(a2, b2)) => a1 == a2 && b1 == b2,
        (Node::Filter(a1, b1), Node::Filter(a2, b2)) => a1 == a2 && b1 == b2,
        (Node::Sort(a1, b1, d1), Node::Sort(a2, b2, d2)) => {
            a1 == a2 && b1 == b2 && same_direction(*d1, *d2)
        }
        (Node::Find(a1, b1), Node::Find(a2, b2)) => a1 == a2 && b1 == b2,
        (Node::Any(a1, b1), Node::Any(a2, b2)) => a1 == a2 && b1 == b2,
        (Node::All(a1, b1), Node::All(a2, b2)) => a1 == a2 && b1 == b2,
        (Node::Sum(a1, b1, t), Node::Sum(a2, b2, u)) => a1 == a2 && b1 == b2 && same_elem(t, u),
        (Node::Product(a1, b1), Node::Product(a2, b2)) => a1 == a2 && b1 == b2,
        (Node::Top(a1, b1), Node::Top(a2, b2)) => a1 == a2 && b1 == b2,
        (Node::First(x), Node::First(y)) => x == y,
        (Node::Last(x), Node::Last(y)) => x == y,
        (Node::Unique(x), Node::Unique(y)) => x == y,
        (Node::Index(x), Node::Index(y)) => x == y,
        (Node::Lookup(t, x), Node::Lookup(u, y)) => t == u && same_ids(x, y),
        (Node::SizeOf(a1, b1), Node::SizeOf(a2, b2)) => a1 == a2 && b1 == b2,
        _ => false,
    }
}

/// The table of the expressions of a program: every part of a node is the id of an earlier node.
pub struct Exprs {
    pub nodes: Vec<Node>,
}

impl Exprs {
    pub fn new() -> Exprs {
        Exprs { nodes: Vec::new() }
    }

    /// The id of an expression that the table has.
    pub fn find(&self, node: &Node) -> Option<usize> {
        let mut found = None;
        let mut i = 0;
        while found.is_none() && i < self.nodes.len() {
            if same_node(&self.nodes[i], node) {
                found = Some(i);
            }
            i += 1;
        }
        found
    }

    /// The id of an expression, which is added when the table has none equal to it. Its parts
    /// must be ids of the table.
    pub fn intern(&mut self, node: Node) -> usize {
        match self.find(&node) {
            Some(id) => id,
            None => {
                self.nodes.push(node);
                self.nodes.len() - 1
            }
        }
    }
}

impl Default for Exprs {
    fn default() -> Exprs {
        Exprs::new()
    }
}

/// A member: a label, a declared type, the member it is about, and its expression.
pub struct Member {
    pub label: usize,
    pub ty: Ty,
    pub about: usize,
    pub expr: usize,
}

/// A row of a table of units: the name of the unit, and its size.
pub struct UnitRow {
    pub name: usize,
    pub size: usize,
}

/// The table of a measure that a definition holds.
pub struct Table {
    pub measure: usize,
    pub rows: Vec<UnitRow>,
}

/// A definition: its members, the labels of the members that are its key, in order, and its tables.
pub struct Definition {
    pub members: Vec<Member>,
    pub key: Vec<usize>,
    pub tables: Vec<Table>,
}

/// A measure of the program: one with a dimension of its own, or one derived from measures,
/// each to a whole exponent.
pub enum MeasureDecl {
    Own,
    Derived(Vec<(usize, i64)>),
}

/// A program: its expressions, definitions, measures and the root definition.
pub struct Program {
    pub exprs: Exprs,
    pub definitions: Vec<Definition>,
    pub measures: Vec<MeasureDecl>,
    pub root: usize,
}
