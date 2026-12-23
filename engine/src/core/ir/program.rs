//! Expressions in a table, and programs.
//!
//! An expression is a node whose parts are ids of earlier nodes, so an id is greater than the ids
//! of its parts. The table is hash-consed: an expression is found before it is added, so two ids
//! are equal exactly when the expressions are. It is found through an index with open addressing
//! on the hash of a node (`hash_node`), the fixed hash of the heap, so a search compares a node
//! with the nodes of one run of slots only.

use crate::eval::heap::{
    empty_slot, mix, mix_ids, mix_number, mix_option, mix_words, number_draft,
};
use crate::eval::storage::{clear_slots, grown_count, reserve, reserve_index, Stop, Storage};
use crate::ir::syntax::{
    same_direction, same_elem, same_ids, same_op, same_ty, Direction, Elem, Op, Ty,
};
use crate::math::rationals::{self, Rational};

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
    /// Whether the operand has a violation made up entirely of final sources.
    IsVeto(usize),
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
    rationals::same(x, y)
}

/// Two expressions are equal when they are of one form with the same fields; the parts are ids.
pub fn same_node(a: &Node, b: &Node) -> bool {
    match (a, b) {
        (Node::Boolean(x), Node::Boolean(y)) => *x == *y,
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
        (Node::IsVeto(x), Node::IsVeto(y)) => x == y,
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

/// The hash of the arguments of an application.
fn mix_arguments(h: usize, a: &[Argument]) -> usize {
    let mut r = mix(h, a.len());
    let mut i = 0;
    while i < a.len() {
        r = mix(mix(r, a[i].label), a[i].expr);
        i += 1;
    }
    r
}

/// The hash of the factors of a unit.
fn mix_factors(h: usize, a: &[Factor]) -> usize {
    let mut r = mix(h, a.len());
    let mut i = 0;
    while i < a.len() {
        r = mix(
            mix(mix(mix(r, a[i].instance), a[i].measure), a[i].unit),
            a[i].exponent as usize,
        );
        i += 1;
    }
    r
}

/// The hash of the branches of a `choose`.
fn mix_branches(h: usize, a: &[Branch]) -> usize {
    let mut r = mix(h, a.len());
    let mut i = 0;
    while i < a.len() {
        r = mix(mix(r, a[i].condition), a[i].value);
        i += 1;
    }
    r
}

/// The hash of a node: a function of the fields that `same_node` compares, so equal nodes share
/// it. Types, element types, operators and directions are left out (equal nodes still share the
/// hash), so no type is walked. It does not depend on addresses.
pub fn hash_node(node: &Node) -> usize {
    let h = 2166136261;
    match node {
        Node::Boolean(b) => mix(mix(h, 1), *b as usize),
        Node::Number(q) => mix_number(mix(h, 2), number_draft(q)),
        Node::Text(w) => mix_words(mix(h, 3), w),
        Node::Given(l, f) => mix_option(mix(mix(h, 4), *l), *f),
        Node::SelfInstance => mix(h, 5),
        Node::Name(x) => mix(mix(h, 6), *x),
        Node::Binder(x) => mix(mix(h, 7), *x),
        Node::Project(e, l, s, _) => mix_ids(mix(mix(mix(h, 8), *e), *l), s),
        Node::Apply(d, n, x) => mix_arguments(mix(mix(mix(h, 9), *d), *n), x),
        Node::Unit(x) => mix_factors(mix(h, 10), x),
        Node::Prim(_, x) => mix_ids(mix(h, 11), x),
        Node::Range(a, b) => mix(mix(mix(h, 12), *a), *b),
        Node::Lower(x) => mix(mix(h, 13), *x),
        Node::Upper(x) => mix(mix(h, 14), *x),
        Node::Member(a, b) => mix(mix(mix(h, 15), *a), *b),
        Node::And(x) => mix_ids(mix(h, 16), x),
        Node::Or(x) => mix_ids(mix(h, 17), x),
        Node::Choose(d, x, _) => mix_branches(mix(mix(h, 18), *d), x),
        Node::Violate(g, x, _) => mix_ids(mix(mix(h, 19), *g), x),
        Node::List(x, _) => mix_ids(mix(h, 20), x),
        Node::Append(a, b) => mix(mix(mix(h, 21), *a), *b),
        Node::Map(a, b) => mix(mix(mix(h, 22), *a), *b),
        Node::Filter(a, b) => mix(mix(mix(h, 23), *a), *b),
        Node::Sort(a, b, _) => mix(mix(mix(h, 24), *a), *b),
        Node::Find(a, b) => mix(mix(mix(h, 25), *a), *b),
        Node::Any(a, b) => mix(mix(mix(h, 26), *a), *b),
        Node::All(a, b) => mix(mix(mix(h, 27), *a), *b),
        Node::Sum(a, b, _) => mix(mix(mix(h, 28), *a), *b),
        Node::Product(a, b) => mix(mix(mix(h, 29), *a), *b),
        Node::Top(a, b) => mix(mix(mix(h, 30), *a), *b),
        Node::First(x) => mix(mix(h, 31), *x),
        Node::Last(x) => mix(mix(h, 32), *x),
        Node::Unique(x) => mix(mix(h, 33), *x),
        Node::Index(x) => mix(mix(h, 34), *x),
        Node::Lookup(t, x) => mix_ids(mix(mix(h, 35), *t), x),
        Node::SizeOf(a, b) => mix(mix(mix(h, 36), *a), *b),
        Node::IsVeto(x) => mix(mix(h, 37), *x),
    }
}

/// The table of the expressions of a program: every part of a node is the id of an earlier node.
/// The index has open addressing: a slot holds none (0) or an id plus one, and the id of every
/// node is in the run of slots from the slot of its hash.
pub struct Exprs {
    pub nodes: Vec<Node>,
    pub slots: Vec<usize>,
}

impl Exprs {
    pub fn new() -> Exprs {
        Exprs {
            nodes: Vec::new(),
            slots: vec![0; 16],
        }
    }

    /// The id of an expression that the table has.
    pub fn find(&self, node: &Node) -> Option<usize> {
        let n = self.slots.len();
        let mut k = hash_node(node) % n;
        let mut found = None;
        let mut steps = 0;
        while found.is_none() && steps < n && self.slots[k] != 0 {
            let id = self.slots[k] - 1;
            if same_node(&self.nodes[id], node) {
                found = Some(id);
            }
            k = if k + 1 == n { 0 } else { k + 1 };
            steps += 1;
        }
        found
    }

    fn grow(&mut self) {
        self.reindex(vec![0; grown_count(self.slots.len())]);
    }

    fn reindex(&mut self, mut slots: Vec<usize>) {
        let mut i = 0;
        while i < self.nodes.len() {
            let k = empty_slot(&slots, hash_node(&self.nodes[i]));
            slots[k] = i + 1;
            i += 1;
        }
        self.slots = slots;
    }

    /// The id of an expression, which is added when the table has none equal to it. Its parts
    /// must be ids of the table.
    pub fn intern(&mut self, node: Node) -> usize {
        match self.find(&node) {
            Some(id) => id,
            None => {
                if self.nodes.len() + 1 > self.slots.len() / 2 {
                    self.grow();
                }
                self.insert_new(node)
            }
        }
    }

    fn insert_new(&mut self, node: Node) -> usize {
        let h = hash_node(&node);
        self.nodes.push(node);
        let id = self.nodes.len() - 1;
        let k = empty_slot(&self.slots, h);
        self.slots[k] = id + 1;
        id
    }

    /// Check both buffers before publishing a new id. Hits require no storage.
    pub(crate) fn try_intern<M: Storage>(
        &mut self,
        node: Node,
        host: &mut M,
    ) -> Result<usize, Stop> {
        if let Some(id) = self.find(&node) {
            return Ok(id);
        }
        let index = self.nodes.len();
        reserve_index(host, &mut self.nodes, index)?;
        if index + 1 > self.slots.len() / 2 {
            let count = grown_count(self.slots.len());
            let mut slots = Vec::new();
            reserve(host, &mut slots, count)?;
            self.reindex(clear_slots(slots, count));
        }
        Ok(self.insert_new(node))
    }
}

impl Default for Exprs {
    fn default() -> Exprs {
        Exprs::new()
    }
}

/// A member: a label, a declared type, the member it is about, and its expression.
pub struct Member {
    /// Each supplied row captures a local member of this list owner.
    /// Pairs are (row input label, owner member label) in declaration order.
    pub row_arguments: Vec<(usize, usize)>,
    pub label: usize,
    pub ty: Ty,
    pub about: usize,
    pub expr: usize,
}

impl Member {
    /// Check the preceding bindings during admission, or all bindings at intake.
    pub(crate) fn binds_before(&self, label: usize, end: usize) -> bool {
        let mut found = false;
        let mut i = 0;
        while !found && i < end {
            found = self.row_arguments[i].0 == label;
            i += 1;
        }
        found
    }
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

#[cfg(test)]
mod tests {
    use super::{same_node, Exprs, Node};
    use crate::ir::syntax::{Elem, Op};
    use crate::math::rationals;

    /// The linear search that `find` was: the first node equal to the node.
    fn find_by_search(nodes: &[Node], node: &Node) -> Option<usize> {
        let mut found = None;
        let mut i = 0;
        while found.is_none() && i < nodes.len() {
            if same_node(&nodes[i], node) {
                found = Some(i);
            }
            i += 1;
        }
        found
    }

    /// A node made from a seed, whose parts are ids below `n` (none when `n` is 0).
    fn node(seed: u64, n: usize) -> Node {
        let a = (seed >> 8) as usize % (n + 1);
        let b = (seed >> 24) as usize % (n + 1);
        let c = (seed >> 40) as i64 % 7;
        match seed % 8 {
            0 => Node::Number(rationals::from_i64(c - 3)),
            1 => Node::Name(a % 5),
            2 => Node::Text(vec![(c as u32) % 3, 7]),
            3 if n > 0 => Node::Prim(Op::Add, vec![a % n, b % n]),
            4 if n > 0 => Node::List(vec![a % n], Elem::Number),
            5 if n > 0 => Node::Sum(a % n, b % n, Elem::Number),
            6 => Node::Given(a % 3, if c > 3 { Some(b % (n + 1)) } else { None }),
            _ => Node::Boolean(c > 2),
        }
    }

    #[test]
    fn intern_through_the_index_gives_the_ids_of_the_search() {
        let mut exprs = Exprs::new();
        let mut seed: u64 = 88172645463325252;
        let mut k = 0;
        while k < 20000 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let n = exprs.nodes.len();
            let expected = match find_by_search(&exprs.nodes, &node(seed, n)) {
                Some(id) => id,
                None => n,
            };
            assert_eq!(
                exprs.find(&node(seed, n)),
                find_by_search(&exprs.nodes, &node(seed, n))
            );
            assert_eq!(exprs.intern(node(seed, n)), expected);
            k += 1;
        }
        assert!(exprs.nodes.len() > 1000);
    }
}
