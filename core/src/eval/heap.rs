//! The heap: one hash-consed table for the values, thunks, instances, frames, paths, subjects,
//! requirements and sources of an evaluation.
//!
//! A cell holds the ids of earlier cells only, so an id is greater than the ids it holds. A cell
//! is added only when no equal cell is there (`Heap::intern`), so two ids decode to equal Lean
//! values exactly when they are equal. Expressions are not in the heap: they are ids of the
//! program's table (`ir::program::Exprs`).

use crate::ir::syntax::{same_ids, same_meas, same_op, same_ty, Meas, Op, Ty};
use crate::math::orders::Order;
use crate::math::rationals::{self, Rational};

/// A part of a key.
#[derive(Clone, Copy)]
pub enum Seg {
    Label(usize),
    Application(usize),
    Position(usize),
}

/// A row of a table with keys: an instance and the parts of its key, as value ids.
pub struct Row {
    pub instance: usize,
    pub key: Vec<usize>,
}

/// What a binder is bound to: a thunk, its position in the list it is an element of, and the
/// expression of the list operator that binds it.
pub struct Bind {
    pub thunk: usize,
    pub position: usize,
    pub operator: usize,
}

/// An argument of an instance: the label of the member it binds and a thunk.
pub struct Arg {
    pub label: usize,
    pub thunk: usize,
}

/// A list element that encloses a violation: the list operator that binds it and its position.
pub struct Enclosing {
    pub operator: usize,
    pub position: usize,
}

/// The requirements a source does not meet.
pub enum Req {
    Present,
    Shape(Ty),
    DivisorNotZero,
    StepPositive(usize),
    InsideDomain(Op, Vec<usize>),
    WithinExactLimit(Op),
    PrecisionEnough(Op, Vec<usize>),
    ScalePositive(usize, usize, Rational),
    ListNotEmpty,
    CountWhole(usize),
    Match(Vec<usize>),
    KeyContainsValue(usize),
    KeysDistinct(Vec<usize>, Vec<usize>),
    Stated(usize, Vec<usize>),
}

/// A cell of the heap.
pub enum Cell {
    /// The empty key, always the cell 0.
    PathEnd,
    /// A key and a part after it.
    PathPush(usize, Seg),
    Bool(bool),
    Num(Rational),
    /// An amount of a measure.
    Amount(Rational, Meas),
    Text(Vec<u32>),
    Range(usize, usize),
    /// A list: thunk ids.
    List(Vec<usize>),
    /// An instance value: an instance id.
    Inst(usize),
    Keyed(Vec<Row>),
    /// A ready thunk: a value id.
    Ready(usize),
    /// A thunk that is an expression of the program in a frame.
    Pending(usize, usize),
    /// An instance: the definition, the path, the arguments.
    Instance(usize, usize, Vec<Arg>),
    /// A frame: the instance, the binders (nearest first), the owner member.
    Frame(usize, Vec<Bind>, Option<usize>),
    /// A subject: the path, the member, the enclosing list elements (nearest first).
    Subject(usize, Option<usize>, Vec<Enclosing>),
    /// A source: a subject id and a requirement.
    Source(usize, Req),
}

fn same_option(a: Option<usize>, b: Option<usize>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => x == y,
        _ => false,
    }
}

fn same_seg(a: Seg, b: Seg) -> bool {
    match (a, b) {
        (Seg::Label(x), Seg::Label(y)) => x == y,
        (Seg::Application(x), Seg::Application(y)) => x == y,
        (Seg::Position(x), Seg::Position(y)) => x == y,
        _ => false,
    }
}

fn same_number(a: &Rational, b: &Rational) -> bool {
    matches!(rationals::compare(a, b), Order::Equal)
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

fn same_rows(a: &[Row], b: &[Row]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        same = a[i].instance == b[i].instance && same_ids(&a[i].key, &b[i].key);
        i += 1;
    }
    same
}

fn same_args(a: &[Arg], b: &[Arg]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        same = a[i].label == b[i].label && a[i].thunk == b[i].thunk;
        i += 1;
    }
    same
}

fn same_binds(a: &[Bind], b: &[Bind]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        same = a[i].thunk == b[i].thunk
            && a[i].position == b[i].position
            && a[i].operator == b[i].operator;
        i += 1;
    }
    same
}

fn same_enclosing(a: &[Enclosing], b: &[Enclosing]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        same = a[i].operator == b[i].operator && a[i].position == b[i].position;
        i += 1;
    }
    same
}

/// Two requirements are equal.
pub fn same_req(a: &Req, b: &Req) -> bool {
    match (a, b) {
        (Req::Present, Req::Present) => true,
        (Req::Shape(x), Req::Shape(y)) => same_ty(x, y),
        (Req::DivisorNotZero, Req::DivisorNotZero) => true,
        (Req::StepPositive(x), Req::StepPositive(y)) => x == y,
        (Req::InsideDomain(o, x), Req::InsideDomain(p, y)) => same_op(*o, *p) && same_ids(x, y),
        (Req::WithinExactLimit(o), Req::WithinExactLimit(p)) => same_op(*o, *p),
        (Req::PrecisionEnough(o, x), Req::PrecisionEnough(p, y)) => {
            same_op(*o, *p) && same_ids(x, y)
        }
        (Req::ScalePositive(m, u, q), Req::ScalePositive(n, v, r)) => {
            m == n && u == v && same_number(q, r)
        }
        (Req::ListNotEmpty, Req::ListNotEmpty) => true,
        (Req::CountWhole(x), Req::CountWhole(y)) => x == y,
        (Req::Match(x), Req::Match(y)) => same_ids(x, y),
        (Req::KeyContainsValue(x), Req::KeyContainsValue(y)) => x == y,
        (Req::KeysDistinct(x, y), Req::KeysDistinct(z, w)) => same_ids(x, z) && same_ids(y, w),
        (Req::Stated(g, x), Req::Stated(h, y)) => g == h && same_ids(x, y),
        _ => false,
    }
}

/// Two cells are equal: of one form with equal fields (the ids they hold being equal).
pub fn same_cell(a: &Cell, b: &Cell) -> bool {
    match (a, b) {
        (Cell::PathEnd, Cell::PathEnd) => true,
        (Cell::PathPush(p, s), Cell::PathPush(q, t)) => p == q && same_seg(*s, *t),
        (Cell::Bool(x), Cell::Bool(y)) => x == y,
        (Cell::Num(x), Cell::Num(y)) => same_number(x, y),
        (Cell::Amount(x, m), Cell::Amount(y, n)) => same_number(x, y) && same_meas(m, n),
        (Cell::Text(x), Cell::Text(y)) => same_words(x, y),
        (Cell::Range(a1, b1), Cell::Range(a2, b2)) => a1 == a2 && b1 == b2,
        (Cell::List(x), Cell::List(y)) => same_ids(x, y),
        (Cell::Inst(x), Cell::Inst(y)) => x == y,
        (Cell::Keyed(x), Cell::Keyed(y)) => same_rows(x, y),
        (Cell::Ready(x), Cell::Ready(y)) => x == y,
        (Cell::Pending(e, f), Cell::Pending(g, h)) => e == g && f == h,
        (Cell::Instance(d, p, x), Cell::Instance(e, q, y)) => d == e && p == q && same_args(x, y),
        (Cell::Frame(i, x, o), Cell::Frame(j, y, p)) => {
            i == j && same_binds(x, y) && same_option(*o, *p)
        }
        (Cell::Subject(p, m, x), Cell::Subject(q, n, y)) => {
            p == q && same_option(*m, *n) && same_enclosing(x, y)
        }
        (Cell::Source(s, r), Cell::Source(t, q)) => s == t && same_req(r, q),
        _ => false,
    }
}

/// The heap of an evaluation.
pub struct Heap {
    pub cells: Vec<Cell>,
}

impl Heap {
    /// A heap with the empty key as its cell 0.
    pub fn new() -> Heap {
        let mut heap = Heap { cells: Vec::new() };
        heap.cells.push(Cell::PathEnd);
        heap
    }

    /// The id of a cell that the heap has.
    pub fn find(&self, cell: &Cell) -> Option<usize> {
        let mut found = None;
        let mut i = 0;
        while found.is_none() && i < self.cells.len() {
            if same_cell(&self.cells[i], cell) {
                found = Some(i);
            }
            i += 1;
        }
        found
    }

    /// The id of a cell, which is added when the heap has none equal to it. What it holds must
    /// be ids of the heap.
    pub fn intern(&mut self, cell: Cell) -> usize {
        match self.find(&cell) {
            Some(id) => id,
            None => {
                self.cells.push(cell);
                self.cells.len() - 1
            }
        }
    }
}

impl Default for Heap {
    fn default() -> Heap {
        Heap::new()
    }
}
