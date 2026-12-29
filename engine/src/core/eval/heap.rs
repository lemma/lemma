//! The heap: one hash-consed table for the values, thunks, instances, frames, paths, subjects,
//! requirements and sources of an evaluation.
//!
//! A cell has a fixed size. It holds the ids of earlier cells, so an id is greater than the ids it
//! holds, and ranges (`Span`) of the arrays of the heap, which hold what has a variable length.
//! An array is a list of chunks, and a range lies in one chunk: a cell has at most one range in
//! each array. Violations can share the same source ids. New ranges go at the end of the last
//! chunk when they fit there, or into a new chunk. A frame is a chain of cells, one
//! for each binder, nearest first.
//!
//! A cell is added only when no equal cell is there (`Heap::intern`), so two ids decode to equal
//! Lean values exactly when they are equal. What a cell is made from is a `Draft`, which holds
//! its variable parts as slices; `view` reads a cell of the heap as one. The index of the heap
//! is a table with open addressing on the hash of a draft (`hash_draft`), so interning compares a
//! draft with the cells of one run of slots only. Expressions are not in the heap: they are ids
//! of the program's table (`ir::program::Exprs`).

use crate::eval::copies::copy_ty;
use crate::eval::keyed::KeyedIndex;
use crate::eval::storage::{clear_slots, grown_count, reserve, reserve_index, Stop, Storage};
use crate::eval::table::KeyTable;
use crate::ir::syntax::{same_dimension, same_ids, same_op, same_ty, Meas, Op, Ty};
use crate::math::naturals;
use crate::math::rationals::{Parts, Rational, Small};

/// A part of a key.
#[derive(Clone, Copy)]
pub enum Seg {
    Label(usize),
    Application(usize),
    Position(usize),
}

/// A range of an array of the heap: a chunk, a start in it and a length.
#[derive(Clone, Copy)]
pub struct Span {
    pub chunk: usize,
    pub start: usize,
    pub len: usize,
}

/// The number of a cell: the small form, or the sign of the large form and the range of its
/// limbs in the words, the limbs of the numerator (as many as the last field) and then those of
/// the denominator.
#[derive(Clone, Copy)]
pub enum Number {
    Small(Small),
    Large(bool, Span, usize),
}

/// The measure of an amount in a cell: a ratio, or the range of its dimension in the dimensions.
#[derive(Clone, Copy)]
pub enum Measure {
    Ratio,
    Dimension(Span),
}

/// A row of a table with keys: an instance and the start and the length of the parts of its key
/// in the values of the table.
#[derive(Clone, Copy)]
pub struct Row {
    pub instance: usize,
    pub key_start: usize,
    pub key_len: usize,
}

/// What a binder is bound to: a thunk, its position in the list it is an element of, and the
/// expression of the list operator that binds it.
#[derive(Clone, Copy)]
pub struct Bind {
    pub thunk: usize,
    pub position: usize,
    pub operator: usize,
}

/// An argument of an instance: the label of the member it binds and a thunk.
#[derive(Clone, Copy)]
pub struct Arg {
    pub label: usize,
    pub thunk: usize,
}

/// A list element that encloses a violation: the list operator that binds it and its position.
#[derive(Clone, Copy)]
pub struct Enclosing {
    pub operator: usize,
    pub position: usize,
}

/// The requirement of a source cell; its lists of ids are ranges of the ids, and the type of
/// `Shape` is an index of the types of the heap.
#[derive(Clone, Copy)]
pub enum Req {
    Present,
    Shape(usize),
    DivisorNotZero,
    StepPositive(usize),
    InsideDomain(Op, Span),
    WithinExactLimit(Op),
    PrecisionEnough(Op, Span),
    ScalePositive(usize, usize, Number),
    ListNotEmpty,
    CountWhole(usize),
    Match(Span),
    KeyContainsValue(usize),
    /// The key of a row that conflicts with the key of another row.
    KeysDistinct(Span),
    Stated(usize, Span),
}

/// A requirement that a rule raises, before it is a cell.
pub enum Requirement {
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
    KeysDistinct(Vec<usize>),
    Stated(usize, Vec<usize>),
}

/// A cell of the heap.
#[derive(Clone, Copy)]
pub enum Cell {
    /// The empty key, always the cell 0.
    PathEnd,
    /// A key and a part after it.
    PathPush(usize, Seg),
    Bool(bool),
    Num(Number),
    /// An amount of a measure.
    Amount(Number, Measure),
    Text(Span),
    Range(usize, usize),
    /// A list: a range of thunk ids.
    List(Span),
    /// An instance value: an instance id.
    Inst(usize),
    /// A table with keys: the range of its rows and the range of its values (the ids that the
    /// keys of the rows are in).
    Keyed(Span, Span),
    /// A ready thunk: a value id.
    Ready(usize),
    /// A thunk that is an expression of the program in a frame.
    Pending(usize, usize),
    /// An instance: the definition, the path, the arguments.
    Instance(usize, usize, Span),
    /// A frame without binders: the instance, the owner member.
    FrameRoot(usize, Option<usize>),
    /// A frame with binders: the instance, the owner member, the nearest binder and the frame of
    /// the binders after it.
    Frame(usize, Option<usize>, Bind, usize),
    /// A subject: the path, the member, the enclosing list elements (nearest first).
    Subject(usize, Option<usize>, Span),
    /// A source: a subject id and a requirement.
    Source(usize, Req),
    /// The sources of a violation: a range of source ids, in the order they were first read,
    /// without duplicates and not none.
    Violation(Span),
}

/// A number with its limbs as slices.
#[derive(Clone, Copy)]
pub enum NumberDraft<'a> {
    Small(Small),
    Large(bool, &'a [u32], &'a [u32]),
}

/// A measure with its dimension as a slice.
#[derive(Clone, Copy)]
pub enum MeasDraft<'a> {
    Ratio,
    Dimension(&'a [(usize, i64)]),
}

/// A requirement with its lists as slices.
#[derive(Clone, Copy)]
pub enum ReqDraft<'a> {
    Present,
    Shape(&'a Ty),
    DivisorNotZero,
    StepPositive(usize),
    InsideDomain(Op, &'a [usize]),
    WithinExactLimit(Op),
    PrecisionEnough(Op, &'a [usize]),
    ScalePositive(usize, usize, NumberDraft<'a>),
    ListNotEmpty,
    CountWhole(usize),
    Match(&'a [usize]),
    KeyContainsValue(usize),
    KeysDistinct(&'a [usize]),
    Stated(usize, &'a [usize]),
}

/// What a cell is made from: a cell with its variable parts as slices.
#[derive(Clone, Copy)]
pub enum Draft<'a> {
    PathEnd,
    PathPush(usize, Seg),
    Bool(bool),
    Num(NumberDraft<'a>),
    Amount(NumberDraft<'a>, MeasDraft<'a>),
    Text(&'a [u32]),
    Range(usize, usize),
    List(&'a [usize]),
    Inst(usize),
    /// The rows (with the starts of their keys in the values) and the values.
    Keyed(&'a [Row], &'a [usize]),
    Ready(usize),
    Pending(usize, usize),
    Instance(usize, usize, &'a [Arg]),
    FrameRoot(usize, Option<usize>),
    Frame(usize, Option<usize>, Bind, usize),
    Subject(usize, Option<usize>, &'a [Enclosing]),
    Source(usize, ReqDraft<'a>),
    Violation(&'a [usize]),
}

/// The draft of a number.
pub fn number_draft(q: &Rational) -> NumberDraft<'_> {
    match q {
        Rational::Small(s) => NumberDraft::Small(*s),
        Rational::Large(p) => {
            NumberDraft::Large(p.negative, &p.numerator.limbs, &p.denominator.limbs)
        }
    }
}

/// The draft of a requirement.
pub fn req_draft(r: &Requirement) -> ReqDraft<'_> {
    match r {
        Requirement::Present => ReqDraft::Present,
        Requirement::Shape(t) => ReqDraft::Shape(t),
        Requirement::DivisorNotZero => ReqDraft::DivisorNotZero,
        Requirement::StepPositive(v) => ReqDraft::StepPositive(*v),
        Requirement::InsideDomain(op, vs) => ReqDraft::InsideDomain(*op, vs),
        Requirement::WithinExactLimit(op) => ReqDraft::WithinExactLimit(*op),
        Requirement::PrecisionEnough(op, vs) => ReqDraft::PrecisionEnough(*op, vs),
        Requirement::ScalePositive(m, u, q) => ReqDraft::ScalePositive(*m, *u, number_draft(q)),
        Requirement::ListNotEmpty => ReqDraft::ListNotEmpty,
        Requirement::CountWhole(v) => ReqDraft::CountWhole(*v),
        Requirement::Match(vs) => ReqDraft::Match(vs),
        Requirement::KeyContainsValue(v) => ReqDraft::KeyContainsValue(*v),
        Requirement::KeysDistinct(k) => ReqDraft::KeysDistinct(k),
        Requirement::Stated(g, vs) => ReqDraft::Stated(*g, vs),
    }
}

fn same_option(a: Option<usize>, b: Option<usize>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => x == y,
        _ => false,
    }
}

/// Two parts of a key are equal.
pub fn same_seg(a: Seg, b: Seg) -> bool {
    match (a, b) {
        (Seg::Label(x), Seg::Label(y)) => x == y,
        (Seg::Application(x), Seg::Application(y)) => x == y,
        (Seg::Position(x), Seg::Position(y)) => x == y,
        _ => false,
    }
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
        same = a[i].instance == b[i].instance
            && a[i].key_start == b[i].key_start
            && a[i].key_len == b[i].key_len;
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

fn same_enclosing(a: &[Enclosing], b: &[Enclosing]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        same = a[i].operator == b[i].operator && a[i].position == b[i].position;
        i += 1;
    }
    same
}

fn same_bind(a: Bind, b: Bind) -> bool {
    a.thunk == b.thunk && a.position == b.position && a.operator == b.operator
}

/// Two numbers are equal: their representations are, since each number has one.
fn same_number(a: NumberDraft, b: NumberDraft) -> bool {
    match (a, b) {
        (NumberDraft::Small(x), NumberDraft::Small(y)) => {
            x.numerator == y.numerator && x.denominator == y.denominator
        }
        (NumberDraft::Large(s, n, d), NumberDraft::Large(t, m, e)) => {
            s == t && same_words(n, m) && same_words(d, e)
        }
        _ => false,
    }
}

fn same_measure(a: MeasDraft, b: MeasDraft) -> bool {
    match (a, b) {
        (MeasDraft::Ratio, MeasDraft::Ratio) => true,
        (MeasDraft::Dimension(x), MeasDraft::Dimension(y)) => same_dimension(x, y),
        _ => false,
    }
}

/// Two requirements are equal.
fn same_req(a: ReqDraft, b: ReqDraft) -> bool {
    match (a, b) {
        (ReqDraft::Present, ReqDraft::Present) => true,
        (ReqDraft::Shape(x), ReqDraft::Shape(y)) => same_ty(x, y),
        (ReqDraft::DivisorNotZero, ReqDraft::DivisorNotZero) => true,
        (ReqDraft::StepPositive(x), ReqDraft::StepPositive(y)) => x == y,
        (ReqDraft::InsideDomain(o, x), ReqDraft::InsideDomain(p, y)) => {
            same_op(o, p) && same_ids(x, y)
        }
        (ReqDraft::WithinExactLimit(o), ReqDraft::WithinExactLimit(p)) => same_op(o, p),
        (ReqDraft::PrecisionEnough(o, x), ReqDraft::PrecisionEnough(p, y)) => {
            same_op(o, p) && same_ids(x, y)
        }
        (ReqDraft::ScalePositive(m, u, q), ReqDraft::ScalePositive(n, v, r)) => {
            m == n && u == v && same_number(q, r)
        }
        (ReqDraft::ListNotEmpty, ReqDraft::ListNotEmpty) => true,
        (ReqDraft::CountWhole(x), ReqDraft::CountWhole(y)) => x == y,
        (ReqDraft::Match(x), ReqDraft::Match(y)) => same_ids(x, y),
        (ReqDraft::KeyContainsValue(x), ReqDraft::KeyContainsValue(y)) => x == y,
        (ReqDraft::KeysDistinct(x), ReqDraft::KeysDistinct(y)) => same_ids(x, y),
        (ReqDraft::Stated(g, x), ReqDraft::Stated(h, y)) => g == h && same_ids(x, y),
        _ => false,
    }
}

/// Two drafts are equal: of one form with equal fields (the ids they hold being equal).
pub fn same_draft(a: Draft, b: Draft) -> bool {
    match (a, b) {
        (Draft::PathEnd, Draft::PathEnd) => true,
        (Draft::PathPush(p, s), Draft::PathPush(q, t)) => p == q && same_seg(s, t),
        (Draft::Bool(x), Draft::Bool(y)) => x == y,
        (Draft::Num(x), Draft::Num(y)) => same_number(x, y),
        (Draft::Amount(x, m), Draft::Amount(y, n)) => same_number(x, y) && same_measure(m, n),
        (Draft::Text(x), Draft::Text(y)) => same_words(x, y),
        (Draft::Range(a1, b1), Draft::Range(a2, b2)) => a1 == a2 && b1 == b2,
        (Draft::List(x), Draft::List(y)) => same_ids(x, y),
        (Draft::Inst(x), Draft::Inst(y)) => x == y,
        (Draft::Keyed(r, x), Draft::Keyed(s, y)) => same_rows(r, s) && same_ids(x, y),
        (Draft::Ready(x), Draft::Ready(y)) => x == y,
        (Draft::Pending(e, f), Draft::Pending(g, h)) => e == g && f == h,
        (Draft::Instance(d, p, x), Draft::Instance(e, q, y)) => d == e && p == q && same_args(x, y),
        (Draft::FrameRoot(i, o), Draft::FrameRoot(j, p)) => i == j && same_option(o, p),
        (Draft::Frame(i, o, b, f), Draft::Frame(j, p, c, g)) => {
            i == j && same_option(o, p) && same_bind(b, c) && f == g
        }
        (Draft::Subject(p, m, x), Draft::Subject(q, n, y)) => {
            p == q && same_option(m, n) && same_enclosing(x, y)
        }
        (Draft::Source(s, r), Draft::Source(t, q)) => s == t && same_req(r, q),
        (Draft::Violation(x), Draft::Violation(y)) => same_ids(x, y),
        _ => false,
    }
}

/// The multiplier of the hash (the prime of the 32-bit FNV hash).
const PRIME: usize = 16777619;

/// One more field in a hash.
pub fn mix(h: usize, x: usize) -> usize {
    (h ^ x).wrapping_mul(PRIME)
}

pub fn mix_option(h: usize, o: Option<usize>) -> usize {
    match o {
        None => mix(h, 0),
        Some(x) => mix(mix(h, 1), x),
    }
}

fn mix_seg(h: usize, s: Seg) -> usize {
    match s {
        Seg::Label(x) => mix(mix(h, 1), x),
        Seg::Application(x) => mix(mix(h, 2), x),
        Seg::Position(x) => mix(mix(h, 3), x),
    }
}

pub fn mix_ids(h: usize, a: &[usize]) -> usize {
    let mut r = mix(h, a.len());
    let mut i = 0;
    while i < a.len() {
        r = mix(r, a[i]);
        i += 1;
    }
    r
}

pub fn mix_words(h: usize, a: &[u32]) -> usize {
    let mut r = mix(h, a.len());
    let mut i = 0;
    while i < a.len() {
        r = mix(r, a[i] as usize);
        i += 1;
    }
    r
}

// Spread the high bits of integral multiples into the low bits used by the slot index.
fn hash_component(x: i128) -> usize {
    let bits = x as u128;
    let folded = (bits as u64) ^ ((bits >> 64) as u64).wrapping_mul(0x9e3779b97f4a7c15);
    // Use one salt per block so consecutive low bytes stay distinct.
    let product = (folded >> 8) as u128 * 0x9e3779b97f4a7c15;
    (product >> 64) as usize ^ folded as usize
}

pub fn mix_number(h: usize, x: NumberDraft) -> usize {
    match x {
        NumberDraft::Small(s) => mix(
            mix(mix(h, 1), hash_component(s.numerator)),
            hash_component(s.denominator),
        ),
        NumberDraft::Large(neg, n, d) => mix_words(mix_words(mix(mix(h, 2), neg as usize), n), d),
    }
}

fn mix_measure(h: usize, m: MeasDraft) -> usize {
    match m {
        MeasDraft::Ratio => mix(h, 1),
        MeasDraft::Dimension(d) => {
            let mut r = mix(mix(h, 2), d.len());
            let mut i = 0;
            while i < d.len() {
                r = mix(mix(r, d[i].0), d[i].1 as usize);
                i += 1;
            }
            r
        }
    }
}

fn mix_req(h: usize, r: ReqDraft) -> usize {
    match r {
        ReqDraft::Present => mix(h, 1),
        ReqDraft::Shape(_) => mix(h, 2),
        ReqDraft::DivisorNotZero => mix(h, 3),
        ReqDraft::StepPositive(v) => mix(mix(h, 4), v),
        ReqDraft::InsideDomain(_, vs) => mix_ids(mix(h, 5), vs),
        ReqDraft::WithinExactLimit(_) => mix(h, 6),
        ReqDraft::PrecisionEnough(_, vs) => mix_ids(mix(h, 7), vs),
        ReqDraft::ScalePositive(m, u, q) => mix_number(mix(mix(mix(h, 8), m), u), q),
        ReqDraft::ListNotEmpty => mix(h, 9),
        ReqDraft::CountWhole(v) => mix(mix(h, 10), v),
        ReqDraft::Match(vs) => mix_ids(mix(h, 11), vs),
        ReqDraft::KeyContainsValue(v) => mix(mix(h, 12), v),
        ReqDraft::KeysDistinct(k) => mix_ids(mix(h, 13), k),
        ReqDraft::Stated(g, vs) => mix_ids(mix(mix(h, 14), g), vs),
    }
}

/// The hash of a draft: a function of its fields that equal drafts share. It does not depend on
/// addresses, so an evaluation is deterministic.
#[inline]
pub fn hash_draft(d: Draft) -> usize {
    let h = 2166136261;
    match d {
        Draft::PathEnd => mix(h, 1),
        Draft::PathPush(p, s) => mix_seg(mix(mix(h, 2), p), s),
        Draft::Bool(b) => mix(mix(h, 3), b as usize),
        Draft::Num(x) => mix_number(mix(h, 4), x),
        Draft::Amount(x, m) => mix_measure(mix_number(mix(h, 5), x), m),
        Draft::Text(w) => mix_words(mix(h, 6), w),
        Draft::Range(a, b) => mix(mix(mix(h, 7), a), b),
        Draft::List(ts) => mix_ids(mix(h, 8), ts),
        Draft::Inst(i) => mix(mix(h, 9), i),
        Draft::Keyed(rows, vs) => {
            let mut r = mix(mix(h, 10), rows.len());
            let mut i = 0;
            while i < rows.len() {
                r = mix(
                    mix(mix(r, rows[i].instance), rows[i].key_start),
                    rows[i].key_len,
                );
                i += 1;
            }
            mix_ids(r, vs)
        }
        Draft::Ready(v) => mix(mix(h, 11), v),
        Draft::Pending(e, f) => mix(mix(mix(h, 12), e), f),
        Draft::Instance(d, p, args) => {
            let mut r = mix(mix(mix(mix(h, 13), d), p), args.len());
            let mut i = 0;
            while i < args.len() {
                r = mix(mix(r, args[i].label), args[i].thunk);
                i += 1;
            }
            r
        }
        Draft::FrameRoot(i, o) => mix_option(mix(mix(h, 14), i), o),
        Draft::Frame(i, o, b, f) => {
            let r = mix_option(mix(mix(h, 15), i), o);
            mix(mix(mix(mix(r, b.thunk), b.position), b.operator), f)
        }
        Draft::Subject(p, m, en) => {
            let mut r = mix(mix_option(mix(mix(h, 16), p), m), en.len());
            let mut i = 0;
            while i < en.len() {
                r = mix(mix(r, en[i].operator), en[i].position);
                i += 1;
            }
            r
        }
        Draft::Source(s, r) => mix_req(mix(mix(h, 17), s), r),
        Draft::Violation(ss) => mix_ids(mix(h, 18), ss),
    }
}

/// The hash of a cell of the heap: that of its draft.
pub fn hash_cell(heap: &Heap, c: &Cell) -> usize {
    hash_draft(view(heap, c))
}

/// The elements of a range of an array of chunks.
fn range_of<T>(chunks: &[Vec<T>], s: Span) -> &[T] {
    &chunks[s.chunk][s.start..s.start + s.len]
}

/// The draft of the number of a cell.
pub fn number_view(heap: &Heap, x: Number) -> NumberDraft<'_> {
    match x {
        Number::Small(s) => NumberDraft::Small(s),
        Number::Large(neg, s, n) => NumberDraft::Large(
            neg,
            range_of(
                &heap.words,
                Span {
                    chunk: s.chunk,
                    start: s.start,
                    len: n,
                },
            ),
            range_of(
                &heap.words,
                Span {
                    chunk: s.chunk,
                    start: s.start + n,
                    len: s.len - n,
                },
            ),
        ),
    }
}

fn measure_view(heap: &Heap, m: Measure) -> MeasDraft<'_> {
    match m {
        Measure::Ratio => MeasDraft::Ratio,
        Measure::Dimension(s) => MeasDraft::Dimension(range_of(&heap.dims, s)),
    }
}

fn req_view(heap: &Heap, r: Req) -> ReqDraft<'_> {
    match r {
        Req::Present => ReqDraft::Present,
        Req::Shape(u) => ReqDraft::Shape(&heap.types[u]),
        Req::DivisorNotZero => ReqDraft::DivisorNotZero,
        Req::StepPositive(v) => ReqDraft::StepPositive(v),
        Req::InsideDomain(op, s) => ReqDraft::InsideDomain(op, range_of(&heap.ids, s)),
        Req::WithinExactLimit(op) => ReqDraft::WithinExactLimit(op),
        Req::PrecisionEnough(op, s) => ReqDraft::PrecisionEnough(op, range_of(&heap.ids, s)),
        Req::ScalePositive(m, u, x) => ReqDraft::ScalePositive(m, u, number_view(heap, x)),
        Req::ListNotEmpty => ReqDraft::ListNotEmpty,
        Req::CountWhole(v) => ReqDraft::CountWhole(v),
        Req::Match(s) => ReqDraft::Match(range_of(&heap.ids, s)),
        Req::KeyContainsValue(v) => ReqDraft::KeyContainsValue(v),
        Req::KeysDistinct(s) => ReqDraft::KeysDistinct(range_of(&heap.ids, s)),
        Req::Stated(g, s) => ReqDraft::Stated(g, range_of(&heap.ids, s)),
    }
}

/// A cell of the heap as a draft: its ranges read from the arrays.
pub fn view<'a>(heap: &'a Heap, c: &Cell) -> Draft<'a> {
    match *c {
        Cell::PathEnd => Draft::PathEnd,
        Cell::PathPush(p, s) => Draft::PathPush(p, s),
        Cell::Bool(b) => Draft::Bool(b),
        Cell::Num(x) => Draft::Num(number_view(heap, x)),
        Cell::Amount(x, m) => Draft::Amount(number_view(heap, x), measure_view(heap, m)),
        Cell::Text(s) => Draft::Text(range_of(&heap.words, s)),
        Cell::Range(a, b) => Draft::Range(a, b),
        Cell::List(s) => Draft::List(range_of(&heap.ids, s)),
        Cell::Inst(i) => Draft::Inst(i),
        Cell::Keyed(r, v) => Draft::Keyed(range_of(&heap.rows, r), range_of(&heap.ids, v)),
        Cell::Ready(v) => Draft::Ready(v),
        Cell::Pending(e, f) => Draft::Pending(e, f),
        Cell::Instance(d, p, s) => Draft::Instance(d, p, range_of(&heap.args, s)),
        Cell::FrameRoot(i, o) => Draft::FrameRoot(i, o),
        Cell::Frame(i, o, b, f) => Draft::Frame(i, o, b, f),
        Cell::Subject(p, m, s) => Draft::Subject(p, m, range_of(&heap.enclosings, s)),
        Cell::Source(s, r) => Draft::Source(s, req_view(heap, r)),
        Cell::Violation(s) => Draft::Violation(range_of(&heap.ids, s)),
    }
}

/// The most elements that a range goes into the last chunk with.
const CHUNK: usize = 65536;

/// A range larger than CHUNK must occupy a chunk of its own.
fn fits_tail<T>(chunks: &[Vec<T>], count: usize) -> bool {
    let n = chunks.len();
    if n == 0 {
        return false;
    }
    let used = chunks[n - 1].len();
    used == 0 || (count <= CHUNK && used <= CHUNK - count)
}

/// Reserve the entire range before writing its first element. A new
/// header becomes visible only after its payload has space.
fn try_chunk<T, M: Storage>(
    chunks: &mut Vec<Vec<T>>,
    count: usize,
    host: &mut M,
) -> Result<Option<Vec<T>>, Stop> {
    let n = chunks.len();
    if fits_tail(chunks, count) {
        let last = &mut chunks[n - 1];
        let size = last.len() + count;
        reserve(host, last, size)?;
        return Ok(None);
    }
    reserve_index(host, chunks, n)?;
    let mut buffer = Vec::new();
    reserve(host, &mut buffer, count)?;
    Ok(Some(buffer))
}

/// Puts two slices, one after the other, into one range of an array of chunks: at the end of the
/// last chunk when they fit there, or else into a new chunk.
fn put<T: Copy>(chunks: &mut Vec<Vec<T>>, a: &[T], b: &[T]) -> Span {
    let count = a.len() + b.len();
    if !fits_tail(chunks, count) {
        chunks.push(Vec::new());
    }
    let c = chunks.len() - 1;
    let start = chunks[c].len();
    let mut i = 0;
    while i < a.len() {
        chunks[c].push(a[i]);
        i += 1;
    }
    let mut j = 0;
    while j < b.len() {
        chunks[c].push(b[j]);
        j += 1;
    }
    Span {
        chunk: c,
        start,
        len: count,
    }
}

/// A strict operation often joins consecutive violations. Reuse their
/// backing range when it already holds the exact first-read order.
fn shared_sources(chunks: &[Vec<usize>], sources: &[usize]) -> Option<Span> {
    if !chunks.is_empty() {
        let chunk = chunks.len() - 1;
        let end = chunks[chunk].len();
        let len = sources.len();
        if len <= end {
            let span = Span {
                chunk,
                start: end - len,
                len,
            };
            if same_ids(range_of(chunks, span), sources) {
                return Some(span);
            }
        }
    }
    None
}

fn put_sources(chunks: &mut Vec<Vec<usize>>, sources: &[usize]) -> Span {
    match shared_sources(chunks, sources) {
        Some(span) => span,
        None => put(chunks, sources, &[]),
    }
}

/// The open-addressing index of the heap: a slot holds none (0) or an id plus one.
pub struct Index {
    pub slots: Vec<usize>,
}

#[inline]
/// Power-of-two tables use the low bits. Saturated and other table sizes use the remainder.
pub fn hash_slot(h: usize, n: usize) -> usize {
    if n & (n - 1) == 0 {
        h & (n - 1)
    } else {
        h % n
    }
}

/// The slot where a run of slots from the slot of a hash has its first empty slot.
#[inline]
pub fn empty_slot(slots: &[usize], h: usize) -> usize {
    let n = slots.len();
    let mut k = hash_slot(h, n);
    let mut steps = 0;
    while steps < n && slots[k] != 0 {
        k = if k + 1 == n { 0 } else { k + 1 };
        steps += 1;
    }
    if slots[k] != 0 {
        panic!("BUG: an index has more slots than it holds items");
    }
    k
}

/// The heap of an evaluation.
pub struct Heap {
    pub cells: Vec<Cell>,
    pub ids: Vec<Vec<usize>>,
    pub words: Vec<Vec<u32>>,
    pub dims: Vec<Vec<(usize, i64)>>,
    pub rows: Vec<Vec<Row>>,
    pub args: Vec<Vec<Arg>>,
    pub enclosings: Vec<Vec<Enclosing>>,
    pub types: Vec<Ty>,
    pub index: Index,
    /// The index of each table with keys for `lookup`, made with the table: `lookup_of` gives the
    /// position in `lookups` of the index of the cell of a table, (id, 0, 0).
    pub lookups: Vec<KeyedIndex>,
    pub lookup_of: KeyTable,
}

/// A single contiguous payload. Only publish a new chunk once the cell
/// and its index are also reserved.
trait Payload: Sized {
    fn prepare<M: Storage>(
        heap: &mut Heap,
        count: usize,
        host: &mut M,
    ) -> Result<Option<Vec<Self>>, Stop>;

    fn publish(heap: &mut Heap, row: Vec<Self>);
}

impl Payload for u32 {
    fn prepare<M: Storage>(
        heap: &mut Heap,
        count: usize,
        host: &mut M,
    ) -> Result<Option<Vec<Self>>, Stop> {
        try_chunk(&mut heap.words, count, host)
    }

    fn publish(heap: &mut Heap, row: Vec<Self>) {
        heap.words.push(row);
    }
}

impl Payload for usize {
    fn prepare<M: Storage>(
        heap: &mut Heap,
        count: usize,
        host: &mut M,
    ) -> Result<Option<Vec<Self>>, Stop> {
        try_chunk(&mut heap.ids, count, host)
    }

    fn publish(heap: &mut Heap, row: Vec<Self>) {
        heap.ids.push(row);
    }
}

impl Payload for Arg {
    fn prepare<M: Storage>(
        heap: &mut Heap,
        count: usize,
        host: &mut M,
    ) -> Result<Option<Vec<Self>>, Stop> {
        try_chunk(&mut heap.args, count, host)
    }

    fn publish(heap: &mut Heap, row: Vec<Self>) {
        heap.args.push(row);
    }
}

impl Payload for Enclosing {
    fn prepare<M: Storage>(
        heap: &mut Heap,
        count: usize,
        host: &mut M,
    ) -> Result<Option<Vec<Self>>, Stop> {
        try_chunk(&mut heap.enclosings, count, host)
    }

    fn publish(heap: &mut Heap, row: Vec<Self>) {
        heap.enclosings.push(row);
    }
}

impl Heap {
    /// A heap with the empty key as its cell 0.
    pub fn new() -> Heap {
        Heap::initial(Vec::new(), vec![0; 16], KeyTable::new())
    }

    /// Check the empty path cell and both indexes before inserting the path.
    pub fn try_new<M: Storage>(host: &mut M) -> Result<Heap, Stop> {
        use crate::plan::premises::TableBuffer;
        let cells = host.fresh(1)?;
        let slots = host.fresh(16)?;
        let lookup = KeyTable::try_new(host)?;
        Ok(Self::initial(cells, clear_slots(slots, 16), lookup))
    }

    fn initial(cells: Vec<Cell>, slots: Vec<usize>, lookup_of: KeyTable) -> Heap {
        let mut heap = Heap {
            cells,
            ids: Vec::new(),
            words: Vec::new(),
            dims: Vec::new(),
            rows: Vec::new(),
            args: Vec::new(),
            enclosings: Vec::new(),
            types: Vec::new(),
            index: Index { slots },
            lookups: Vec::new(),
            lookup_of,
        };
        heap.intern(Draft::PathEnd);
        heap
    }

    /// The ids in a range.
    pub fn ids_of(&self, s: Span) -> &[usize] {
        range_of(&self.ids, s)
    }

    /// The sources of a violation cell.
    pub fn sources_of(&self, violation: usize) -> &[usize] {
        match &self.cells[violation] {
            Cell::Violation(s) => range_of(&self.ids, *s),
            _ => panic!("BUG: the id of a violation is a violation cell"),
        }
    }

    /// The words in a range.
    pub fn words_of(&self, s: Span) -> &[u32] {
        range_of(&self.words, s)
    }

    /// The measures and exponents in a range.
    pub fn dims_of(&self, s: Span) -> &[(usize, i64)] {
        range_of(&self.dims, s)
    }

    /// The rows in a range.
    pub fn rows_of(&self, s: Span) -> &[Row] {
        range_of(&self.rows, s)
    }

    /// The arguments in a range.
    pub fn args_of(&self, s: Span) -> &[Arg] {
        range_of(&self.args, s)
    }

    /// The enclosing elements in a range.
    pub fn enclosings_of(&self, s: Span) -> &[Enclosing] {
        range_of(&self.enclosings, s)
    }

    /// The number of a cell, as a representation.
    pub fn rational(&self, x: Number) -> Rational {
        match self.try_rational(x, &mut crate::plan::occurrences::Direct) {
            Ok(q) => q,
            Err(_) => panic!("BUG: a stored magnitude fits a vector"),
        }
    }

    pub(crate) fn try_rational<M: crate::plan::premises::TableBuffer<u32>>(
        &self,
        x: Number,
        host: &mut M,
    ) -> Result<Rational, Stop> {
        match number_view(self, x) {
            NumberDraft::Small(s) => Ok(Rational::Small(s)),
            NumberDraft::Large(negative, numerator, denominator) => Ok(Rational::Large(Parts {
                negative,
                numerator: naturals::try_copy(host, numerator)?,
                denominator: naturals::try_copy(host, denominator)?,
            })),
        }
    }

    /// The measure of a cell, as a measure of the program.
    pub fn meas(&self, m: Measure) -> Meas {
        match m {
            Measure::Ratio => Meas::Ratio,
            Measure::Dimension(s) => {
                let d = range_of(&self.dims, s);
                let mut copy = Vec::new();
                let mut i = 0;
                while i < d.len() {
                    copy.push(d[i]);
                    i += 1;
                }
                Meas::Dimension(copy)
            }
        }
    }

    /// The id of a cell that the heap has equal to a draft.
    pub fn find(&self, d: Draft) -> Option<usize> {
        let n = self.index.slots.len();
        let mut k = hash_slot(hash_draft(d), n);
        let mut found = None;
        let mut steps = 0;
        while found.is_none() && steps < n && self.index.slots[k] != 0 {
            let id = self.index.slots[k] - 1;
            if same_draft(view(self, &self.cells[id]), d) {
                found = Some(id);
            }
            k = if k + 1 == n { 0 } else { k + 1 };
            steps += 1;
        }
        found
    }

    fn put_number(&mut self, x: NumberDraft) -> Number {
        match x {
            NumberDraft::Small(s) => Number::Small(s),
            NumberDraft::Large(neg, n, d) => {
                Number::Large(neg, put(&mut self.words, n, d), n.len())
            }
        }
    }

    fn put_measure(&mut self, m: MeasDraft) -> Measure {
        match m {
            MeasDraft::Ratio => Measure::Ratio,
            MeasDraft::Dimension(d) => Measure::Dimension(put(&mut self.dims, d, &[])),
        }
    }

    fn put_req(&mut self, r: ReqDraft) -> Req {
        match r {
            ReqDraft::Present => Req::Present,
            ReqDraft::Shape(t) => {
                self.types.push(copy_ty(t));
                Req::Shape(self.types.len() - 1)
            }
            ReqDraft::DivisorNotZero => Req::DivisorNotZero,
            ReqDraft::StepPositive(v) => Req::StepPositive(v),
            ReqDraft::InsideDomain(op, vs) => Req::InsideDomain(op, put(&mut self.ids, vs, &[])),
            ReqDraft::WithinExactLimit(op) => Req::WithinExactLimit(op),
            ReqDraft::PrecisionEnough(op, vs) => {
                Req::PrecisionEnough(op, put(&mut self.ids, vs, &[]))
            }
            ReqDraft::ScalePositive(m, u, q) => Req::ScalePositive(m, u, self.put_number(q)),
            ReqDraft::ListNotEmpty => Req::ListNotEmpty,
            ReqDraft::CountWhole(v) => Req::CountWhole(v),
            ReqDraft::Match(vs) => Req::Match(put(&mut self.ids, vs, &[])),
            ReqDraft::KeyContainsValue(v) => Req::KeyContainsValue(v),
            ReqDraft::KeysDistinct(k) => Req::KeysDistinct(put(&mut self.ids, k, &[])),
            ReqDraft::Stated(g, vs) => Req::Stated(g, put(&mut self.ids, vs, &[])),
        }
    }

    /// The cell of a draft: its slices put into the arrays.
    fn place(&mut self, d: Draft) -> Cell {
        match d {
            Draft::PathEnd => Cell::PathEnd,
            Draft::PathPush(p, s) => Cell::PathPush(p, s),
            Draft::Bool(b) => Cell::Bool(b),
            Draft::Num(x) => Cell::Num(self.put_number(x)),
            Draft::Amount(x, m) => {
                let n = self.put_number(x);
                Cell::Amount(n, self.put_measure(m))
            }
            Draft::Text(w) => Cell::Text(put(&mut self.words, w, &[])),
            Draft::Range(a, b) => Cell::Range(a, b),
            Draft::List(ts) => Cell::List(put(&mut self.ids, ts, &[])),
            Draft::Inst(i) => Cell::Inst(i),
            Draft::Keyed(rows, vs) => {
                let r = put(&mut self.rows, rows, &[]);
                Cell::Keyed(r, put(&mut self.ids, vs, &[]))
            }
            Draft::Ready(v) => Cell::Ready(v),
            Draft::Pending(e, f) => Cell::Pending(e, f),
            Draft::Instance(d, p, args) => Cell::Instance(d, p, put(&mut self.args, args, &[])),
            Draft::FrameRoot(i, o) => Cell::FrameRoot(i, o),
            Draft::Frame(i, o, b, f) => Cell::Frame(i, o, b, f),
            Draft::Subject(p, m, en) => Cell::Subject(p, m, put(&mut self.enclosings, en, &[])),
            Draft::Source(s, r) => Cell::Source(s, self.put_req(r)),
            Draft::Violation(ss) => Cell::Violation(put_sources(&mut self.ids, ss)),
        }
    }

    /// The index with twice the slots (or all that a `usize` counts), every cell in it again.
    fn grow(&mut self) {
        let count = grown_count(self.index.slots.len());
        let mut slots = Vec::new();
        core::mem::swap(&mut self.index.slots, &mut slots);
        crate::plan::scope::reset(&mut slots, 0);
        slots.resize(count, 0);
        self.reindex(slots);
    }

    fn reindex(&mut self, mut slots: Vec<usize>) {
        let mut i = 0;
        while i < self.cells.len() {
            let k = empty_slot(&slots, hash_cell(self, &self.cells[i]));
            slots[k] = i + 1;
            i += 1;
        }
        self.index.slots = slots;
    }

    /// The id of the cell of a draft, which is added when the heap has none equal to it. What it
    /// holds must be ids of the heap.
    pub fn intern(&mut self, d: Draft) -> usize {
        match self.find(d) {
            Some(id) => id,
            None => {
                if self.cells.len() + 1 > self.index.slots.len() / 2 {
                    self.grow();
                }
                self.insert_new(d)
            }
        }
    }

    fn insert_new(&mut self, d: Draft) -> usize {
        let c = self.place(d);
        self.publish(c, hash_draft(d))
    }

    fn publish(&mut self, c: Cell, h: usize) -> usize {
        self.cells.push(c);
        let id = self.cells.len() - 1;
        let k = empty_slot(&self.index.slots, h);
        self.index.slots[k] = id + 1;
        id
    }

    /// Before root evaluation the heap contains request paths only. The
    /// root instance and all its distinctly labelled frames are new. They
    /// share a single empty argument chunk.
    pub fn try_root_space<M: Storage>(&mut self, members: usize, host: &mut M) -> Result<(), Stop> {
        let last = match self.cells.len().checked_add(members) {
            Some(i) => i,
            None => return Err(Stop::Index),
        };
        reserve_index(host, &mut self.cells, last)?;
        reserve_index(host, &mut self.args, 0)?;
        let size = root_slots(self.index.slots.len(), last + 1);
        reserve(host, &mut self.index.slots, size)
    }

    pub fn try_path_push<M: Storage>(
        &mut self,
        path: usize,
        segment: Seg,
        host: &mut M,
    ) -> Result<usize, Stop> {
        self.try_bare(Draft::PathPush(path, segment), host)
    }

    pub fn try_range<M: Storage>(
        &mut self,
        a: usize,
        b: usize,
        host: &mut M,
    ) -> Result<usize, Stop> {
        self.try_bare(Draft::Range(a, b), host)
    }

    pub fn try_bool<M: Storage>(&mut self, value: bool, host: &mut M) -> Result<usize, Stop> {
        self.try_bare(Draft::Bool(value), host)
    }

    pub fn try_inst<M: Storage>(&mut self, instance: usize, host: &mut M) -> Result<usize, Stop> {
        self.try_bare(Draft::Inst(instance), host)
    }

    pub fn try_frame<M: Storage>(
        &mut self,
        instance: usize,
        owner: Option<usize>,
        host: &mut M,
    ) -> Result<usize, Stop> {
        self.try_bare(Draft::FrameRoot(instance, owner), host)
    }

    pub fn try_extended<M: Storage>(
        &mut self,
        instance: usize,
        owner: Option<usize>,
        bind: Bind,
        parent: usize,
        host: &mut M,
    ) -> Result<usize, Stop> {
        self.try_bare(Draft::Frame(instance, owner, bind, parent), host)
    }

    pub fn try_root<M: Storage>(&mut self, definition: usize, host: &mut M) -> Result<usize, Stop> {
        self.try_bare(Draft::Instance(definition, 0, &[]), host)
    }

    /// The draft needs no new variable-length storage. A hit
    /// reuses its id even when neither the cells nor the index have room.
    fn try_bare<M: Storage>(&mut self, d: Draft, host: &mut M) -> Result<usize, Stop> {
        if let Some(id) = self.find(d) {
            return Ok(id);
        }
        if let Draft::Instance(..) = d {
            let count = self.args.len();
            if count == 0 || self.args[count - 1].len() > CHUNK {
                reserve_index(host, &mut self.args, count)?;
            }
        }
        self.try_insert_new(d, host)
    }

    /// All payload storage must already be reserved. Refusal preserves
    /// the cells and the old index, including every previously issued id.
    fn try_insert_new<M: Storage>(&mut self, d: Draft, host: &mut M) -> Result<usize, Stop> {
        self.try_cell_space(host)?;
        Ok(self.insert_new(d))
    }

    fn try_cell_space<M: Storage>(&mut self, host: &mut M) -> Result<(), Stop> {
        if self.try_reserve_cell(host)? {
            self.grow();
        }
        Ok(())
    }

    fn try_reserve_cell<M: Storage>(&mut self, host: &mut M) -> Result<bool, Stop> {
        let index = self.cells.len();
        reserve_index(host, &mut self.cells, index)?;
        let grow = index + 1 > self.index.slots.len() / 2;
        if grow {
            let count = grown_count(self.index.slots.len());
            reserve(host, &mut self.index.slots, count)?;
        }
        Ok(grow)
    }

    /// The table and its lookup index become visible together. The final
    /// fallible write records the new id before any reserved span is used.
    pub fn try_table<M: Storage>(
        &mut self,
        rows: &[Row],
        values: &[usize],
        host: &mut M,
    ) -> Result<usize, Stop> {
        let draft = Draft::Keyed(rows, values);
        if let Some(id) = self.find(draft) {
            return Ok(id);
        }
        let lookup = crate::eval::keyed::try_keyed_index(self, rows, values, host)?;
        let row_data = try_chunk(&mut self.rows, rows.len(), host)?;
        let fields = try_chunk(&mut self.ids, values.len(), host)?;
        let slot = self.lookups.len();
        reserve_index(host, &mut self.lookups, slot)?;
        let grow = self.try_reserve_cell(host)?;
        let id = self.cells.len();
        if !self.lookup_of.try_insert((id, 0, 0), slot, host)? {
            panic!("BUG: a new table cell has no index yet");
        }
        if grow {
            self.grow();
        }
        if let Some(row) = row_data {
            self.rows.push(row);
        }
        if let Some(row) = fields {
            self.ids.push(row);
        }
        self.lookups.push(lookup);
        Ok(self.insert_new(draft))
    }

    fn try_payload<T: Payload, M: Storage>(
        &mut self,
        d: Draft,
        count: usize,
        host: &mut M,
    ) -> Result<usize, Stop> {
        if let Some(id) = self.find(d) {
            return Ok(id);
        }
        let buffer = T::prepare(self, count, host)?;
        self.try_cell_space(host)?;
        if let Some(row) = buffer {
            T::publish(self, row);
        }
        Ok(self.insert_new(d))
    }

    pub fn try_ready<M: Storage>(&mut self, value: usize, host: &mut M) -> Result<usize, Stop> {
        self.try_bare(Draft::Ready(value), host)
    }

    pub fn try_pending<M: Storage>(
        &mut self,
        expr: usize,
        frame: usize,
        host: &mut M,
    ) -> Result<usize, Stop> {
        self.try_bare(Draft::Pending(expr, frame), host)
    }

    pub fn try_instance<M: Storage>(
        &mut self,
        definition: usize,
        path: usize,
        args: &[Arg],
        host: &mut M,
    ) -> Result<usize, Stop> {
        self.try_payload::<Arg, M>(Draft::Instance(definition, path, args), args.len(), host)
    }

    /// Reusing a complete source range needs no payload reservation.
    pub fn try_subject<M: Storage>(
        &mut self,
        path: usize,
        member: Option<usize>,
        enclosing: &[Enclosing],
        host: &mut M,
    ) -> Result<usize, Stop> {
        self.try_payload::<Enclosing, M>(
            Draft::Subject(path, member, enclosing),
            enclosing.len(),
            host,
        )
    }

    pub(super) fn try_empty_key<M: Storage>(
        &mut self,
        owner: usize,
        value: usize,
        host: &mut M,
    ) -> Result<usize, Stop> {
        self.try_bare(
            Draft::Source(owner, ReqDraft::KeyContainsValue(value)),
            host,
        )
    }

    pub(super) fn try_duplicate_key<M: Storage>(
        &mut self,
        owner: usize,
        key: &[usize],
        host: &mut M,
    ) -> Result<usize, Stop> {
        let draft = Draft::Source(owner, ReqDraft::KeysDistinct(key));
        self.try_payload::<usize, M>(draft, key.len(), host)
    }

    pub(super) fn try_primitive_source<M: Storage>(
        &mut self,
        owner: usize,
        cause: &Requirement,
        host: &mut M,
    ) -> Result<usize, Stop> {
        let draft = Draft::Source(owner, req_draft(cause));
        match cause {
            Requirement::DivisorNotZero
            | Requirement::StepPositive(_)
            | Requirement::WithinExactLimit(_) => self.try_bare(draft, host),
            Requirement::InsideDomain(_, ids) | Requirement::PrecisionEnough(_, ids) => {
                self.try_payload::<usize, M>(draft, ids.len(), host)
            }
            _ => panic!("BUG: a primitive can only raise an arithmetic requirement"),
        }
    }

    pub(super) fn try_exact_limit<M: Storage>(
        &mut self,
        subject: usize,
        op: Op,
        host: &mut M,
    ) -> Result<usize, Stop> {
        self.try_bare(Draft::Source(subject, ReqDraft::WithinExactLimit(op)), host)
    }

    pub fn try_count_whole<M: Storage>(
        &mut self,
        subject: usize,
        value: usize,
        host: &mut M,
    ) -> Result<usize, Stop> {
        self.try_bare(Draft::Source(subject, ReqDraft::CountWhole(value)), host)
    }

    /// Compare the borrowed declaration before reserving any storage.
    /// The copied type and its source become visible together.
    pub(super) fn try_shape<M: Storage>(
        &mut self,
        owner: usize,
        expected: &Ty,
        host: &mut M,
    ) -> Result<usize, Stop> {
        let d = Draft::Source(owner, ReqDraft::Shape(expected));
        if let Some(id) = self.find(d) {
            return Ok(id);
        }
        let stored = crate::plan::types::try_ty(expected, host)?;
        let slot = self.types.len();
        reserve_index(host, &mut self.types, slot)?;
        self.try_cell_space(host)?;
        self.types.push(stored);
        Ok(self.publish(Cell::Source(owner, Req::Shape(slot)), hash_draft(d)))
    }

    pub fn try_present<M: Storage>(&mut self, subject: usize, host: &mut M) -> Result<usize, Stop> {
        self.try_bare(Draft::Source(subject, ReqDraft::Present), host)
    }

    pub fn try_list_not_empty<M: Storage>(
        &mut self,
        subject: usize,
        host: &mut M,
    ) -> Result<usize, Stop> {
        self.try_bare(Draft::Source(subject, ReqDraft::ListNotEmpty), host)
    }

    pub fn try_match<M: Storage>(
        &mut self,
        subject: usize,
        keys: &[usize],
        host: &mut M,
    ) -> Result<usize, Stop> {
        let draft = Draft::Source(subject, ReqDraft::Match(keys));
        self.try_payload::<usize, M>(draft, keys.len(), host)
    }

    pub fn try_stated<M: Storage>(
        &mut self,
        subject: usize,
        goal: usize,
        values: &[usize],
        host: &mut M,
    ) -> Result<usize, Stop> {
        let draft = Draft::Source(subject, ReqDraft::Stated(goal, values));
        self.try_payload::<usize, M>(draft, values.len(), host)
    }

    pub fn try_violation<M: Storage>(
        &mut self,
        sources: &[usize],
        host: &mut M,
    ) -> Result<usize, Stop> {
        let draft = Draft::Violation(sources);
        if shared_sources(&self.ids, sources).is_some() {
            self.try_bare(draft, host)
        } else {
            self.try_payload::<usize, M>(draft, sources.len(), host)
        }
    }

    pub fn try_list<M: Storage>(&mut self, ids: &[usize], host: &mut M) -> Result<usize, Stop> {
        self.try_payload::<usize, M>(Draft::List(ids), ids.len(), host)
    }

    pub fn try_text<M: Storage>(&mut self, text: &[u32], host: &mut M) -> Result<usize, Stop> {
        self.try_payload::<u32, M>(Draft::Text(text), text.len(), host)
    }

    pub fn try_number<M: Storage>(
        &mut self,
        value: &Rational,
        host: &mut M,
    ) -> Result<usize, Stop> {
        let number = number_draft(value);
        self.try_numeric(Draft::Num(number), number, host)
    }

    pub(crate) fn try_amount<M: Storage>(
        &mut self,
        value: &Rational,
        measure: MeasDraft,
        host: &mut M,
    ) -> Result<usize, Stop> {
        let number = number_draft(value);
        let draft = Draft::Amount(number, measure);
        match measure {
            MeasDraft::Ratio => self.try_numeric(draft, number, host),
            MeasDraft::Dimension(d) => self.try_measured(draft, number, d.len(), host),
        }
    }

    /// The dimension and the two magnitudes occupy independent ranges.
    /// Neither new chunk is visible until the cell and index have room too.
    fn try_measured<M: Storage>(
        &mut self,
        draft: Draft,
        number: NumberDraft,
        count: usize,
        host: &mut M,
    ) -> Result<usize, Stop> {
        if let Some(id) = self.find(draft) {
            return Ok(id);
        }
        let dimension = try_chunk(&mut self.dims, count, host)?;
        let words = match number {
            NumberDraft::Small(_) => None,
            NumberDraft::Large(_, n, d) => match n.len().checked_add(d.len()) {
                Some(length) => try_chunk(&mut self.words, length, host)?,
                None => return Err(Stop::Index),
            },
        };
        self.try_cell_space(host)?;
        if let Some(row) = dimension {
            self.dims.push(row);
        }
        if let Some(row) = words {
            self.words.push(row);
        }
        Ok(self.insert_new(draft))
    }

    pub(super) fn try_scale_positive<M: Storage>(
        &mut self,
        owner: usize,
        measure: usize,
        unit: usize,
        value: &Rational,
        host: &mut M,
    ) -> Result<usize, Stop> {
        let number = number_draft(value);
        let draft = Draft::Source(owner, ReqDraft::ScalePositive(measure, unit, number));
        self.try_numeric(draft, number, host)
    }

    fn try_numeric<M: Storage>(
        &mut self,
        draft: Draft,
        number: NumberDraft,
        host: &mut M,
    ) -> Result<usize, Stop> {
        match number {
            NumberDraft::Small(_) => self.try_bare(draft, host),
            NumberDraft::Large(_, n, d) => match n.len().checked_add(d.len()) {
                Some(count) => self.try_payload::<u32, M>(draft, count, host),
                None => Err(Stop::Index),
            },
        }
    }
}

/// Keep the same doubling schedule as individual cell insertions.
pub(crate) fn root_slots(mut slots: usize, count: usize) -> usize {
    assert!(slots > 0, "BUG: a heap must have an index");
    while count > slots / 2 && slots < usize::MAX {
        slots = grown_count(slots);
    }
    slots
}

impl Default for Heap {
    fn default() -> Heap {
        Heap::new()
    }
}

#[cfg(test)]
mod tests {
    use super::{Arg, Bind, Cell, Enclosing, Requirement, Row, Seg};
    use crate::eval::context::Application;
    use crate::eval::keyed::KeyedIndex;
    use crate::eval::outcome::{Entry, Explained, Outcome, Place};
    use crate::eval::stacks::Pending;
    use crate::eval::table::KeyEntry;
    use crate::ir::program::Node;
    use crate::ir::syntax::Ty;
    use crate::math::rationals::Rational;
    use std::mem::size_of;

    #[test]
    fn probe_starts_at_the_hash_residue_for_doubled_and_saturated_tables() {
        for size in [1, 2, 15, 16, 17, 128, 1 << (usize::BITS - 1), usize::MAX] {
            for hash in [0, 1, size - 1, size, usize::MAX - 1, usize::MAX] {
                assert_eq!(super::hash_slot(hash, size), hash % size);
            }
        }
    }

    #[test]
    fn measured_values_publish_both_ranges_and_the_id_together() {
        use super::{number_draft, Draft, Heap, MeasDraft};
        use crate::eval::storage::{Reservations, Stop};
        use crate::math::{naturals, rationals};

        for value in [
            rationals::one(),
            rationals::whole(true, naturals::power_of_two(160)),
        ] {
            let measure = MeasDraft::Dimension(&[(3, 1), (7, -2)]);
            let draft = Draft::Amount(number_draft(&value), measure);
            let prepare = || {
                let mut heap = Heap::new();
                for label in 1..=7 {
                    assert_eq!(heap.intern(Draft::PathPush(0, Seg::Label(label))), label);
                }
                heap
            };
            let mut observed = Reservations {
                sizes: vec![11],
                grants: usize::MAX,
            };
            let mut reference = prepare();
            let id = reference
                .try_amount(&value, measure, &mut observed)
                .unwrap();
            assert_eq!(id, 8);
            assert_eq!(observed.sizes.last(), Some(&32));
            assert_eq!(reference.dims, [vec![(3, 1), (7, -2)]]);
            for grants in 1..observed.sizes.len() {
                let mut heap = prepare();
                let slots = heap.index.slots.clone();
                let mut host = Reservations {
                    sizes: vec![11],
                    grants,
                };
                assert!(matches!(
                    heap.try_amount(&value, measure, &mut host),
                    Err(Stop::Refused)
                ));
                assert_eq!(host.sizes, observed.sizes[..=grants]);
                assert!(heap.dims.is_empty());
                assert!(heap.words.is_empty());
                assert_eq!(heap.index.slots, slots);
                assert_eq!(heap.cells.len(), id);
                assert_eq!(heap.find(draft), None);
                host.grants = usize::MAX;
                assert_eq!(heap.try_amount(&value, measure, &mut host).unwrap(), id);
                assert_eq!(heap.dims, reference.dims);
                assert_eq!(heap.words, reference.words);
                assert_eq!(heap.find(draft), Some(id));
                let requests = host.sizes.len();
                host.grants = requests;
                assert_eq!(heap.try_amount(&value, measure, &mut host).unwrap(), id);
                assert_eq!(host.sizes.len(), requests);
            }
        }
    }

    #[test]
    fn refusal_at_the_index_boundary_publishes_neither_words_nor_slots() {
        use super::{Draft, Heap, Seg};
        use crate::eval::storage::{Reservations, Stop};

        for grants in 0..3 {
            let mut heap = Heap::new();
            for label in 1..=7 {
                assert_eq!(heap.intern(Draft::PathPush(0, Seg::Label(label))), label);
            }
            heap.cells.reserve(1);
            let old = heap.index.slots.clone();
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            assert!(matches!(
                heap.try_text(&[65, 66], &mut host),
                Err(Stop::Refused)
            ));
            assert_eq!(host.sizes, [1, 2, 32][..=grants]);
            assert_eq!(heap.index.slots, old);
            assert!(heap.words.is_empty());
            assert_eq!(heap.cells.len(), 8);
            for label in 1..=7 {
                assert_eq!(
                    heap.find(Draft::PathPush(0, Seg::Label(label))),
                    Some(label)
                );
            }
        }
    }

    #[test]
    fn word_ranges_commit_only_after_their_header_and_contents_fit() {
        use super::{Draft, Heap, CHUNK};
        use crate::eval::storage::{Reservations, Stop};

        let text = vec![65; CHUNK + 1];
        for grants in 0..=2 {
            let mut heap = Heap::new();
            heap.cells.reserve(1);
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let result = heap.try_text(&text, &mut host);
            assert_eq!(host.sizes, [1, text.len()][..(grants + 1).min(2)]);
            if grants < 2 {
                assert!(matches!(result, Err(Stop::Refused)));
                assert_eq!(heap.find(Draft::Text(&text)), None);
                assert!(heap.words.is_empty());
                assert_eq!(heap.cells.len(), 1);
            } else {
                let id = result.unwrap();
                assert_eq!(heap.find(Draft::Text(&text)), Some(id));
                assert_eq!(heap.words, [text.as_slice()]);
                assert_eq!(heap.try_text(&text, &mut host).unwrap(), id);
                assert_eq!(host.sizes, [1, text.len()]);
            }
        }
    }

    #[test]
    fn an_empty_text_keeps_its_span_when_a_large_range_uses_its_chunk() {
        use super::{Draft, Heap, CHUNK};
        use crate::eval::storage::{Reservations, Stop};

        let mut heap = Heap::new();
        heap.cells.reserve(2);
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: 1,
        };
        let empty = heap.try_text(&[], &mut host).unwrap();
        let text = vec![42; CHUNK + 1];
        assert!(matches!(
            heap.try_text(&text, &mut host),
            Err(Stop::Refused)
        ));
        assert_eq!(heap.words, [Vec::<u32>::new()]);
        host.grants = 3;
        let written = heap.try_text(&text, &mut host).unwrap();
        assert_eq!(host.sizes, [1, text.len(), text.len()]);
        assert_eq!(heap.words, [text.as_slice()]);
        assert_eq!(heap.find(Draft::Text(&[])), Some(empty));
        assert_eq!(heap.find(Draft::Text(&text)), Some(written));
    }

    #[test]
    fn a_large_number_reserves_both_magnitudes_in_the_existing_chunk() {
        use super::{number_draft, Draft, Heap};
        use crate::eval::storage::{Reservations, Stop};
        use crate::math::{naturals::Natural, rationals::whole};

        let mut heap = Heap::new();
        heap.cells.reserve(2);
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: 2,
        };
        let text = heap.try_text(&[65, 66], &mut host).unwrap();
        let value = whole(
            true,
            Natural {
                limbs: vec![0, 0, 0, 0, 1],
            },
        );
        assert!(matches!(
            heap.try_number(&value, &mut host),
            Err(Stop::Refused)
        ));
        assert_eq!(heap.words, [vec![65, 66]]);
        assert_eq!(heap.find(Draft::Text(&[65, 66])), Some(text));
        host.grants = 4;
        let id = heap.try_number(&value, &mut host).unwrap();
        assert_eq!(heap.words, [vec![65, 66, 0, 0, 0, 0, 1, 1]]);
        assert_eq!(heap.find(Draft::Num(number_draft(&value))), Some(id));
        assert_eq!(heap.try_number(&value, &mut host).unwrap(), id);
        assert_eq!(host.sizes, [1, 2, 8, 8]);
    }

    #[test]
    fn only_a_matching_ordered_suffix_can_share_an_id_range() {
        use super::{put_sources, range_of, CHUNK};

        let mut chunks = vec![vec![17; CHUNK - 3]];
        let original = put_sources(&mut chunks, &[19, 23, 29]);
        let shared = put_sources(&mut chunks, &[23, 29]);
        assert_eq!((shared.chunk, shared.start, shared.len), (0, CHUNK - 2, 2));
        assert_eq!(chunks.len(), 1);
        let reversed = put_sources(&mut chunks, &[29, 23]);
        assert_eq!((reversed.chunk, reversed.start, reversed.len), (1, 0, 2));
        let longer = put_sources(&mut chunks, &[19, 23, 29]);
        assert_eq!((longer.chunk, longer.start, longer.len), (1, 2, 3));
        assert_eq!(range_of(&chunks, original), &[19, 23, 29]);
        assert_eq!(range_of(&chunks, shared), &[23, 29]);
        assert_eq!(range_of(&chunks, reversed), &[29, 23]);
        assert_eq!(range_of(&chunks, longer), &[19, 23, 29]);
    }

    #[test]
    fn consecutive_integers_use_distinct_heap_slots() {
        use super::{hash_draft, Draft, NumberDraft};
        use crate::math::rationals::Small;
        let mut used = [false; 1024];
        for numerator in 0..512 {
            let number = Small {
                numerator,
                denominator: 1,
            };
            let slot = hash_draft(Draft::Num(NumberDraft::Small(number))) % used.len();
            assert!(!used[slot]);
            used[slot] = true;
        }
    }

    #[test]
    fn powers_of_two_spread_across_heap_slots() {
        use super::{hash_draft, Draft, NumberDraft};
        use crate::math::rationals::Small;
        for sign in [-1, 1] {
            let mut used = [false; 256];
            for shift in 0..127 {
                let number = Small {
                    numerator: sign * (1i128 << shift),
                    denominator: 1,
                };
                used[hash_draft(Draft::Num(NumberDraft::Small(number))) % used.len()] = true;
            }
            assert!(used.iter().filter(|&&occupied| occupied).count() >= 80);
        }
    }

    /// The sizes in bytes of the items of the vectors that the room of the heap counts (Lean
    /// `cellBytes`, `chunkBytes`, `tyBytes`, `keyedIndexBytes`, `keyEntryBytes`, `entryBytes`,
    /// `slotBytes`, `pendingBytes`, and of the items of the chunks: `idBytes`, `wordBytes`,
    /// `dimBytes`, `rowBytes`, `argBytes`, `enclosingBytes`, `placeBytes` of the queue, and
    /// `optUsizeBytes`, `pairBytes` of the vectors of a `KeyedIndex`, `explainedBytes` of an
    /// explanation, `segBytes`, `bindBytes` of the parts of a key and the binders of a frame, and
    /// `requirementBytes`, `outcomeBytes` of the requirements a table raises and the outcomes it
    /// reads, `applicationBytes`, `nodeBytes` of the applications and the expressions that
    /// `Prepared::new` makes, and `rationalBytes` of the sizes of units that `sizes_of` reads):
    /// a change of layout must change the Lean constants, whose proofs fit them below
    /// `isize::MAX`.
    #[test]
    fn sizes_of_the_items_of_the_heap_are_those_of_the_lean() {
        assert_eq!(size_of::<Cell>(), 96);
        assert_eq!(size_of::<Vec<usize>>(), 24);
        assert_eq!(size_of::<Vec<u32>>(), 24);
        assert_eq!(size_of::<Vec<(usize, i64)>>(), 24);
        assert_eq!(size_of::<Vec<Row>>(), 24);
        assert_eq!(size_of::<Vec<Arg>>(), 24);
        assert_eq!(size_of::<Vec<Enclosing>>(), 24);
        assert_eq!(size_of::<Ty>(), 48);
        assert_eq!(size_of::<KeyedIndex>(), 144);
        assert_eq!(size_of::<KeyEntry>(), 32);
        assert_eq!(size_of::<Entry>(), 32);
        assert_eq!(size_of::<usize>(), 8);
        assert_eq!(size_of::<Pending>(), 24);
        assert_eq!(size_of::<u32>(), 4);
        assert_eq!(size_of::<(usize, i64)>(), 16);
        assert_eq!(size_of::<Row>(), 24);
        assert_eq!(size_of::<Arg>(), 16);
        assert_eq!(size_of::<Enclosing>(), 16);
        assert_eq!(size_of::<Place>(), 16);
        assert_eq!(size_of::<Option<usize>>(), 16);
        assert_eq!(size_of::<(usize, usize)>(), 16);
        assert_eq!(size_of::<Explained>(), 56);
        assert_eq!(size_of::<Seg>(), 16);
        assert_eq!(size_of::<Bind>(), 24);
        assert_eq!(size_of::<Requirement>(), 80);
        assert_eq!(size_of::<Outcome>(), 16);
        assert_eq!(size_of::<Application>(), 24);
        assert_eq!(size_of::<Node>(), 96);
        assert_eq!(size_of::<Rational>(), 64);
    }
}
