//! The rule of `given` (Lean `Step.givenBound`, `givenSupplied`,
//! `givenFallback`, `givenPresent`) and the reading of a supplied value (Lean `ReadsSup`,
//! `ReadsItems`, `Shape`, `PathRead`, `PathsReadW`, `InstanceAt`).

use crate::eval::cells::{
    frame_instance, instance_argument, instance_definition, instance_of_value, instance_path,
    member_place, path_push, thunk_ready, value_inst, value_list, value_num, FrameBuffer,
};
use crate::eval::context::{same_wide_dimension, Ctx, DimensionBuffer};
use crate::eval::copies::{copy_tail, copy_ty};
use crate::eval::heap::{Arg, Cell, Draft, Heap, MeasDraft, Requirement, Seg};
use crate::eval::lists::range_out;
use crate::eval::outcome::{Memo, Outcome, Place, Stepped};
use crate::eval::outcomes::{raise, strict, try_combined, try_raise_shape, Strict};
use crate::eval::paths::{PathIndex, SegmentReads};
use crate::eval::reads::{copy_places, force, gather, get, pass, thunk_read, Forced, Gathered};
use crate::eval::request::{ratio_unit_size, RatioUnit, ReqFactor, ReqVal};
use crate::eval::steps::ApplicationBuffer;
use crate::eval::storage::{Stop, Storage};
use crate::eval::units::{append_operands, size_places, try_finish_unit, AmountBuffer, UnitTerms};
use crate::ir::program::Node;
use crate::ir::syntax::{Elem, Meas, Op, RangeOf, Ty};
use crate::math::rationals::{self, Exact, Rational};
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;
use crate::plan::typing::Slot;

/// What a supplied value is read for: the frame of the `given`, its instance and definition, the
/// label of the member, and the type of the member.
#[derive(Clone, Copy)]
pub(super) struct Sup<'a> {
    frame: usize,
    instance: usize,
    definition: usize,
    label: usize,
    ty: &'a Ty,
}

impl Sup<'_> {
    pub(super) fn ratio_range(self) -> bool {
        matches!(
            self.ty,
            Ty::Elem(Elem::Range(RangeOf::Measure(Meas::Ratio)))
        )
    }

    pub(super) fn ratio_list(self) -> bool {
        matches!(
            self.ty,
            Ty::List(Elem::Measure(Meas::Ratio) | Elem::Range(RangeOf::Measure(Meas::Ratio)))
        )
    }

    /// Items of these types never suspend to read a unit or another member.
    pub(super) fn independent_list(self) -> bool {
        matches!(
            self.ty,
            Ty::List(Elem::Boolean | Elem::Number | Elem::Text | Elem::Range(RangeOf::Number))
        )
    }
}

pub(super) trait InputKey {
    fn member_key(&mut self, heap: &mut Heap, base: usize, label: usize) -> Result<usize, Stop>;
}

impl InputKey for Direct {
    fn member_key(&mut self, heap: &mut Heap, base: usize, label: usize) -> Result<usize, Stop> {
        Ok(path_push(heap, base, Seg::Label(label)))
    }
}

impl<M: Storage> InputKey for M {
    fn member_key(&mut self, heap: &mut Heap, base: usize, label: usize) -> Result<usize, Stop> {
        heap.try_path_push(base, Seg::Label(label), self)
    }
}

pub(super) enum Input {
    Argument(usize),
    Supplied(usize, usize),
    Fallback(Place),
    Missing,
}

/// An argument shadows the request, so only an unbound member needs a key.
pub(super) fn input<M: InputKey>(
    ctx: Ctx,
    heap: &mut Heap,
    place: Place,
    declared: (usize, Option<usize>),
    host: &mut M,
) -> Result<Input, Stop> {
    let (label, fallback) = declared;
    let instance = frame_instance(heap, place.frame);
    if let Some(t) = instance_argument(heap, instance, label) {
        return Ok(Input::Argument(t));
    }
    let base = instance_path(heap, instance);
    let key = host.member_key(heap, base, label)?;
    Ok(match ctx.request.lookup(key) {
        Some(rv) => Input::Supplied(instance, rv),
        None => match fallback {
            Some(expr) => Input::Fallback(Place {
                frame: place.frame,
                expr,
            }),
            None => Input::Missing,
        },
    })
}

/// `given` of a label with its fallback: an argument, a supplied value, the fallback or `present`
/// (Lean `Step.given*`). The caller follows the paths that a supplied value names: `known` has what
/// it found.
pub fn step_given(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    declared: (usize, Option<usize>),
    cursor: usize,
    known: &KnownPaths,
) -> Stepped {
    let input = match input(ctx, heap, place, declared, &mut Direct) {
        Ok(input) => input,
        Err(_) => panic!("BUG: direct key storage cannot refuse an input path"),
    };
    match input {
        Input::Argument(t) => match force(heap, memo, t) {
            Forced::Need(p) => Stepped::Need(p, 0),
            Forced::Got(reads, o) => Stepped::Done(reads, o),
        },
        Input::Supplied(instance, rv) => {
            let definition = instance_definition(heap, instance);
            match ctx.member(definition, declared.0) {
                None => panic!("BUG: a given is a member of its definition"),
                Some(m) => {
                    let sup = Sup {
                        frame: place.frame,
                        instance,
                        definition,
                        label: declared.0,
                        ty: &m.ty,
                    };
                    reads_top(ctx, heap, memo, known, sup, rv, cursor)
                }
            }
        }
        Input::Fallback(p) => pass(memo, p),
        Input::Missing => Stepped::Done(
            Vec::new(),
            raise(ctx, heap, place.frame, Requirement::Present),
        ),
    }
}

/// Whether every code point of a text is a scalar value.
fn valid_text(s: &[u32]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < s.len() {
        ok = s[i] < 0xD800 || (0xDFFF < s[i] && s[i] < 0x110000);
        i += 1;
    }
    ok
}

/// The measures and exponents of the units of an amount.
fn measure_exponents(fs: &[ReqFactor]) -> Vec<(usize, i64)> {
    match try_measure_exponents(fs, &mut Direct) {
        Ok(v) => v,
        Err(_) => panic!("BUG: direct factor collection cannot refuse storage"),
    }
}

fn try_measure_exponents<M: DimensionBuffer>(
    fs: &[ReqFactor],
    host: &mut M,
) -> Result<Vec<(usize, i64)>, Stop> {
    let mut v = host.fresh(fs.len())?;
    let mut i = 0;
    while i < fs.len() {
        v.push((fs[i].measure, fs[i].exponent));
        i += 1;
    }
    Ok(v)
}

/// Whether every unit that an amount names exists, at an instance site, and ranks lower than the
/// member (the units clause of Lean `Shape.amount`).
fn units_ok(ctx: Ctx, known: &KnownPaths, s: Sup, fs: &[ReqFactor]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < fs.len() {
        ok = match known.of(fs[i].path).site {
            None => false,
            Some(dd) => {
                ctx.size_row(dd, fs[i].measure, fs[i].unit).is_some()
                    && ctx.unit_rank(dd, fs[i].measure, fs[i].unit)
                        < ctx.member_rank(s.definition, s.label)
            }
        };
        i += 1;
    }
    ok
}

/// The scalar part of a declaration. Both endpoints borrow the same measure.
#[derive(Clone, Copy)]
enum Leaf<'a> {
    Boolean,
    Number,
    Text,
    Measure(&'a Meas),
    Other,
}

fn leaf_type(e: &Elem) -> Leaf<'_> {
    match e {
        Elem::Boolean => Leaf::Boolean,
        Elem::Number => Leaf::Number,
        Elem::Text => Leaf::Text,
        Elem::Measure(m) => Leaf::Measure(m),
        Elem::Inst(_) | Elem::Row(_) | Elem::Range(_) => Leaf::Other,
    }
}

fn direct_shape(result: Result<bool, Stop>) -> bool {
    match result {
        Ok(valid) => valid,
        Err(_) => panic!("BUG: direct shape validation cannot refuse storage"),
    }
}

/// The shape of a request value of an element type that is no range (Lean `Shape`).
fn shape_leaf(ctx: Ctx, known: &KnownPaths, s: Sup, e: Leaf, rv: &ReqVal) -> bool {
    direct_shape(try_shape_leaf(ctx, known, s, e, rv, &mut Direct))
}

fn try_shape_leaf<M: DimensionBuffer>(
    ctx: Ctx,
    known: &KnownPaths,
    s: Sup,
    e: Leaf,
    rv: &ReqVal,
    host: &mut M,
) -> Result<bool, Stop> {
    Ok(match (e, rv) {
        (Leaf::Boolean, ReqVal::Bool(_)) => true,
        (Leaf::Number, ReqVal::Num(q)) => rationals::fits(q),
        (Leaf::Text, ReqVal::Text(t)) => valid_text(t),
        (Leaf::Measure(Meas::Dimension(dim)), ReqVal::Amount(n, fs)) => {
            rationals::fits(n)
                && !fs.is_empty()
                && units_ok(ctx, known, s, fs)
                && same_wide_dimension(
                    &ctx.try_factors_dimension(&try_measure_exponents(fs, host)?, host)?,
                    dim,
                )
        }
        (Leaf::Measure(Meas::Ratio), ReqVal::Ratio(n, _)) => rationals::fits(n),
        _ => false,
    })
}

/// The element type of an end of a range.
fn range_end_elem(r: &RangeOf) -> Leaf<'_> {
    match r {
        RangeOf::Number => Leaf::Number,
        RangeOf::Measure(m) => Leaf::Measure(m),
    }
}

/// The shape of a request value of an element type (Lean `Shape`).
fn shape_elem(ctx: Ctx, known: &KnownPaths, s: Sup, e: &Elem, rv: &ReqVal) -> bool {
    direct_shape(try_shape_elem(ctx, known, s, e, rv, &mut Direct))
}

fn try_shape_elem<M: DimensionBuffer>(
    ctx: Ctx,
    known: &KnownPaths,
    s: Sup,
    e: &Elem,
    rv: &ReqVal,
    host: &mut M,
) -> Result<bool, Stop> {
    Ok(match (e, rv) {
        (Elem::Range(r), ReqVal::Range(a, b)) => {
            let end = range_end_elem(r);
            try_shape_leaf(ctx, known, s, end, &ctx.request.values[*a], host)?
                && try_shape_leaf(ctx, known, s, end, &ctx.request.values[*b], host)?
        }
        (Elem::Range(_), _) => false,
        _ => try_shape_leaf(ctx, known, s, leaf_type(e), rv, host)?,
    })
}

/// Whether an element type holds no instance: Lean `Elem.NoInstance`.
pub fn no_instance(e: &Elem) -> bool {
    !matches!(e, Elem::Inst(_) | Elem::Row(_))
}

/// The shape of a request value of the type of a member (Lean `Shape`).
fn shape_top(ctx: Ctx, known: &KnownPaths, s: Sup, rv: &ReqVal) -> bool {
    direct_shape(try_shape_top(ctx, known, s, rv, &mut Direct))
}

fn try_shape_list<M: DimensionBuffer>(
    ctx: Ctx,
    known: &KnownPaths,
    s: Sup,
    e: &Elem,
    items: &[usize],
    host: &mut M,
) -> Result<bool, Stop> {
    let mut ok = no_instance(e);
    let mut i = 0;
    while ok && i < items.len() {
        ok = try_shape_elem(ctx, known, s, e, &ctx.request.values[items[i]], host)?;
        i += 1;
    }
    Ok(ok)
}

pub(super) fn try_shape_top<M: DimensionBuffer>(
    ctx: Ctx,
    known: &KnownPaths,
    s: Sup,
    rv: &ReqVal,
    host: &mut M,
) -> Result<bool, Stop> {
    match (s.ty, rv) {
        (Ty::Elem(e), _) => try_shape_elem(ctx, known, s, e, rv, host),
        (Ty::List(e), ReqVal::List(items)) => try_shape_list(ctx, known, s, e, items, host),
        (Ty::List(Elem::Inst(ds)), ReqVal::Rows(_)) => Ok(ds.len() == 1),
        (Ty::List(Elem::Row(_)), ReqVal::Rows(_)) => Ok(true),
        _ => Ok(false),
    }
}

/// A request value has the shape of the type of the member `label` of the instance of a frame
/// (Lean `Shape`, for the definition of the instance).
pub fn shape_of_member(
    ctx: Ctx,
    heap: &Heap,
    frame: usize,
    label: usize,
    rv: usize,
    known: &KnownPaths,
) -> bool {
    let s = supplied_member(ctx, heap, frame, label);
    shape_top(ctx, known, s, &ctx.request.values[rv])
}

pub(super) fn supplied_member<'a>(
    ctx: Ctx<'a>,
    heap: &Heap,
    frame: usize,
    label: usize,
) -> Sup<'a> {
    let instance = frame_instance(heap, frame);
    let definition = instance_definition(heap, instance);
    let ty = match ctx.member(definition, label) {
        Some(m) => &m.ty,
        None => panic!("BUG: a given is of a member of the definition of its frame"),
    };
    Sup {
        frame,
        instance,
        definition,
        label,
        ty,
    }
}

pub(super) fn try_wrong<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    s: Sup,
    host: &mut M,
) -> Result<Stepped, Stop> {
    let out = try_raise_shape(ctx, heap, s.frame, s.ty, host)?;
    Ok(Stepped::Done(Vec::new(), out))
}

/// A value of the wrong shape is the violation `shape` (Lean `ReadsSup.wrong`).
fn wrong(ctx: Ctx, heap: &mut Heap, s: Sup) -> Stepped {
    let o = raise(ctx, heap, s.frame, Requirement::Shape(copy_ty(s.ty)));
    Stepped::Done(Vec::new(), o)
}

/// A step as its reads and outcome, or the place that is needed.
fn split(step: Stepped) -> Result<(Vec<Place>, Outcome), Place> {
    match step {
        Stepped::Need(p, _) => Err(p),
        Stepped::Done(reads, o) => Ok((reads, o)),
    }
}

/// The reading of a value that is no range and no list (Lean `ReadsSup`).
fn reads_leaf(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    known: &KnownPaths,
    s: Sup,
    e: Leaf,
    id: usize,
) -> Stepped {
    let rv = &ctx.request.values[id];
    if !shape_leaf(ctx, known, s, e, rv) {
        return wrong(ctx, heap, s);
    }
    match rv {
        ReqVal::Bool(b) => Stepped::Done(
            Vec::new(),
            Outcome::Val(crate::eval::cells::value_bool(heap, *b)),
        ),
        ReqVal::Num(q) => Stepped::Done(Vec::new(), Outcome::Val(value_num(heap, q.clone()))),
        ReqVal::Text(t) => {
            let v = heap.intern(Draft::Text(t));
            Stepped::Done(Vec::new(), Outcome::Val(v))
        }
        ReqVal::Amount(n, fs) => reads_amount(ctx, heap, memo, known, s, n, fs),
        ReqVal::Ratio(n, u) => reads_ratio(ctx, heap, s, n, *u),
        _ => panic!("BUG: no rule applies: a value of the shape of a leaf is a leaf"),
    }
}

/// A ratio reads no other places. Only the converted amount or the
/// violation of the exact limit is observable by its caller.
pub(super) fn try_supplied_ratio<M: AmountBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    s: Sup,
    n: &Rational,
    u: RatioUnit,
    host: &mut M,
) -> Result<Outcome, Stop> {
    let size = ratio_unit_size(u);
    match rationals::try_product(host, n, &size, false)? {
        Exact::Value(value) => Ok(Outcome::Val(host.amount(heap, &value, MeasDraft::Ratio)?)),
        Exact::TooLarge => host.limit(ctx, heap, s.frame, Op::Mul),
    }
}

fn reads_ratio(ctx: Ctx, heap: &mut Heap, s: Sup, n: &Rational, u: RatioUnit) -> Stepped {
    match try_supplied_ratio(ctx, heap, s, n, u, &mut Direct) {
        Ok(outcome) => Stepped::Done(Vec::new(), outcome),
        Err(_) => panic!("BUG: a direct ratio conversion fits its operands"),
    }
}

/// Read both ends in request order. They can report the same source
/// even when their units or magnitudes are different.
pub(super) fn try_ratio_range<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    s: Sup,
    a: usize,
    b: usize,
    host: &mut M,
) -> Result<Outcome, Stop> {
    let (ReqVal::Ratio(x, u), ReqVal::Ratio(y, v)) =
        (&ctx.request.values[a], &ctx.request.values[b])
    else {
        panic!("BUG: a validated ratio range must have two ratio endpoints");
    };
    let left = try_supplied_ratio(ctx, heap, s, x, *u, host)?;
    let right = try_supplied_ratio(ctx, heap, s, y, *v, host)?;
    try_range_result(heap, left, right, host)
}

pub(super) fn try_range_result<M: Storage>(
    heap: &mut Heap,
    left: Outcome,
    right: Outcome,
    host: &mut M,
) -> Result<Outcome, Stop> {
    match (left, right) {
        (Outcome::Val(i), Outcome::Val(j)) => Ok(Outcome::Val(
            crate::eval::orders::try_ordered_range(host, heap, i, j)?,
        )),
        _ => try_combined(heap, &[left, right], host),
    }
}

/// The reading of a value of an element type, a range included (Lean `ReadsSup`).
fn reads_elem(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    known: &KnownPaths,
    s: Sup,
    e: &Elem,
    id: usize,
) -> Stepped {
    match e {
        Elem::Range(r) => {
            let rv = &ctx.request.values[id];
            if !shape_elem(ctx, known, s, e, rv) {
                return wrong(ctx, heap, s);
            }
            match rv {
                ReqVal::Range(a, b) => {
                    let end = range_end_elem(r);
                    let (ra, oa) = match split(reads_leaf(ctx, heap, memo, known, s, end, *a)) {
                        Ok(x) => x,
                        Err(p) => return Stepped::Need(p, 0),
                    };
                    let (rb, ob) = match split(reads_leaf(ctx, heap, memo, known, s, end, *b)) {
                        Ok(x) => x,
                        Err(p) => return Stepped::Need(p, 0),
                    };
                    let mut reads = ra;
                    let mut i = 0;
                    while i < rb.len() {
                        reads.push(rb[i]);
                        i += 1;
                    }
                    let mut os = Vec::new();
                    os.push(oa);
                    os.push(ob);
                    match strict(heap, &os) {
                        Strict::Violation(o) => Stepped::Done(reads, o),
                        Strict::Values(vs) => {
                            let out = range_out(heap, &vs);
                            done_or_bug!(reads, out, "a supplied range has two ends")
                        }
                    }
                }
                _ => panic!("BUG: no rule applies: a value of the shape of a range is a range"),
            }
        }
        _ => reads_leaf(ctx, heap, memo, known, s, leaf_type(e), id),
    }
}

/// The reading of a supplied value of the type of the member (Lean `ReadsSup`). The items of a
/// list are read from the item `cursor`, up to the first that needs a place; when none does, all
/// of them are read in one pass.
fn reads_top(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    known: &KnownPaths,
    s: Sup,
    id: usize,
    cursor: usize,
) -> Stepped {
    let rv = &ctx.request.values[id];
    if !shape_top(ctx, known, s, rv) {
        return wrong(ctx, heap, s);
    }
    match (s.ty, rv) {
        (Ty::Elem(e), _) => reads_elem(ctx, heap, memo, known, s, e, id),
        (Ty::List(e), ReqVal::List(items)) => {
            let mut i = cursor;
            while i < items.len() {
                if let Err(p) = split(reads_elem(ctx, heap, memo, known, s, e, items[i])) {
                    return Stepped::Need(p, i);
                }
                i += 1;
            }
            let mut reads = Vec::new();
            let mut os = Vec::new();
            let mut i = 0;
            while i < items.len() {
                let (r, o) = match split(reads_elem(ctx, heap, memo, known, s, e, items[i])) {
                    Ok(x) => x,
                    Err(_) => panic!("BUG: an item before the cursor needs a place"),
                };
                let mut k = 0;
                while k < r.len() {
                    reads.push(r[k]);
                    k += 1;
                }
                os.push(o);
                i += 1;
            }
            match strict(heap, &os) {
                Strict::Violation(o) => Stepped::Done(reads, o),
                Strict::Values(vs) => {
                    let mut thunks = Vec::new();
                    let mut k = 0;
                    while k < vs.len() {
                        thunks.push(thunk_ready(heap, vs[k]));
                        k += 1;
                    }
                    Stepped::Done(reads, Outcome::Val(value_list(heap, thunks)))
                }
            }
        }
        (Ty::List(Elem::Inst(ds)), ReqVal::Rows(n)) => rows_list(ctx, heap, s, ds[0], *n),
        (Ty::List(Elem::Row(d)), ReqVal::Rows(n)) => rows_list(ctx, heap, s, *d, *n),
        _ => panic!("BUG: no rule applies: a value of the shape of the type of a member"),
    }
}

/// The rows a request makes: `n` instances of a definition, each at a position of the list
/// (Lean `ReadsSup.rowsInst`, `rowsRow`).
fn rows_list(ctx: Ctx, heap: &mut Heap, s: Sup, definition: usize, n: usize) -> Stepped {
    match try_rows_list(ctx, heap, s, definition, n, &mut Direct) {
        Ok(list) => Stepped::Done(Vec::new(), Outcome::Val(list)),
        Err(_) => panic!("BUG: direct row construction cannot refuse storage"),
    }
}

pub(super) fn try_supplied_rows<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    s: Sup,
    n: usize,
    host: &mut M,
) -> Result<usize, Stop> {
    let definition = match Ctx::row_definition(s.ty) {
        Some(d) => d,
        None => panic!("BUG: a matching row count requires a row definition"),
    };
    try_rows_list(ctx, heap, s, definition, n, host)
}

fn try_rows_list<M: ApplicationBuffer + FrameBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    s: Sup,
    definition: usize,
    n: usize,
    host: &mut M,
) -> Result<usize, Stop> {
    let base = instance_path(heap, s.instance);
    let list_path = host.extend(heap, base, Seg::Label(s.label))?;
    let mut thunks = host.fresh(n)?;
    let mut j = 0;
    loop {
        if j >= n {
            return host.list(heap, &thunks);
        }
        let arguments = owner_arguments(ctx, heap, s, host)?;
        let id = try_row(heap, definition, list_path, j + 1, arguments, host)?;
        thunks.push(id);
        j += 1;
    }
}

/// Capture member places without evaluating them. A sibling reuses the same
/// frame and thunk ids, and keeps its own position in the instance path.
fn owner_arguments<M: ApplicationBuffer + FrameBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    s: Sup,
    host: &mut M,
) -> Result<Vec<Arg>, Stop> {
    let list = match ctx.member(s.definition, s.label) {
        Some(m) => m,
        None => panic!("BUG: a supplied list is a member"),
    };
    let mut arguments = host.fresh(list.row_arguments.len())?;
    let mut k = 0;
    loop {
        if k >= list.row_arguments.len() {
            return Ok(arguments);
        }
        let (label, member) = list.row_arguments[k];
        let expr = match ctx.member_expr(s.definition, member) {
            Some(e) => e,
            None => panic!("BUG: an admitted row argument names an owner member"),
        };
        let frame = host.frame(heap, s.instance, Some(member))?;
        let thunk = host.pending(heap, expr, frame)?;
        arguments.push(Arg { label, thunk });
        k += 1;
    }
}

pub(super) fn try_row<M: ApplicationBuffer>(
    heap: &mut Heap,
    definition: usize,
    list_path: usize,
    position: usize,
    arguments: Vec<Arg>,
    host: &mut M,
) -> Result<usize, Stop> {
    let path = host.extend(heap, list_path, Seg::Position(position))?;
    let row = host.instance(heap, definition, path, arguments)?;
    let value = host.value(heap, row)?;
    host.ready(heap, value)
}

/// How a path that an amount names is read (Lean `PathMade`, `PathPending`): the request makes
/// every row on it; or the first row on it is of a list that a `given` with no fallback holds,
/// which the request does not give; or neither.
#[derive(Clone, Copy)]
pub enum PathClass {
    Made,
    /// The path before the first row that is not made, and the label of its list.
    Pending(usize, usize),
    Wrong,
}

/// Whether a list that nobody gives may yet be given, the member `label` of a site of the
/// definition `site`, unless an application binds it: it is a `given` with no fallback.
pub fn may_yet_be_given(ctx: Ctx, site: Option<usize>, label: usize) -> bool {
    match site {
        None => false,
        Some(d) => match ctx.member(d, label) {
            None => false,
            Some(m) => match &ctx.program.exprs.nodes[m.expr] {
                Node::Given(l, None) => *l == label,
                _ => false,
            },
        },
    }
}

/// Whether the request makes the row at the position `j` of the list at a key, when it gives that
/// list.
pub fn row_made(ctx: Ctx, key: usize, j: usize) -> Option<bool> {
    match ctx.request.lookup(key) {
        Some(id) => match &ctx.request.values[id] {
            ReqVal::Rows(n) => Some(1 <= j && j <= *n),
            _ => Some(false),
        },
        None => None,
    }
}

/// What the caller of the rule of `given` knows of a path that the supplied value names.
pub struct KnownPath {
    pub path: usize,
    /// The definition of the site at the path.
    pub site: Option<usize>,
    pub class: PathClass,
    /// The instance that finding the instance at the path gives: that at the path when the request
    /// makes every row on it, or that of the first list on it that may yet be given. None for a
    /// path that is wrong.
    pub instance: Option<usize>,
    /// The places read to find that instance, when the caller wants them among the reads of the
    /// rule.
    pub reads: Vec<Place>,
}

/// What the caller of the rule of `given` knows of the paths that the supplied value names, so that
/// the rule does not follow them.
pub struct KnownPaths {
    /// A path to its position in `paths`.
    pub index: PathIndex,
    pub paths: Vec<KnownPath>,
}

impl KnownPaths {
    pub fn new() -> KnownPaths {
        KnownPaths {
            index: PathIndex::new(),
            paths: Vec::new(),
        }
    }

    /// The path that is followed for the path at the position `i` of `paths`: itself when the request
    /// makes every row on it, the path to the first list on it that may yet be given, or none.
    pub fn followed(&self, i: usize) -> Option<usize> {
        match self.paths[i].class {
            PathClass::Made => Some(self.paths[i].path),
            PathClass::Pending(before, _) => Some(before),
            PathClass::Wrong => None,
        }
    }

    /// What is known of a path that the value names.
    pub fn of(&self, path: usize) -> &KnownPath {
        match self.index.get(path, 0) {
            Some(k) => &self.paths[k],
            None => panic!("BUG: every path that the supplied value names is known"),
        }
    }
}

impl Default for KnownPaths {
    fn default() -> KnownPaths {
        KnownPaths::new()
    }
}

/// The instance that the application `n` makes in an instance at a site, and the place read, or the
/// place that is needed.
pub(super) fn application_at<M: FrameBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    instance: usize,
    n: usize,
    host: &mut M,
) -> Result<Result<(usize, Place), Place>, Stop> {
    let d = instance_definition(heap, instance);
    let (owner, e) = match ctx.application(d, n) {
        Some(x) => x,
        None => panic!("BUG: no rule applies: a site path names an application"),
    };
    let frame = host.frame(heap, instance, owner)?;
    let p = Place { frame, expr: e };
    Ok(match get(memo, p) {
        None => Err(p),
        Some(Outcome::Val(v)) => match instance_of_value(heap, v) {
            Some(j) => Ok((j, p)),
            None => panic!("BUG: no rule applies: an application is an instance"),
        },
        Some(Outcome::Violation(_)) => {
            panic!("BUG: no rule applies: an application is an instance")
        }
    })
}

/// The row at the position `k` of the list of the member `l` of an instance at a site, and the
/// places read, or the place that is needed.
pub(super) fn row_of<M: FrameBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    instance: usize,
    l: usize,
    k: usize,
    host: &mut M,
) -> Result<Result<(usize, SegmentReads), Place>, Stop> {
    if k == 0 {
        panic!("BUG: no rule applies: the position of a row on a site path is at least 1");
    }
    let d = instance_definition(heap, instance);
    let expr = match ctx.member(d, l) {
        Some(m) => m.expr,
        None => panic!("BUG: no rule applies: a row is of a member"),
    };
    let frame = host.frame(heap, instance, Some(l))?;
    let mp = Place { frame, expr };
    let rows = match get(memo, mp) {
        None => return Ok(Err(mp)),
        Some(Outcome::Val(v)) => match &heap.cells[v] {
            Cell::List(s) => *s,
            _ => panic!("BUG: no rule applies: the list of rows is a list"),
        },
        Some(Outcome::Violation(_)) => {
            panic!("BUG: no rule applies: the list of rows is a list")
        }
    };
    if k > rows.len {
        panic!("BUG: no rule applies: the request makes the row");
    }
    let thunk = heap.ids_of(rows)[k - 1];
    let (reads, o) = match thunk_read(heap, thunk) {
        Ok(v) => (SegmentReads::One(mp), Outcome::Val(v)),
        Err(p) => match get(memo, p) {
            None => return Ok(Err(p)),
            Some(o) => (SegmentReads::Two(mp, p), o),
        },
    };
    let next = match o {
        Outcome::Val(v) => match instance_of_value(heap, v) {
            Some(j) => j,
            None => panic!("BUG: no rule applies: a row is an instance"),
        },
        Outcome::Violation(_) => panic!("BUG: no rule applies: a row is an instance"),
    };
    Ok(Ok((next, reads)))
}

fn amount_columns(
    fs: &[ReqFactor],
    mut names: Vec<(usize, usize)>,
    mut exps: Vec<i64>,
) -> (Vec<(usize, usize)>, Vec<i64>) {
    let mut k = 0;
    while k < fs.len() {
        names.push((fs[k].measure, fs[k].unit));
        exps.push(fs[k].exponent);
        k += 1;
    }
    (names, exps)
}

fn pending_member(ctx: Ctx, heap: &Heap, i: usize, label: usize) -> usize {
    let d = instance_definition(heap, i);
    let expr = match ctx.member(d, label) {
        Some(m) => m.expr,
        None => panic!("BUG: no rule applies: a pending list is a member"),
    };
    if instance_argument(heap, i, label).is_some() {
        panic!("BUG: no rule applies: no argument binds a list that is not sealed");
    }
    expr
}

/// What a path gives when an amount names it (Lean `PathRead`): the instance, or the violation
/// that the list of its rows is `present`, with the places read; or the place that is needed.
fn path_read(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    to: &KnownPath,
) -> Result<(Vec<Place>, Outcome), Place> {
    let i = match to.instance {
        Some(i) => i,
        None => panic!("BUG: the instance on a path that is read is known"),
    };
    let mut reads = copy_places(&to.reads);
    match to.class {
        PathClass::Made => Ok((reads, Outcome::Val(value_inst(heap, i)))),
        PathClass::Pending(_, label) => {
            let expr = pending_member(ctx, heap, i, label);
            let mp = member_place(heap, i, label, expr);
            match get(memo, mp) {
                None => Err(mp),
                Some(o) => {
                    reads.push(mp);
                    Ok((reads, o))
                }
            }
        }
        PathClass::Wrong => panic!("BUG: a path that is wrong is not read"),
    }
}

/// What the paths of an amount gave: the places they read and their outcomes, in order of the
/// factors.
struct PathsGave {
    reads: Vec<Place>,
    outcomes: Vec<Outcome>,
}

/// What an amount reads of the path of one of its factors: the places read and the outcome, or
/// the place that is needed. A path that no request can make is the violation `shape` of the
/// amount, and reads nothing (Lean `PathsReadW.wrong`).
fn read_factor(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    known: &KnownPaths,
    s: Sup,
    q: usize,
) -> Result<(Vec<Place>, Outcome), Place> {
    let to = known.of(q);
    match to.class {
        PathClass::Wrong => {
            let o = raise(ctx, heap, s.frame, Requirement::Shape(copy_ty(s.ty)));
            Ok((Vec::new(), o))
        }
        _ => path_read(ctx, heap, memo, to),
    }
}

/// An amount: what each path it names gives, then the size of each unit in the instances that
/// are values, and the outcome of all of them as a strict operator (Lean `ReadsSup.amount`).
fn reads_amount(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    known: &KnownPaths,
    s: Sup,
    n: &Rational,
    fs: &[ReqFactor],
) -> Stepped {
    let mut reads: Vec<Place> = Vec::new();
    let mut os: Vec<Outcome> = Vec::new();
    let mut i = 0;
    while i < fs.len() {
        match read_factor(ctx, heap, memo, known, s, fs[i].path) {
            Err(p) => return Stepped::Need(p, 0),
            Ok((r, o)) => {
                let mut k = 0;
                while k < r.len() {
                    reads.push(r[k]);
                    k += 1;
                }
                os.push(o);
            }
        }
        i += 1;
    }
    amount_sizes(
        ctx,
        heap,
        memo,
        s,
        n,
        fs,
        PathsGave {
            reads,
            outcomes: os,
        },
    )
}

/// The size of each unit of an amount in the instances that its paths gave, and the outcome of
/// all of them as a strict operator, after the places and the outcomes of its paths.
fn amount_sizes(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    s: Sup,
    n: &Rational,
    fs: &[ReqFactor],
    gave: PathsGave,
) -> Stepped {
    let mut reads = gave.reads;
    let os = gave.outcomes;
    let (names, exps) = amount_columns(fs, Vec::new(), Vec::new());
    let sizes = size_places(ctx, heap, &names, &os);
    let os_sizes = match gather(memo, &sizes) {
        Gathered::Need(p) => return Stepped::Need(p, 0),
        Gathered::Got(x) => x,
    };
    let mut k = 0;
    while k < sizes.len() {
        reads.push(sizes[k]);
        k += 1;
    }
    let mut all = os;
    let mut k = 0;
    while k < os_sizes.len() {
        all.push(os_sizes[k]);
        k += 1;
    }
    match strict(heap, &all) {
        Strict::Violation(o) => Stepped::Done(reads, o),
        Strict::Values(vs) => {
            let dimension = ctx.factors_dimension_narrow(&measure_exponents(fs));
            let size_values = copy_tail(&vs, fs.len());
            let out = crate::eval::units::supplied_out(
                ctx,
                heap,
                s.frame,
                n,
                &exps,
                &dimension,
                &size_values,
            );
            done_or_bug!(reads, out, "a supplied amount has the sizes of its units")
        }
    }
}

/// Only measured inputs remain after the shape check and the independent reads.
/// All endpoints and items consult the same named paths and memo.
#[derive(Clone, Copy)]
pub(super) struct MeasuredInput<'a> {
    pub ctx: Ctx<'a>,
    pub memo: &'a Memo,
    pub known: &'a KnownPaths,
    pub member: Sup<'a>,
}

impl MeasuredInput<'_> {
    pub(super) fn element<M: Storage>(
        self,
        heap: &mut Heap,
        input: &ReqVal,
        host: &mut M,
    ) -> Result<Stepped, Stop> {
        if let ReqVal::Range(a, b) = input {
            let left = self.amount(heap, &self.ctx.request.values[*a], host)?;
            let (ra, oa) = match left {
                Stepped::Need(p, k) => return Ok(Stepped::Need(p, k)),
                Stepped::Done(r, o) => (r, o),
            };
            let right = self.amount(heap, &self.ctx.request.values[*b], host)?;
            let (rb, ob) = match right {
                Stepped::Need(p, k) => return Ok(Stepped::Need(p, k)),
                Stepped::Done(r, o) => (r, o),
            };
            let reads = append_operands(host, ra, &rb)?;
            let result = try_range_result(heap, oa, ob, host)?;
            return Ok(Stepped::Done(reads, result));
        }
        self.amount(heap, input, host)
    }

    fn amount<M: Storage>(
        self,
        heap: &mut Heap,
        input: &ReqVal,
        host: &mut M,
    ) -> Result<Stepped, Stop> {
        let ReqVal::Amount(n, fs) = input else {
            panic!("BUG: a validated dimensioned scalar must be an amount");
        };
        let mut reads = Vec::new();
        let mut outcomes = host.fresh(fs.len())?;
        let mut i = 0;
        loop {
            if i >= fs.len() {
                return self.sizes(heap, n, fs, PathsGave { reads, outcomes }, host);
            }
            match self.factor(heap, reads, fs[i].path, host)? {
                Stepped::Need(p, k) => return Ok(Stepped::Need(p, k)),
                Stepped::Done(r, o) => {
                    reads = r;
                    outcomes.push(o);
                }
            }
            i += 1;
        }
    }

    fn sizes<M: Storage>(
        self,
        heap: &mut Heap,
        n: &Rational,
        fs: &[ReqFactor],
        gave: PathsGave,
        host: &mut M,
    ) -> Result<Stepped, Stop> {
        let names = host.fresh(fs.len())?;
        let exps = host.fresh(fs.len())?;
        let (names, exponents) = amount_columns(fs, names, exps);
        let measures = try_measure_exponents(fs, host)?;
        let terms = UnitTerms {
            frame: self.member.frame,
            supplied: Some(n),
            names: &names,
            exponents: &exponents,
            measures: &measures,
        };
        try_finish_unit(
            self.ctx,
            heap,
            self.memo,
            terms,
            gave.reads,
            gave.outcomes,
            host,
        )
    }

    /// The caller owns the accumulated reads. Append each path in factor
    /// order, including a pending member only when its answer is available.
    fn factor<M: Storage>(
        self,
        heap: &mut Heap,
        reads: Vec<Place>,
        path: usize,
        host: &mut M,
    ) -> Result<Stepped, Stop> {
        let to = self.known.of(path);
        if let PathClass::Wrong = to.class {
            let o = try_raise_shape(self.ctx, heap, self.member.frame, self.member.ty, host)?;
            return Ok(Stepped::Done(reads, o));
        }
        let Some(i) = to.instance else {
            panic!("BUG: the instance on a path that is read is known");
        };
        let mut reads = append_operands(host, reads, &to.reads)?;
        if let PathClass::Pending(_, label) = to.class {
            let expr = pending_member(self.ctx, heap, i, label);
            let frame = heap.try_frame(i, Some(label), host)?;
            let p = Place { frame, expr };
            let Some(o) = get(self.memo, p) else {
                return Ok(Stepped::Need(p, 0));
            };
            host.store(&mut reads, p)?;
            return Ok(Stepped::Done(reads, o));
        }
        let value = heap.try_inst(i, host)?;
        Ok(Stepped::Done(reads, Outcome::Val(value)))
    }
}
