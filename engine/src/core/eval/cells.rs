//! Small functions over the cells of the heap: paths, instances, frames, thunks and values. A
//! cell that is not of the form a function expects is a bug (the ids come from the evaluation
//! itself), so it panics.

use crate::eval::heap::{
    number_draft, Arg, Bind, Cell, Draft, Enclosing, Heap, MeasDraft, Measure, Seg,
};
use crate::eval::outcome::Place;
use crate::eval::storage::{Stop, Storage};
use crate::math::rationals::Rational;
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;
use crate::plan::types::{copied, copy_slice};
use crate::plan::typing::Slot;
use crate::primitives::{Operand, Sc};

/// The key with one more part.
pub fn path_push(heap: &mut Heap, path: usize, seg: Seg) -> usize {
    heap.intern(Draft::PathPush(path, seg))
}

#[cfg(test)]
thread_local! {
    static PATH_STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// A part of a path is read (tests).
#[cfg(test)]
pub(crate) fn count_path_step() {
    PATH_STEPS.with(|c| c.set(c.get() + 1));
}

/// The parts of paths read on the thread (tests), and reset.
#[cfg(test)]
pub(crate) fn take_path_steps() -> usize {
    PATH_STEPS.with(|c| c.replace(0))
}

/// The parts of a key, the first first.
pub fn path_segments(heap: &Heap, path: usize) -> Vec<Seg> {
    match try_path_segments(heap, path, &mut Direct) {
        Ok(parts) => parts,
        Err(_) => panic!("BUG: direct path storage cannot refuse a write"),
    }
}

/// The path before the last part of a path, and that part; none for the empty key.
pub(crate) fn path_step(heap: &Heap, path: usize) -> Option<(usize, Seg)> {
    match heap.cells[path] {
        Cell::PathEnd => None,
        Cell::PathPush(before, part) => {
            #[cfg(test)]
            count_path_step();
            Some((before, part))
        }
        _ => panic!("BUG: a path id is the empty key or a push"),
    }
}

pub(crate) fn try_path_segments<M: Slot<Seg>>(
    heap: &Heap,
    mut path: usize,
    host: &mut M,
) -> Result<Vec<Seg>, Stop> {
    let mut parts = Vec::new();
    loop {
        match path_step(heap, path) {
            None => {
                parts.reverse();
                return Ok(parts);
            }
            Some((before, part)) => {
                host.store(&mut parts, part)?;
                path = before;
            }
        }
    }
}

/// The key of the first `count` parts of a list of parts.
pub fn path_of_prefix(heap: &mut Heap, segs: &[Seg], count: usize) -> usize {
    let mut path = 0;
    let mut i = 0;
    while i < count {
        path = path_push(heap, path, segs[i]);
        i += 1;
    }
    path
}

/// The definition of an instance.
pub fn instance_definition(heap: &Heap, instance: usize) -> usize {
    match &heap.cells[instance] {
        Cell::Instance(d, _, _) => *d,
        _ => panic!("BUG: an instance id is an instance"),
    }
}

/// The path of an instance.
pub fn instance_path(heap: &Heap, instance: usize) -> usize {
    match &heap.cells[instance] {
        Cell::Instance(_, p, _) => *p,
        _ => panic!("BUG: an instance id is an instance"),
    }
}

/// The thunk of the first argument of an instance that binds a member: Lean `Instance.argument`.
pub fn instance_argument(heap: &Heap, instance: usize, label: usize) -> Option<usize> {
    match &heap.cells[instance] {
        Cell::Instance(_, _, s) => {
            let args = heap.args_of(*s);
            let mut found = None;
            let mut i = 0;
            while found.is_none() && i < args.len() {
                if args[i].label == label {
                    found = Some(args[i].thunk);
                }
                i += 1;
            }
            found
        }
        _ => panic!("BUG: an instance id is an instance"),
    }
}

/// An instance.
pub fn make_instance(heap: &mut Heap, definition: usize, path: usize, args: Vec<Arg>) -> usize {
    heap.intern(Draft::Instance(definition, path, &args))
}

/// The frame of an instance for the expression of a member, or for the size of a unit (none):
/// Lean `Instance.frameOf`.
pub fn make_frame(heap: &mut Heap, instance: usize, owner: Option<usize>) -> usize {
    heap.intern(Draft::FrameRoot(instance, owner))
}

pub(super) trait FrameBuffer {
    fn frame(
        &mut self,
        heap: &mut Heap,
        instance: usize,
        owner: Option<usize>,
    ) -> Result<usize, Stop>;
}

impl FrameBuffer for Direct {
    fn frame(
        &mut self,
        heap: &mut Heap,
        instance: usize,
        owner: Option<usize>,
    ) -> Result<usize, Stop> {
        Ok(make_frame(heap, instance, owner))
    }
}

impl<M: Storage> FrameBuffer for M {
    fn frame(
        &mut self,
        heap: &mut Heap,
        instance: usize,
        owner: Option<usize>,
    ) -> Result<usize, Stop> {
        heap.try_frame(instance, owner, self)
    }
}

/// The instance of a frame.
pub fn frame_instance(heap: &Heap, frame: usize) -> usize {
    match &heap.cells[frame] {
        Cell::FrameRoot(i, _) => *i,
        Cell::Frame(i, _, _, _) => *i,
        _ => panic!("BUG: a frame id is a frame"),
    }
}

/// The member whose expression is evaluated in a frame.
pub fn frame_owner(heap: &Heap, frame: usize) -> Option<usize> {
    match &heap.cells[frame] {
        Cell::FrameRoot(_, o) => *o,
        Cell::Frame(_, o, _, _) => *o,
        _ => panic!("BUG: a frame id is a frame"),
    }
}

/// Whether a frame has no binder.
pub fn frame_is_bare(heap: &Heap, frame: usize) -> bool {
    match &heap.cells[frame] {
        Cell::FrameRoot(_, _) => true,
        Cell::Frame(_, _, _, _) => false,
        _ => panic!("BUG: a frame id is a frame"),
    }
}

/// The thunk that the binder at a position is bound to, the nearest first: Lean `Φ.binders[k]?`.
pub fn frame_binder(heap: &Heap, frame: usize, k: usize) -> Option<usize> {
    frame_binding(heap, frame, k).map(|binding| binding.thunk)
}

/// The binding at depth `k`, counting from the innermost list.
pub(super) fn frame_binding(heap: &Heap, frame: usize, k: usize) -> Option<Bind> {
    let mut current = frame;
    let mut i = 0;
    let mut found = None;
    let mut done = false;
    while !done {
        match &heap.cells[current] {
            Cell::FrameRoot(_, _) => done = true,
            Cell::Frame(_, _, b, parent) => {
                if i == k {
                    found = Some(*b);
                    done = true;
                } else {
                    current = *parent;
                    i += 1;
                }
            }
            _ => panic!("BUG: a frame id is a frame"),
        }
    }
    found
}

/// The positions of the list elements bound in a frame, nearest first.
pub fn frame_positions(heap: &Heap, frame: usize) -> Vec<usize> {
    match try_positions(heap, frame, &mut Direct) {
        Ok(rows) => rows,
        Err(_) => panic!("BUG: direct position collection cannot be refused"),
    }
}

pub(crate) fn try_positions<M: Slot<usize>>(
    heap: &Heap,
    mut frame: usize,
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let mut positions = Vec::new();
    loop {
        match enclosing_parent(heap, frame) {
            None => return Ok(positions),
            Some((row, parent)) => {
                host.store(&mut positions, row.position)?;
                frame = parent;
            }
        }
    }
}

/// The list elements that enclose a place: the operator that binds each, and the position.
pub fn frame_enclosing(heap: &Heap, frame: usize) -> Vec<Enclosing> {
    match try_enclosing(heap, frame, Vec::new(), &mut Direct) {
        Ok(rows) => rows,
        Err(_) => panic!("BUG: direct row collection cannot be refused"),
    }
}

fn enclosing_parent(heap: &Heap, frame: usize) -> Option<(Enclosing, usize)> {
    match &heap.cells[frame] {
        Cell::FrameRoot(_, _) => None,
        Cell::Frame(_, _, binding, parent) => Some((
            Enclosing {
                operator: binding.operator,
                position: binding.position,
            },
            *parent,
        )),
        _ => panic!("BUG: a frame id is a frame"),
    }
}

pub(super) fn try_enclosing<M: Slot<Enclosing>>(
    heap: &Heap,
    mut frame: usize,
    mut rows: Vec<Enclosing>,
    host: &mut M,
) -> Result<Vec<Enclosing>, Stop> {
    loop {
        match enclosing_parent(heap, frame) {
            None => return Ok(rows),
            Some((row, parent)) => {
                host.store(&mut rows, row)?;
                frame = parent;
            }
        }
    }
}

/// The frame of an element: Lean `Frame.extend f op t j`.
pub fn frame_extend(
    heap: &mut Heap,
    frame: usize,
    operator: usize,
    thunk: usize,
    j: usize,
) -> usize {
    let (instance, owner, bind) = frame_parts(heap, frame, operator, thunk, j);
    heap.intern(Draft::Frame(instance, owner, bind, frame))
}

pub(super) fn frame_parts(
    heap: &Heap,
    frame: usize,
    operator: usize,
    thunk: usize,
    position: usize,
) -> (usize, Option<usize>, Bind) {
    let instance = frame_instance(heap, frame);
    let owner = frame_owner(heap, frame);
    (
        instance,
        owner,
        Bind {
            thunk,
            position,
            operator,
        },
    )
}

/// The place of an expression in the frame of an instance for a member.
pub fn member_place(heap: &mut Heap, instance: usize, label: usize, expr: usize) -> Place {
    let frame = make_frame(heap, instance, Some(label));
    Place { frame, expr }
}

/// A boolean value.
pub fn value_bool(heap: &mut Heap, b: bool) -> usize {
    heap.intern(Draft::Bool(b))
}

/// A number value.
pub fn value_num(heap: &mut Heap, q: Rational) -> usize {
    heap.intern(Draft::Num(number_draft(&q)))
}

/// The value of an instance.
pub fn value_inst(heap: &mut Heap, instance: usize) -> usize {
    heap.intern(Draft::Inst(instance))
}

/// A list value of thunks.
pub fn value_list(heap: &mut Heap, thunks: Vec<usize>) -> usize {
    heap.intern(Draft::List(&thunks))
}

/// A ready thunk.
pub fn thunk_ready(heap: &mut Heap, value: usize) -> usize {
    heap.intern(Draft::Ready(value))
}

/// A thunk that is an expression in a frame.
pub fn thunk_pending(heap: &mut Heap, expr: usize, frame: usize) -> usize {
    heap.intern(Draft::Pending(expr, frame))
}

/// The number of elements of a value that is a list or a table (read as the list of its rows).
pub fn list_len(heap: &Heap, value: usize) -> Option<usize> {
    match &heap.cells[value] {
        Cell::List(s) => Some(s.len),
        Cell::Keyed(r, _) => Some(r.len),
        _ => None,
    }
}

/// The thunk at position `k` (from 0) of a value that is a list or a table, below its length: the
/// thunk of a list, or for a row of a table the ready thunk of its instance value. It adds no
/// cell for a list, and at most two for a row.
pub fn element(heap: &mut Heap, value: usize, k: usize) -> usize {
    match try_element(heap, value, k, &mut Direct) {
        Ok(id) => id,
        Err(_) => panic!("BUG: direct row selection cannot stop"),
    }
}

pub(crate) trait RowBuffer {
    fn table_element(&mut self, heap: &mut Heap, instance: usize) -> Result<usize, Stop>;
}

impl RowBuffer for Direct {
    fn table_element(&mut self, heap: &mut Heap, instance: usize) -> Result<usize, Stop> {
        let v = value_inst(heap, instance);
        Ok(thunk_ready(heap, v))
    }
}

impl<M: Storage> RowBuffer for M {
    fn table_element(&mut self, heap: &mut Heap, instance: usize) -> Result<usize, Stop> {
        let v = heap.try_inst(instance, self)?;
        heap.try_ready(v, self)
    }
}

pub(crate) fn try_element<M: RowBuffer>(
    heap: &mut Heap,
    value: usize,
    k: usize,
    host: &mut M,
) -> Result<usize, Stop> {
    let instance = match &heap.cells[value] {
        Cell::List(s) => {
            if k < s.len {
                return Ok(heap.ids_of(*s)[k]);
            }
            panic!("BUG: the element position is below the length of the list")
        }
        Cell::Keyed(r, _) => {
            if k < r.len {
                heap.rows_of(*r)[k].instance
            } else {
                panic!("BUG: the element position is below the length of the table")
            }
        }
        _ => panic!("BUG: the value of a list operand is a list or a table"),
    };
    host.table_element(heap, instance)
}

/// The instance of a value that is one.
pub fn instance_of_value(heap: &Heap, value: usize) -> Option<usize> {
    match &heap.cells[value] {
        Cell::Inst(i) => Some(*i),
        _ => None,
    }
}

/// Whether a value is the boolean.
pub fn is_bool_value(heap: &Heap, value: usize, b: bool) -> bool {
    match &heap.cells[value] {
        Cell::Bool(x) => *x == b,
        _ => false,
    }
}

/// The number that a value is: Lean `numOf`.
pub fn num_of(heap: &Heap, value: usize) -> Option<Rational> {
    match try_num_of(heap, value, &mut Direct) {
        Ok(q) => q,
        Err(_) => panic!("BUG: a stored magnitude fits a vector"),
    }
}

pub(crate) fn try_num_of<M: TableBuffer<u32>>(
    heap: &Heap,
    value: usize,
    host: &mut M,
) -> Result<Option<Rational>, Stop> {
    match &heap.cells[value] {
        Cell::Num(x) | Cell::Amount(x, _) => Ok(Some(heap.try_rational(*x, host)?)),
        _ => Ok(None),
    }
}

/// What a primitive reads of a value: Lean `view`.
pub fn operand_of(heap: &Heap, value: usize) -> Option<Operand> {
    copied(try_operand_of(heap, value, &mut Direct))
}

pub(super) fn try_operand_of<M: TableBuffer<u32> + TableBuffer<(usize, i64)>>(
    heap: &Heap,
    value: usize,
    host: &mut M,
) -> Result<Option<Operand>, Stop> {
    Ok(match &heap.cells[value] {
        Cell::Bool(b) => Some(Operand {
            sc: Sc::Bool(*b),
            dimension: Vec::new(),
        }),
        Cell::Num(x) => Some(Operand {
            sc: Sc::Num(heap.try_rational(*x, host)?),
            dimension: Vec::new(),
        }),
        Cell::Amount(x, Measure::Ratio) => Some(Operand {
            sc: Sc::Ratio(heap.try_rational(*x, host)?),
            dimension: Vec::new(),
        }),
        Cell::Amount(x, Measure::Dimension(d)) => Some(Operand {
            sc: Sc::Num(heap.try_rational(*x, host)?),
            dimension: copy_slice(heap.dims_of(*d), host)?,
        }),
        Cell::Text(s) => Some(Operand {
            sc: Sc::Text(copy_slice(heap.words_of(*s), host)?),
            dimension: Vec::new(),
        }),
        _ => None,
    })
}

pub(super) trait OperandBuffer: crate::eval::units::AmountBuffer {
    fn boolean(&mut self, heap: &mut Heap, value: bool) -> Result<usize, Stop>;
    fn number(&mut self, heap: &mut Heap, value: &Rational) -> Result<usize, Stop>;
    fn text(&mut self, heap: &mut Heap, value: &[u32]) -> Result<usize, Stop>;
}

impl OperandBuffer for Direct {
    fn boolean(&mut self, heap: &mut Heap, value: bool) -> Result<usize, Stop> {
        Ok(value_bool(heap, value))
    }

    fn number(&mut self, heap: &mut Heap, value: &Rational) -> Result<usize, Stop> {
        Ok(heap.intern(Draft::Num(number_draft(value))))
    }

    fn text(&mut self, heap: &mut Heap, value: &[u32]) -> Result<usize, Stop> {
        Ok(heap.intern(Draft::Text(value)))
    }
}

impl<M: Storage> OperandBuffer for M {
    fn boolean(&mut self, heap: &mut Heap, value: bool) -> Result<usize, Stop> {
        heap.try_bool(value, self)
    }

    fn number(&mut self, heap: &mut Heap, value: &Rational) -> Result<usize, Stop> {
        heap.try_number(value, self)
    }

    fn text(&mut self, heap: &mut Heap, value: &[u32]) -> Result<usize, Stop> {
        heap.try_text(value, self)
    }
}

/// A scalar and a dimension as a value: Lean `make`. A number of no dimension is a number.
pub fn value_of_operand(heap: &mut Heap, operand: Operand) -> usize {
    copied(try_value_of_operand(heap, operand, &mut Direct))
}

pub(super) fn try_value_of_operand<M: OperandBuffer>(
    heap: &mut Heap,
    operand: Operand,
    host: &mut M,
) -> Result<usize, Stop> {
    match operand.sc {
        Sc::Bool(b) => host.boolean(heap, b),
        Sc::Num(q) => {
            if operand.dimension.is_empty() {
                host.number(heap, &q)
            } else {
                host.amount(heap, &q, MeasDraft::Dimension(&operand.dimension))
            }
        }
        Sc::Ratio(q) => host.amount(heap, &q, MeasDraft::Ratio),
        Sc::Text(s) => host.text(heap, &s),
    }
}
