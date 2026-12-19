//! Small functions over the cells of the heap: paths, instances, frames, thunks and values. A
//! cell that is not of the form a function expects is a bug (the ids come from the evaluation
//! itself), so it panics.

use crate::eval::copies::{copy_dimension, copy_words};
use crate::eval::heap::{
    number_draft, Arg, Bind, Cell, Draft, Enclosing, Heap, MeasDraft, Measure, Seg,
};
use crate::eval::outcome::Place;
use crate::math::rationals::Rational;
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
    let mut back = Vec::new();
    let mut current = path;
    while current != 0 {
        match &heap.cells[current] {
            Cell::PathPush(before, seg) => {
                #[cfg(test)]
                count_path_step();
                back.push(*seg);
                current = *before;
            }
            _ => panic!("BUG: a path id is the empty key or a push"),
        }
    }
    let mut forward = Vec::new();
    let mut i = back.len();
    while i > 0 {
        i -= 1;
        forward.push(back[i]);
    }
    forward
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
    let mut current = frame;
    let mut i = 0;
    let mut found = None;
    let mut done = false;
    while !done {
        match &heap.cells[current] {
            Cell::FrameRoot(_, _) => done = true,
            Cell::Frame(_, _, b, parent) => {
                if i == k {
                    found = Some(b.thunk);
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

/// The binders of a frame, the nearest first.
fn frame_binds(heap: &Heap, frame: usize) -> Vec<Bind> {
    let mut binds = Vec::new();
    let mut current = frame;
    let mut done = false;
    while !done {
        match &heap.cells[current] {
            Cell::FrameRoot(_, _) => done = true,
            Cell::Frame(_, _, b, parent) => {
                binds.push(*b);
                current = *parent;
            }
            _ => panic!("BUG: a frame id is a frame"),
        }
    }
    binds
}

/// The positions of the list elements that the binders are bound to, the nearest first.
pub fn frame_positions(heap: &Heap, frame: usize) -> Vec<usize> {
    let binds = frame_binds(heap, frame);
    let mut positions = Vec::new();
    let mut i = 0;
    while i < binds.len() {
        positions.push(binds[i].position);
        i += 1;
    }
    positions
}

/// The list elements that enclose a place: the operator that binds each, and the position.
pub fn frame_enclosing(heap: &Heap, frame: usize) -> Vec<Enclosing> {
    let binds = frame_binds(heap, frame);
    let mut enclosing = Vec::new();
    let mut i = 0;
    while i < binds.len() {
        enclosing.push(Enclosing {
            operator: binds[i].operator,
            position: binds[i].position,
        });
        i += 1;
    }
    enclosing
}

/// The frame of an element: Lean `Frame.extend f op t j`.
pub fn frame_extend(
    heap: &mut Heap,
    frame: usize,
    operator: usize,
    thunk: usize,
    j: usize,
) -> usize {
    let instance = frame_instance(heap, frame);
    let owner = frame_owner(heap, frame);
    let bind = Bind {
        thunk,
        position: j,
        operator,
    };
    heap.intern(Draft::Frame(instance, owner, bind, frame))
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
    let instance = match &heap.cells[value] {
        Cell::List(s) => {
            if k < s.len {
                return heap.ids_of(*s)[k];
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
    let v = value_inst(heap, instance);
    thunk_ready(heap, v)
}

/// The first `count` thunks of a value that is a list or a table, or all when it has fewer.
pub fn as_list_prefix(heap: &mut Heap, value: usize, count: usize) -> Vec<usize> {
    let n = match list_len(heap, value) {
        Some(n) => n,
        None => panic!("BUG: the value of a list operand is a list or a table"),
    };
    let mut thunks = Vec::new();
    let mut i = 0;
    while i < n && i < count {
        thunks.push(element(heap, value, i));
        i += 1;
    }
    thunks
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
    match &heap.cells[value] {
        Cell::Num(x) => Some(heap.rational(*x)),
        Cell::Amount(x, _) => Some(heap.rational(*x)),
        _ => None,
    }
}

/// What a primitive reads of a value: Lean `view`.
pub fn operand_of(heap: &Heap, value: usize) -> Option<Operand> {
    match &heap.cells[value] {
        Cell::Bool(b) => Some(Operand {
            sc: Sc::Bool(*b),
            dimension: Vec::new(),
        }),
        Cell::Radical(_, d) | Cell::Pair(_, d) => Some(Operand {
            sc: super::orders::sc_of(heap, value).expect("BUG: exact numbers have a scalar"),
            dimension: copy_dimension(heap.dims_of(*d)),
        }),
        Cell::Num(x) => Some(Operand {
            sc: Sc::Num(heap.rational(*x)),
            dimension: Vec::new(),
        }),
        Cell::Amount(x, Measure::Ratio) => Some(Operand {
            sc: Sc::Ratio(heap.rational(*x)),
            dimension: Vec::new(),
        }),
        Cell::Amount(x, Measure::Dimension(d)) => Some(Operand {
            sc: Sc::Num(heap.rational(*x)),
            dimension: copy_dimension(heap.dims_of(*d)),
        }),
        Cell::Text(s) => Some(Operand {
            sc: Sc::Text(copy_words(heap.words_of(*s))),
            dimension: Vec::new(),
        }),
        _ => None,
    }
}

/// A scalar and a dimension as a value: Lean `make`. A number of no dimension is a number.
pub fn value_of_operand(heap: &mut Heap, operand: Operand) -> usize {
    match operand.sc {
        Sc::Radical(x) => {
            let id = super::exact::store(heap, *x);
            heap.intern(Draft::Radical(id, &operand.dimension))
        }
        Sc::Pair(x) => {
            let id = super::exact::store_pair(heap, *x);
            heap.intern(Draft::Pair(id, &operand.dimension))
        }
        Sc::Bool(b) => value_bool(heap, b),
        Sc::Num(q) => {
            if operand.dimension.is_empty() {
                value_num(heap, q)
            } else {
                heap.intern(Draft::Amount(
                    number_draft(&q),
                    MeasDraft::Dimension(&operand.dimension),
                ))
            }
        }
        Sc::Ratio(q) => heap.intern(Draft::Amount(number_draft(&q), MeasDraft::Ratio)),
        Sc::Text(s) => heap.intern(Draft::Text(&s)),
    }
}
