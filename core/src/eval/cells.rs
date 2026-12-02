//! Small functions over the cells of the heap: paths, instances, frames, thunks and values. A
//! cell that is not of the form a function expects is a bug (the ids come from the evaluation
//! itself), so it panics.

use crate::eval::copies::{copy_dimension, copy_ids, copy_words};
use crate::eval::heap::{Arg, Bind, Cell, Enclosing, Heap, Seg};
use crate::eval::outcome::Place;
use crate::ir::syntax::Meas;
use crate::math::rationals::Rational;
use crate::primitives::{Operand, Sc};

/// The key with one more part.
pub fn path_push(heap: &mut Heap, path: usize, seg: Seg) -> usize {
    heap.intern(Cell::PathPush(path, seg))
}

/// The parts of a key, the first first.
pub fn path_segments(heap: &Heap, path: usize) -> Vec<Seg> {
    let mut back = Vec::new();
    let mut current = path;
    while current != 0 {
        match &heap.cells[current] {
            Cell::PathPush(before, seg) => {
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
        Cell::Instance(_, _, args) => {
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
    heap.intern(Cell::Instance(definition, path, args))
}

/// The frame of an instance for the expression of a member, or for the size of a unit (none):
/// Lean `Instance.frameOf`.
pub fn make_frame(heap: &mut Heap, instance: usize, owner: Option<usize>) -> usize {
    heap.intern(Cell::Frame(instance, Vec::new(), owner))
}

/// The instance of a frame.
pub fn frame_instance(heap: &Heap, frame: usize) -> usize {
    match &heap.cells[frame] {
        Cell::Frame(i, _, _) => *i,
        _ => panic!("BUG: a frame id is a frame"),
    }
}

/// The member whose expression is evaluated in a frame.
pub fn frame_owner(heap: &Heap, frame: usize) -> Option<usize> {
    match &heap.cells[frame] {
        Cell::Frame(_, _, o) => *o,
        _ => panic!("BUG: a frame id is a frame"),
    }
}

/// Whether a frame has no binder.
pub fn frame_is_bare(heap: &Heap, frame: usize) -> bool {
    match &heap.cells[frame] {
        Cell::Frame(_, binds, _) => binds.is_empty(),
        _ => panic!("BUG: a frame id is a frame"),
    }
}

/// The thunk that the binder at a position is bound to, the nearest first: Lean `Φ.binders[k]?`.
pub fn frame_binder(heap: &Heap, frame: usize, k: usize) -> Option<usize> {
    match &heap.cells[frame] {
        Cell::Frame(_, binds, _) => {
            if k < binds.len() {
                Some(binds[k].thunk)
            } else {
                None
            }
        }
        _ => panic!("BUG: a frame id is a frame"),
    }
}

/// The positions of the list elements that the binders are bound to, the nearest first.
pub fn frame_positions(heap: &Heap, frame: usize) -> Vec<usize> {
    match &heap.cells[frame] {
        Cell::Frame(_, binds, _) => {
            let mut positions = Vec::new();
            let mut i = 0;
            while i < binds.len() {
                positions.push(binds[i].position);
                i += 1;
            }
            positions
        }
        _ => panic!("BUG: a frame id is a frame"),
    }
}

/// The list elements that enclose a place: the operator that binds each, and the position.
pub fn frame_enclosing(heap: &Heap, frame: usize) -> Vec<Enclosing> {
    match &heap.cells[frame] {
        Cell::Frame(_, binds, _) => {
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
        _ => panic!("BUG: a frame id is a frame"),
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
    let (instance, owner, binds) = match &heap.cells[frame] {
        Cell::Frame(i, old, o) => {
            let mut binds = Vec::new();
            binds.push(Bind {
                thunk,
                position: j,
                operator,
            });
            let mut k = 0;
            while k < old.len() {
                binds.push(Bind {
                    thunk: old[k].thunk,
                    position: old[k].position,
                    operator: old[k].operator,
                });
                k += 1;
            }
            (*i, *o, binds)
        }
        _ => panic!("BUG: a frame id is a frame"),
    };
    heap.intern(Cell::Frame(instance, binds, owner))
}

/// The place of an expression in the frame of an instance for a member.
pub fn member_place(heap: &mut Heap, instance: usize, label: usize, expr: usize) -> Place {
    let frame = make_frame(heap, instance, Some(label));
    Place { frame, expr }
}

/// A boolean value.
pub fn value_bool(heap: &mut Heap, b: bool) -> usize {
    heap.intern(Cell::Bool(b))
}

/// A number value.
pub fn value_num(heap: &mut Heap, q: Rational) -> usize {
    heap.intern(Cell::Num(q))
}

/// The value of an instance.
pub fn value_inst(heap: &mut Heap, instance: usize) -> usize {
    heap.intern(Cell::Inst(instance))
}

/// A list value of thunks.
pub fn value_list(heap: &mut Heap, thunks: Vec<usize>) -> usize {
    heap.intern(Cell::List(thunks))
}

/// A ready thunk.
pub fn thunk_ready(heap: &mut Heap, value: usize) -> usize {
    heap.intern(Cell::Ready(value))
}

/// A thunk that is an expression in a frame.
pub fn thunk_pending(heap: &mut Heap, expr: usize, frame: usize) -> usize {
    heap.intern(Cell::Pending(expr, frame))
}

/// The thunks of a value that is a list, or a table read as the list of its rows: Lean
/// `Value.asList?`.
pub fn as_list(heap: &mut Heap, value: usize) -> Option<Vec<usize>> {
    let rows = match &heap.cells[value] {
        Cell::List(ts) => return Some(copy_ids(ts)),
        Cell::Keyed(rows) => {
            let mut instances = Vec::new();
            let mut i = 0;
            while i < rows.len() {
                instances.push(rows[i].instance);
                i += 1;
            }
            instances
        }
        _ => return None,
    };
    let mut thunks = Vec::new();
    let mut i = 0;
    while i < rows.len() {
        let v = value_inst(heap, rows[i]);
        thunks.push(thunk_ready(heap, v));
        i += 1;
    }
    Some(thunks)
}

/// The number of elements of a value that is a list or a table (read as the list of its rows).
pub fn list_len(heap: &Heap, value: usize) -> Option<usize> {
    match &heap.cells[value] {
        Cell::List(ts) => Some(ts.len()),
        Cell::Keyed(rows) => Some(rows.len()),
        _ => None,
    }
}

/// The thunk at position `k` (from 0) of a value that is a list or a table, below its length: the
/// thunk of a list, or for a row of a table the ready thunk of its instance value. It adds no
/// cell for a list, and at most two for a row.
pub fn element(heap: &mut Heap, value: usize, k: usize) -> usize {
    let instance = match &heap.cells[value] {
        Cell::List(ts) => {
            if k < ts.len() {
                return ts[k];
            }
            panic!("BUG: the element position is below the length of the list")
        }
        Cell::Keyed(rows) => {
            if k < rows.len() {
                rows[k].instance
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
        Cell::Num(q) => Some(q.clone()),
        Cell::Amount(q, _) => Some(q.clone()),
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
        Cell::Num(q) => Some(Operand {
            sc: Sc::Num(q.clone()),
            dimension: Vec::new(),
        }),
        Cell::Amount(q, Meas::Ratio) => Some(Operand {
            sc: Sc::Ratio(q.clone()),
            dimension: Vec::new(),
        }),
        Cell::Amount(q, Meas::Dimension(d)) => Some(Operand {
            sc: Sc::Num(q.clone()),
            dimension: copy_dimension(d),
        }),
        Cell::Text(s) => Some(Operand {
            sc: Sc::Text(copy_words(s)),
            dimension: Vec::new(),
        }),
        _ => None,
    }
}

/// A scalar and a dimension as a value: Lean `make`. A number of no dimension is a number.
pub fn value_of_operand(heap: &mut Heap, operand: Operand) -> usize {
    match operand.sc {
        Sc::Bool(b) => value_bool(heap, b),
        Sc::Num(q) => {
            if operand.dimension.is_empty() {
                value_num(heap, q)
            } else {
                heap.intern(Cell::Amount(q, Meas::Dimension(operand.dimension)))
            }
        }
        Sc::Ratio(q) => heap.intern(Cell::Amount(q, Meas::Ratio)),
        Sc::Text(s) => heap.intern(Cell::Text(s)),
    }
}
