//! The depth-first stack machine: it runs `step` from a place, pushing the
//! place that a rule needs, and records an entry when a rule is done. The entries are in the
//! order they are completed, so every place a rule reads has an earlier entry.

use crate::eval::cells::member_place;
use crate::eval::context::Ctx;
use crate::eval::heap::{Cell, Heap};
use crate::eval::outcome::{same_place, Entry, Memo, Outcome, Place, Stepped};
use crate::eval::stacks::{IdStack, PlaceStack};
use crate::eval::steps::step;

/// Run the machine from a place that has no entry, until it has one. Every place pushed on the
/// way is a place that some rule on the stack reads.
pub fn run_place(ctx: &Ctx, heap: &mut Heap, memo: &mut Memo, root: Place) {
    if memo.index_of(root).is_some() {
        return;
    }
    let mut stack = PlaceStack::new();
    stack.push(root);
    while !stack.is_empty() {
        let p = stack.pop();
        if memo.index_of(p).is_some() {
            panic!("BUG: a place on the stack has an entry");
        }
        match step(ctx, heap, memo, p) {
            Stepped::Done(reads, outcome) => memo.entries.push(Entry {
                place: p,
                outcome,
                reads,
            }),
            Stepped::Need(q) => {
                if memo.index_of(q).is_some() || same_place(p, q) {
                    panic!("BUG: a rule needs a place that has an entry or is itself");
                }
                stack.push(p);
                stack.push(q);
            }
        }
    }
}

/// Whether a list of places has a place.
fn has_place(places: &[Place], place: Place) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < places.len() {
        found = same_place(places[i], place);
        i += 1;
    }
    found
}

/// What a swept value is made of: the places of the pending elements of a list, the ready values
/// of a list, and the instances that it is or holds.
struct Parts {
    places: Vec<Place>,
    values: Vec<usize>,
    instances: Vec<usize>,
}

/// The value that a place has, if its outcome is one.
fn value_of_place(memo: &Memo, p: Place) -> Option<usize> {
    match memo.index_of(p) {
        Some(i) => match memo.entries[i].outcome {
            Outcome::Val(v) => Some(v),
            Outcome::Violation(_) => None,
        },
        None => None,
    }
}

/// What a thunk is: pending (expression, frame) or ready (value).
enum Element {
    Pending(usize, usize),
    Ready(usize),
}

/// The kind of a thunk of the heap.
fn element(heap: &Heap, t: usize) -> Element {
    match &heap.cells[t] {
        Cell::Pending(e, f) => Element::Pending(*e, *f),
        Cell::Ready(v) => Element::Ready(*v),
        _ => panic!("BUG: an element of a list is a thunk"),
    }
}

/// The pending and the ready elements of a list.
fn list_parts(heap: &Heap, ts: &[usize], of_place: bool) -> Parts {
    let mut parts = Parts {
        places: Vec::new(),
        values: Vec::new(),
        instances: Vec::new(),
    };
    let mut i = 0;
    while i < ts.len() {
        match element(heap, ts[i]) {
            Element::Pending(e, f) => {
                if of_place {
                    parts.places.push(Place { frame: f, expr: e });
                }
            }
            Element::Ready(v) => parts.values.push(v),
        }
        i += 1;
    }
    parts
}

/// The instances of the rows of a table.
fn row_instances(rows: &[crate::eval::heap::Row]) -> Vec<usize> {
    let mut instances = Vec::new();
    let mut i = 0;
    while i < rows.len() {
        instances.push(rows[i].instance);
        i += 1;
    }
    instances
}

/// What a value is made of, for the sweep (Lean `Swept`, `SweptValue`).
fn parts_of_value(heap: &Heap, x: usize, of_place: bool) -> Parts {
    match &heap.cells[x] {
        Cell::List(ts) => list_parts(heap, ts, of_place),
        Cell::Inst(j) => {
            let mut parts = Parts {
                places: Vec::new(),
                values: Vec::new(),
                instances: Vec::new(),
            };
            parts.instances.push(*j);
            parts
        }
        Cell::Keyed(rows) => Parts {
            places: Vec::new(),
            values: Vec::new(),
            instances: row_instances(rows),
        },
        _ => Parts {
            places: Vec::new(),
            values: Vec::new(),
            instances: Vec::new(),
        },
    }
}

/// Whether a list of numbers has a number.
fn has_id(ids: &[usize], x: usize) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < ids.len() {
        found = ids[i] == x;
        i += 1;
    }
    found
}

/// The places with one more place, unless it is one of them.
fn add_place(places: Vec<Place>, p: Place) -> Vec<Place> {
    let mut v = places;
    if !has_place(&v, p) {
        v.push(p);
    }
    v
}

/// The numbers with one more number, unless it is one of them.
fn add_id(ids: Vec<usize>, x: usize) -> Vec<usize> {
    let mut v = ids;
    if !has_id(&v, x) {
        v.push(x);
    }
    v
}

/// A walk over the ready values inside the value of a swept place: the places of the pending
/// elements and the instances found so far, each once, the values that the walk has reached, and
/// those it has not yet looked at (each reached value is on the stack once).
struct Scan {
    places: Vec<Place>,
    instances: Vec<usize>,
    seen: Vec<usize>,
    work: IdStack,
}

/// What a value is made of added to the walk: the places and the instances, and the ready values
/// that the walk has not reached.
fn absorb(scan: Scan, parts: Parts) -> Scan {
    let mut places = scan.places;
    let mut instances = scan.instances;
    let mut seen = scan.seen;
    let mut work = scan.work;
    let mut i = 0;
    while i < parts.places.len() {
        places = add_place(places, parts.places[i]);
        i += 1;
    }
    let mut i = 0;
    while i < parts.values.len() {
        let v = parts.values[i];
        if !has_id(&seen, v) {
            seen.push(v);
            work.push(v);
        }
        i += 1;
    }
    let mut i = 0;
    while i < parts.instances.len() {
        instances = add_id(instances, parts.instances[i]);
        i += 1;
    }
    Scan {
        places,
        instances,
        seen,
        work,
    }
}

/// What the value of a swept place gives (Lean `FoundBy`): the value, and every ready value that
/// it holds, once each.
fn scan_value(heap: &Heap, value: usize) -> Scan {
    let mut start = Scan {
        places: Vec::new(),
        instances: Vec::new(),
        seen: Vec::new(),
        work: IdStack::new(),
    };
    start.seen.push(value);
    let mut scan = absorb(start, parts_of_value(heap, value, true));
    while !scan.work.is_empty() {
        let x = scan.work.pop();
        let parts = parts_of_value(heap, x, false);
        scan = absorb(scan, parts);
    }
    scan
}

/// The places of the members of an instance, after the places found so far.
fn with_member_places(
    ctx: &Ctx,
    heap: &mut Heap,
    found: Vec<Place>,
    instance: usize,
) -> Vec<Place> {
    let mut places = found;
    let d = crate::eval::cells::instance_definition(heap, instance);
    match ctx.definition(d) {
        None => panic!("BUG: the definition of an instance is of the program"),
        Some(definition) => {
            let mut m = 0;
            while m < definition.members.len() {
                let p = member_place(
                    heap,
                    instance,
                    definition.members[m].label,
                    definition.members[m].expr,
                );
                places = add_place(places, p);
                m += 1;
            }
        }
    }
    places
}

/// The places that a swept value gives (Lean `Swept`, `SweptValue`): for the value of a swept
/// place that is a list, each element that is an expression in a frame; for an instance, the
/// place of each member; for the ready values inside a list, and the rows of a table, the same.
fn swept_by_value(ctx: &Ctx, heap: &mut Heap, value: usize) -> Vec<Place> {
    let scan = scan_value(heap, value);
    let mut places = scan.places;
    let mut i = 0;
    while i < scan.instances.len() {
        places = with_member_places(ctx, heap, places, scan.instances[i]);
        i += 1;
    }
    places
}

/// Run the machine from a swept place and give the swept places its value gives.
fn sweep_place(ctx: &Ctx, heap: &mut Heap, memo: &mut Memo, p: Place) -> Vec<Place> {
    run_place(ctx, heap, memo, p);
    match value_of_place(memo, p) {
        Some(v) => swept_by_value(ctx, heap, v),
        None => Vec::new(),
    }
}

/// Run the machine from the roots; when `sweep`, also from every swept place (Lean `Swept`),
/// taken from a queue.
pub fn run(ctx: &Ctx, heap: &mut Heap, memo: &mut Memo, roots: &[Place], sweep: bool) {
    let mut queue: Vec<Place> = Vec::new();
    let mut i = 0;
    while i < roots.len() {
        run_place(ctx, heap, memo, roots[i]);
        queue.push(roots[i]);
        i += 1;
    }
    if sweep {
        let mut processed: Vec<Place> = Vec::new();
        let mut head = 0;
        while head < queue.len() {
            let p = queue[head];
            head += 1;
            if !has_place(&processed, p) {
                processed.push(p);
                let found = sweep_place(ctx, heap, memo, p);
                let mut k = 0;
                while k < found.len() {
                    queue.push(found[k]);
                    k += 1;
                }
            }
        }
    }
}
