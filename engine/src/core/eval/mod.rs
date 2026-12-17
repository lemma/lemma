//! Evaluation: the heap of values, the outcomes and the memo of places.

/// A step that gives the outcome the Lean rule gives, which is none for a case no typed program
/// reaches: that is a bug, named by the text.
macro_rules! done_or_bug {
    ($reads:expr, $outcome:expr, $case:literal) => {
        match $outcome {
            Some(o) => crate::eval::outcome::Stepped::Done($reads, o),
            None => panic!(concat!("BUG: no rule applies: ", $case)),
        }
    };
}

pub mod cells;
pub mod context;
pub mod copies;
pub mod exact;
pub mod given;
pub mod heap;
pub mod intake;
pub mod keyed;
pub mod lists;
pub mod machine;
pub mod numeric;
pub mod orders;
pub mod outcome;
pub mod outcomes;
pub mod query;
pub mod reads;
pub mod request;
pub mod stacks;
pub mod steps;
pub mod steps_lists;
pub mod storage;
pub mod table;
pub mod units;

use crate::eval::context::Ctx;
use crate::eval::heap::Heap;
use crate::eval::outcome::{Explained, Memo, Place};
use crate::eval::query::graph::{known_graph, needed_graph, KeyGraph};
use crate::eval::query::machine::{close, Closure, MustKeys};
use crate::eval::query::world::{Kind, World};
use crate::eval::request::Request;
use crate::plan::bound::LONGEST;
use crate::plan::bound_of;

/// `eval`: the answer for the root places (Lean `Functions.eval`).
pub fn eval(ctx: Ctx, heap: &mut Heap) -> Memo {
    eval_with_roots(ctx, heap).0
}

/// Return the root places alongside their memo for subsequent lookups.
pub fn eval_with_roots(ctx: Ctx, heap: &mut Heap) -> (Memo, Vec<Place>) {
    machine::bounded_result(evaluate_roots(ctx, heap, &mut stacks::PlaceStack::new()))
}

/// Evaluate root places with fallible growth of the pending stack.
pub fn try_eval_with_roots<M: storage::Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    host: M,
) -> Result<(Memo, Vec<Place>), storage::Stop> {
    let mut stack = stacks::CheckedStack {
        stack: stacks::PlaceStack::new(),
        host,
    };
    evaluate_roots(ctx, heap, &mut stack)
}

fn evaluate_roots<S: stacks::WorkStack>(
    ctx: Ctx,
    heap: &mut Heap,
    stack: &mut S,
) -> Result<(Memo, Vec<Place>), storage::Stop> {
    let roots = ctx.root_places(heap);
    let mut memo = Memo::with_capacity(roots.len());
    machine::run_roots(ctx, heap, &mut memo, &roots, stack)?;
    Ok((memo, roots))
}

/// `sweep`: the answer for the swept places (Lean `Functions.sweep`).
pub fn sweep(ctx: Ctx, heap: &mut Heap) -> Memo {
    let roots = ctx.root_places(heap);
    let mut memo = Memo::with_capacity(roots.len());
    machine::run(ctx, heap, &mut memo, &roots, true);
    memo
}

/// `total`: the answer for every place of the request (Lean `Functions.total`).
pub fn total(ctx: Ctx, heap: &mut Heap) -> Memo {
    let roots = ctx.root_places(heap);
    let mut memo = Memo::with_capacity(roots.len());
    machine::run_total(ctx, heap, &mut memo, &roots);
    memo
}

/// `explain`: the explanation of a place of the memo of `total`, the reads of every entry
/// included (Lean `Functions.explain`).
pub fn explain(ctx: Ctx, heap: &mut Heap, memo: &Memo, place: Place) -> Vec<Explained> {
    machine::explain_place(ctx, heap, memo, place)
}

/// How deep a value of the world of a query may nest (`World.depthLimit`): `Program.bound` of the
/// program and its annotations at `rows_limit` rows. A planned program has a bound within
/// `longest` (`Spot.Holds .steps .program`).
fn depth_limit(ctx: Ctx, rows_limit: usize) -> usize {
    let b = bound_of(ctx.program, ctx.annotations, rows_limit);
    if b > LONGEST as u128 {
        panic!("BUG: a planned program has a bound within longest");
    }
    b as usize
}

/// `query`: the keys that the answer for a place of the memo of `total` may still need, and those
/// it knows, as key graphs (Lean `Functions.query`: `Needed` and `Known` in the world of the
/// requests that widen the request, `Ctx.widening`).
pub fn query(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    rows_limit: usize,
) -> (KeyGraph, KeyGraph) {
    if memo.index_of(place).is_none() {
        panic!("BUG: a queried place has an entry");
    }
    let mut world = World::new(
        ctx,
        Kind::Widening,
        rows_limit,
        depth_limit(ctx, rows_limit),
    );
    let pending = close(&mut world, heap, place, Closure::Pending);
    let needed = needed_graph(heap, &pending);
    let reaches = close(&mut world, heap, place, Closure::Reaches);
    let known = known_graph(&mut world, heap, &reaches);
    (needed, known)
}

/// `must`: every key, or the keys without which a place of the memo of `total` never has a value
/// in any request of the program (Lean `Functions.must`: `Must` in the world of the requests a
/// plan may accept, `Ctx.accepting`, whose request supplies nothing).
pub fn must(ctx: Ctx, heap: &mut Heap, memo: &Memo, place: Place, rows_limit: usize) -> MustKeys {
    if memo.index_of(place).is_none() {
        panic!("BUG: a place of must has an entry");
    }
    let nothing = Request::new();
    let accepting = Ctx {
        program: ctx.program,
        annotations: ctx.annotations,
        tables: ctx.tables,
        request: &nothing,
    };
    let depth = depth_limit(ctx, rows_limit);
    let mut world = World::new(accepting, Kind::Accepting, rows_limit, depth);
    query::machine::must(&mut world, heap, place)
}

/// `intake`: whether a request is accepted by a plan (Lean `Functions.intake`).
pub fn intake(ctx: Ctx, heap: &mut Heap, rows_limit: usize) -> bool {
    intake::intake(ctx, heap, rows_limit)
}

#[cfg(test)]
mod tests;
