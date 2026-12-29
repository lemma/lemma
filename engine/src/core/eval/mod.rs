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
pub mod given;
pub mod heap;
pub mod intake;
pub mod keyed;
pub mod lists;
pub mod machine;
pub mod orders;
pub mod outcome;
pub mod outcomes;
pub mod paths;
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
use crate::eval::query::graph::{known_graph, open_graph, KeyGraph};
use crate::eval::query::machine::{close, Closure, RequiredKeys};
use crate::eval::query::world::{Kind, World};
use crate::eval::request::Request;
use crate::eval::storage::Stop;

/// `eval`: the answer for the root places (Lean `Functions.eval`). Like every function here, it
/// stops when the run needs more indices than the machine has (`storage::Stop`).
pub fn eval(ctx: Ctx, heap: &mut Heap) -> Result<Memo, Stop> {
    let (memo, _) = eval_with_roots(ctx, heap)?;
    Ok(memo)
}

/// Return the root places alongside their memo for subsequent lookups.
pub fn eval_with_roots(ctx: Ctx, heap: &mut Heap) -> Result<(Memo, Vec<Place>), Stop> {
    evaluate_roots(ctx, heap, &mut stacks::PlaceStack::new())
}

/// Reserve the root instance and member frames before creating the places,
/// then use the same host for the memo, pending stack and rule steps.
pub fn try_eval_with_roots<M: storage::Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    mut host: M,
) -> Result<(Memo, Vec<Place>), Stop> {
    heap.try_root_space(ctx.root_count(), &mut host)?;
    evaluate_reserved(ctx, heap, host)
}

fn evaluate_reserved<M: storage::Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    host: M,
) -> Result<(Memo, Vec<Place>), Stop> {
    let mut stack = stacks::CheckedStack {
        stack: stacks::PlaceStack::new(),
        host,
    };
    evaluate_roots(ctx, heap, &mut stack)
}

/// Whether a run has room for what one step reads of the program. A step checks the value that it
/// reads of the request (`Request::tree_room`).
pub fn run_room(ctx: Ctx) -> Result<(), Stop> {
    storage::measures_room(ctx.program.measures.len())
}

/// Whether a run has room to start: for what one step reads of the program (`run_room`), and in
/// the heap, which holds the request, for the root places (`storage::room`).
fn start_room(ctx: Ctx, heap: &Heap) -> Result<(), Stop> {
    run_room(ctx)?;
    storage::room(heap.cells.len())
}

fn evaluate_roots<S: stacks::WorkStack>(
    ctx: Ctx,
    heap: &mut Heap,
    stack: &mut S,
) -> Result<(Memo, Vec<Place>), Stop> {
    start_room(ctx, heap)?;
    let places = stack.places(ctx.root_count())?;
    let roots = ctx.root_places_in(heap, places);
    let mut memo = stack.memo(roots.len())?;
    machine::run_roots(ctx, heap, &mut memo, &roots, stack)?;
    Ok((memo, roots))
}

/// `sweep`: the answer for the swept places (Lean `Functions.sweep`).
pub fn sweep(ctx: Ctx, heap: &mut Heap) -> Result<Memo, Stop> {
    start_room(ctx, heap)?;
    let roots = ctx.root_places(heap);
    let mut memo = Memo::with_capacity(roots.len());
    machine::run(ctx, heap, &mut memo, &roots, true)?;
    Ok(memo)
}

/// `total`: the answer for every place of the request (Lean `Functions.total`).
pub fn total(ctx: Ctx, heap: &mut Heap) -> Result<Memo, Stop> {
    start_room(ctx, heap)?;
    let roots = ctx.root_places(heap);
    let mut memo = Memo::with_capacity(roots.len());
    machine::run_total(
        ctx,
        heap,
        &mut memo,
        roots,
        crate::plan::occurrences::Direct,
    )?;
    Ok(memo)
}

/// Total evaluation begins at the program roots, including when a response
/// selected a different family. The root vector becomes the work queue.
pub fn try_total<M: storage::Storage>(ctx: Ctx, heap: &mut Heap, host: M) -> Result<Memo, Stop> {
    let (memo, _) = total_with_host(ctx, heap, host)?;
    Ok(memo)
}

fn total_with_host<M: storage::Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    mut host: M,
) -> Result<(Memo, M), Stop> {
    start_room(ctx, heap)?;
    let root = ctx.program.root;
    let instance = heap.try_instance(root, 0, &[], &mut host)?;
    let mut roots = Vec::new();
    let members = &ctx.program.definitions[root].members;
    machine::try_family_places(heap, instance, members, &mut roots, &mut host)?;
    let mut memo = Memo::try_with_capacity(roots.len(), &mut host)?;
    let next = machine::run_total(ctx, heap, &mut memo, roots, host)?;
    Ok((memo, next))
}

/// `explain`: the explanation of a place of the memo of `total`, the reads of every entry
/// included (Lean `Functions.explain`).
pub fn explain(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
) -> Result<Vec<Explained>, Stop> {
    machine::explain_place(ctx, heap, memo, place, &mut stacks::PlaceStack::new())?
        .finish(memo, &mut crate::plan::occurrences::Direct)
}

/// Check storage for the traversal, retained reads and ordered result
/// using one allocation history.
pub fn try_explain<M: storage::Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    host: M,
) -> Result<Vec<Explained>, Stop> {
    let mut stack = stacks::CheckedStack {
        stack: stacks::PlaceStack::new(),
        host,
    };
    machine::explain_place(ctx, heap, memo, place, &mut stack)?.finish(memo, &mut stack.host)
}

/// `query`: the keys that the answer for a place of the memo of `total` may still need, and those
/// it knows, as key graphs. Select pending inputs using widening viability
/// and compatible decisions of each shared guard. Known inputs retain the full widening-world reach.
pub fn query(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
) -> Result<(KeyGraph, KeyGraph), Stop> {
    let root = match memo.index_of(place) {
        Some(i) => i,
        None => panic!("BUG: a queried place has an entry"),
    };
    run_room(ctx)?;
    let mut world = World::new(ctx, Kind::Widening);
    let pending = query::machine::viable_pending(&mut world, heap, place)?;
    let pending = query::refine(&world, heap, memo, root, pending)?;
    let open = open_graph(heap, &pending)?;
    let reaches = close(&mut world, heap, place, Closure::Reaches)?;
    let known = known_graph(&mut world, heap, &reaches)?;
    Ok((open, known))
}

/// `required`: every key, or the keys without which a place of the memo of `total` never has a value
/// in any request of the program (Lean `Functions.required`: `Required` in the world of the requests a
/// plan may accept, `Ctx.accepting`, whose request supplies nothing), in ascending order (Lean
/// `Key.Before`).
pub fn required(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
) -> Result<RequiredKeys, Stop> {
    let keys = required_keys(ctx, heap, memo, place);
    query::order::in_order(heap, keys)
}

/// The keys of `required` in the order in which they are found.
fn required_keys(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
) -> Result<RequiredKeys, Stop> {
    let root = match memo.index_of(place) {
        Some(i) => i,
        None => panic!("BUG: a place of `required` has an entry"),
    };
    if query::inspection::use_scan(ctx, memo, place.expr) {
        return query::inspection::try_inspection(
            ctx,
            heap,
            memo,
            root,
            &mut crate::plan::occurrences::Direct,
        );
    }
    let nothing = Request::new();
    let mut world = World::new(accepting(ctx, &nothing), Kind::Accepting);
    query::dependencies(ctx, &mut world, heap, memo, root)
}

/// The accepting world is independent of the current request, including
/// which inputs override a fallback.
fn accepting<'a>(ctx: Ctx<'a>, nothing: &'a Request) -> Ctx<'a> {
    Ctx {
        program: ctx.program,
        annotations: ctx.annotations,
        tables: ctx.tables,
        request: nothing,
    }
}

/// `intake`: whether a request is accepted by a plan (Lean `Functions.intake`).
pub fn intake(ctx: Ctx, heap: &Heap) -> bool {
    intake::intake(ctx, heap)
}

/// Request validation using the caller's storage for path traversal and cached facts.
pub fn try_intake<M: storage::Storage>(ctx: Ctx, heap: &Heap, host: &mut M) -> Result<bool, Stop> {
    intake::check(ctx, heap, host)
}

#[cfg(test)]
mod tests;
