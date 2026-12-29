//! `query` and `required` of the core: what the answer for a place may still need and
//! what it knows.

pub mod astep;
pub(super) mod conditions;
pub mod decide;
pub mod graph;
pub mod hnf;
pub(super) mod inspection;
pub mod machine;
pub(super) mod order;
pub mod table;
pub mod ways;
pub mod world;

use super::context::Ctx;
use super::heap::Heap;
use super::outcome::{Memo, Place};
use super::request::Request;
use super::storage::{Stop, Storage};
use world::{Kind, World};

/// Carry one allocation history from Pending through both output graphs.
pub fn try_query<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    host: &mut M,
) -> Result<(graph::KeyGraph, graph::KeyGraph), Stop> {
    let root = match memo.index_of(place) {
        Some(i) => i,
        None => panic!("BUG: a queried place has an entry"),
    };
    super::run_room(ctx)?;
    let mut world = World::try_new(ctx, Kind::Widening, host)?;
    let pending = machine::try_viable_pending(&mut world, heap, place, host)?;
    let pending = machine::refine(&world, heap, memo, root, pending, host)?;
    let open = graph::try_open_graph(heap, &pending, host)?;
    let reaches = machine::try_close(&mut world, heap, place, machine::Closure::Reaches, host)?;
    let known = graph::try_known_graph(&mut world, heap, &reaches, host)?;
    Ok((open, known))
}

pub(super) fn refine(
    world: &World,
    heap: &mut Heap,
    memo: &Memo,
    root: usize,
    pending: (machine::Closed, Option<machine::Requireds>),
) -> Result<machine::Closed, Stop> {
    machine::refine(
        world,
        heap,
        memo,
        root,
        pending,
        &mut crate::plan::occurrences::Direct,
    )
}

pub(super) fn dependencies(
    ctx: Ctx,
    world: &mut World,
    heap: &mut Heap,
    memo: &Memo,
    root: usize,
) -> Result<machine::RequiredKeys, Stop> {
    machine::dependencies(
        ctx,
        world,
        heap,
        memo,
        root,
        &mut crate::plan::occurrences::Direct,
    )
}

/// `required` with checked storage: the keys in ascending order (Lean `Key.Before`).
pub fn try_required<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    host: &mut M,
) -> Result<machine::RequiredKeys, Stop> {
    let keys = try_required_keys(ctx, heap, memo, place, host);
    order::in_order(heap, keys)
}

/// Keep the caller's storage history across world creation and the accepting rounds.
fn try_required_keys<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    host: &mut M,
) -> Result<machine::RequiredKeys, Stop> {
    let root = match memo.index_of(place) {
        Some(i) => i,
        None => panic!("BUG: a place of `required` has an entry"),
    };
    if inspection::use_scan(ctx, memo, place.expr) {
        return inspection::try_inspection(ctx, heap, memo, root, host);
    }
    let nothing = Request::new();
    let mut world = World::try_new(super::accepting(ctx, &nothing), Kind::Accepting, host)?;
    machine::dependencies(ctx, &mut world, heap, memo, root, host)
}

#[cfg(test)]
mod tests;
