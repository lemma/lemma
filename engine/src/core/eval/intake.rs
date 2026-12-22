//! The acceptance of a request (Lean `Ctx.Intake`): its keys are keys of members,
//! and every key below rows is of a row the request has.

use crate::eval::context::Ctx;
use crate::eval::given::{no_instance, PathClass};
use crate::eval::heap::{Cell, Heap, Seg};
use crate::eval::paths::{PathBuffer, Paths};
use crate::eval::storage::Stop;
use crate::ir::syntax::{Elem, Ty};
use crate::plan::occurrences::Direct;

/// What a request can supply: Lean `Ty.Suppliable`.
pub(crate) fn suppliable(ty: &Ty) -> bool {
    match ty {
        Ty::Elem(e) => no_instance(e),
        Ty::List(e) => {
            no_instance(e)
                || match e {
                    Elem::Inst(ds) => ds.len() == 1,
                    Elem::Row(_) => true,
                    _ => false,
                }
        }
        Ty::Keyed(_, _) => false,
    }
}

/// A request may supply the member `l` of a site of the definition `d` that no application binds.
pub(crate) fn may_supply(ctx: Ctx, d: usize, l: usize) -> bool {
    match ctx.member(d, l) {
        None => false,
        Some(m) => ctx.is_given(m) && suppliable(&m.ty),
    }
}

/// A key is of a member (Lean `Evidence.KeyOf`), and every row that it passes through is of a list
/// for which the request gives at least that many rows (the second clause of Lean `Ctx.Intake`).
fn key_accepted<M: PathBuffer>(
    ctx: Ctx,
    heap: &Heap,
    paths: &mut Paths,
    key: usize,
    host: &mut M,
) -> Result<bool, Stop> {
    let (before, l) = match heap.cells[key] {
        Cell::PathPush(before, Seg::Label(l)) => (before, l),
        Cell::PathPush(_, _) | Cell::PathEnd => return Ok(false),
        _ => panic!("BUG: a request key must be a path"),
    };
    let at = paths.read_path(ctx, heap, before, host)?;
    Ok(match at.site {
        None => false,
        Some(d) => {
            matches!(at.class, PathClass::Made)
                && may_supply(ctx, d, l)
                && !paths.sealed(ctx, heap, before, l)
        }
    })
}

/// Whether the request is accepted: Lean `Ctx.Intake`. A key given twice has its first value.
pub fn intake(ctx: Ctx, heap: &Heap) -> bool {
    match check(ctx, heap, &mut Direct) {
        Ok(accepted) => accepted,
        Err(_) => panic!("BUG: direct path storage cannot refuse a write"),
    }
}

pub(super) fn check<M: PathBuffer>(ctx: Ctx, heap: &Heap, host: &mut M) -> Result<bool, Stop> {
    let entries = &ctx.request.entries;
    let mut paths = Paths::new(ctx.program.root);
    let mut accepted = Ok(true);
    let mut i = 0;
    while matches!(accepted, Ok(true)) && i < entries.len() {
        let key = entries[i].0;
        let shadowed = match ctx.request.first_entry(key) {
            Some(j) => j != i,
            None => panic!("BUG: the key of an entry has a first entry (Request::supply)"),
        };
        if !shadowed {
            accepted = key_accepted(ctx, heap, &mut paths, key, host);
        }
        i += 1;
    }
    accepted
}
