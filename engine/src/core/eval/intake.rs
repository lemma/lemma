//! The acceptance of a request (Lean `Ctx.Intake`): its keys are keys of members,
//! every key below rows is of a row the request has, and the weights add up to at most `N`.

use crate::eval::context::Ctx;
use crate::eval::given::no_instance;
use crate::eval::heap::{Cell, Heap, Seg};
use crate::eval::request::ReqVal;
use crate::ir::syntax::{Elem, Ty};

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

/// A key is of a member: Lean `Evidence.KeyOf`.
pub(crate) fn key_of_member(ctx: Ctx, heap: &mut Heap, key: usize) -> bool {
    let (before, l) = match heap.cells[key] {
        Cell::PathPush(before, Seg::Label(l)) => (before, l),
        Cell::PathPush(_, _) | Cell::PathEnd => return false,
        _ => panic!("BUG: a member key must be a path"),
    };
    match ctx.site(heap, before) {
        None => false,
        Some(d) => match ctx.member(d, l) {
            None => false,
            Some(m) => ctx.is_given(m) && suppliable(&m.ty) && !ctx.sealed(heap, before, l),
        },
    }
}

/// Every row that a key passes through is of a list for which the request gives at least that
/// many rows (the second clause of Lean `Ctx.Intake`).
fn rows_made(ctx: Ctx, heap: &mut Heap, key: usize) -> bool {
    // Each parent is already the interned key of the preceding prefix.
    let mut current = key;
    loop {
        match heap.cells[current] {
            Cell::PathEnd => return true,
            Cell::PathPush(before, part) => {
                if let Seg::Position(j) = part {
                    if let Cell::PathPush(_, Seg::Label(_)) = heap.cells[before] {
                        let n = match ctx.request.lookup(before) {
                            Some(id) => match ctx.request.values[id] {
                                ReqVal::Rows(n) => n,
                                _ => return false,
                            },
                            None => return false,
                        };
                        if j == 0 || j > n {
                            return false;
                        }
                    }
                }
                current = before;
            }
            _ => panic!("BUG: a request key must be a path"),
        }
    }
}

/// What a request value adds to the size of a request: Lean `ReqVal.weight`.
fn weight(v: &ReqVal) -> usize {
    match v {
        ReqVal::Rows(n) => *n,
        ReqVal::List(items) => items.len(),
        _ => 0,
    }
}

/// Whether the request is accepted for at most `rows_limit` rows and list items: Lean
/// `Ctx.Intake`. A key given twice has its first value.
pub fn intake(ctx: Ctx, heap: &mut Heap, rows_limit: usize) -> bool {
    let entries = &ctx.request.entries;
    let mut ok = true;
    let mut total: u128 = 0;
    let mut i = 0;
    while ok && i < entries.len() {
        let key = entries[i].0;
        let shadowed = match ctx.request.first_entry(key) {
            Some(j) => j != i,
            None => panic!("BUG: the key of an entry has a first entry (Request::supply)"),
        };
        if !shadowed {
            ok = key_of_member(ctx, heap, key) && rows_made(ctx, heap, key);
            total += weight(&ctx.request.values[entries[i].1]) as u128;
        }
        i += 1;
    }
    ok && total <= rows_limit as u128
}
