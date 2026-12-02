//! Tables with keys: Lean `Program.parseRows`, `keyPlaces`, `keyedOut`,
//! `lookupOut`, `conflictPairs`, `emptyParts`, `Distinct`.

use crate::eval::cells::{
    instance_definition, instance_of_value, member_place, value_bool, value_inst,
};
use crate::eval::context::Ctx;
use crate::eval::copies::{copy_ids, copy_tail};
use crate::eval::heap::{Cell, Heap, Req, Row};
use crate::eval::orders::{conflict, empty_part, part_matches, sc_of};
use crate::eval::outcome::{Outcome, Place};
use crate::eval::outcomes::{raise, raise_all};
use crate::primitives::Sc;

/// The number of members of the key of an instance: Lean `Program.keyLen`.
pub fn key_len(ctx: &Ctx, heap: &Heap, instance: usize) -> usize {
    match ctx.definition(instance_definition(heap, instance)) {
        None => panic!("BUG: the instance of a key has its definition"),
        Some(definition) => definition.key.len(),
    }
}

/// The place of the member at a position of the key of an instance, one place at a time, so that
/// a rule that reads the members in order makes a frame only for the member it reads: Lean
/// `keyPlaces`.
pub fn key_place(ctx: &Ctx, heap: &mut Heap, instance: usize, m: usize) -> Place {
    let d = instance_definition(heap, instance);
    match ctx.definition(d) {
        None => panic!("BUG: the instance of a key has its definition"),
        Some(definition) => match ctx.member_expr(d, definition.key[m]) {
            None => panic!("BUG: a member of a key is a member of the definition"),
            Some(e) => member_place(heap, instance, definition.key[m], e),
        },
    }
}

/// The rows that a flat list of values is: an instance, then the parts of its key: Lean
/// `Program.parseRows`.
pub fn parse_rows(ctx: &Ctx, heap: &Heap, vs: &[usize]) -> Option<Vec<Row>> {
    let mut rows = Vec::new();
    let mut ok = true;
    let mut i = 0;
    while ok && i < vs.len() {
        match instance_of_value(heap, vs[i]) {
            None => ok = false,
            Some(instance) => match ctx.definition(instance_definition(heap, instance)) {
                None => ok = false,
                Some(d) => {
                    let n = d.key.len();
                    if vs.len() - (i + 1) < n {
                        ok = false;
                    } else {
                        let mut key = Vec::new();
                        let mut k = 0;
                        while k < n {
                            key.push(vs[i + 1 + k]);
                            k += 1;
                        }
                        rows.push(Row { instance, key });
                        i += 1 + n;
                    }
                }
            },
        }
    }
    if ok {
        Some(rows)
    } else {
        None
    }
}

/// The parts of a key that are ranges containing no value, after the parts found so far.
fn with_empty_parts(heap: &Heap, found: Vec<usize>, key: &[usize]) -> Vec<usize> {
    let mut parts = found;
    let mut k = 0;
    while k < key.len() {
        if empty_part(heap, key[k]) {
            parts.push(key[k]);
        }
        k += 1;
    }
    parts
}

/// The ranges that contain no value among the key parts of rows, in order: Lean `emptyParts`.
fn empty_parts(heap: &Heap, rows: &[Row]) -> Vec<usize> {
    let mut parts = Vec::new();
    let mut i = 0;
    while i < rows.len() {
        parts = with_empty_parts(heap, parts, &rows[i].key);
        i += 1;
    }
    parts
}

/// Whether the keys of two rows conflict.
fn rows_conflict(heap: &Heap, rows: &[Row], i: usize, j: usize) -> bool {
    conflict(heap, &rows[i].key, &rows[j].key)
}

/// The pairs of row `i` with a later row of conflicting key, after the pairs found so far.
fn with_conflicts_of(
    heap: &Heap,
    found: Vec<(usize, usize)>,
    rows: &[Row],
    i: usize,
) -> Vec<(usize, usize)> {
    let mut pairs = found;
    let mut j = i + 1;
    while j < rows.len() {
        if rows_conflict(heap, rows, i, j) {
            pairs.push((i, j));
        }
        j += 1;
    }
    pairs
}

/// The pairs of the indexes of rows with conflicting keys, each pair once, in the order of the
/// rows: Lean `conflictPairs`.
fn conflict_pairs(heap: &Heap, rows: &[Row]) -> Vec<(usize, usize)> {
    let mut pairs = Vec::new();
    let mut i = 0;
    while i < rows.len() {
        pairs = with_conflicts_of(heap, pairs, rows, i);
        i += 1;
    }
    pairs
}

/// `unique` and `index`: Lean `keyedOut`.
pub fn keyed_out(
    ctx: &Ctx,
    heap: &mut Heap,
    frame: usize,
    index: bool,
    vs: &[usize],
) -> Option<Outcome> {
    match parse_rows(ctx, heap, vs) {
        None => None,
        Some(rows) => keyed_rows(ctx, heap, frame, index, rows),
    }
}

/// The outcome for the rows of `unique` and `index`.
fn keyed_rows(
    ctx: &Ctx,
    heap: &mut Heap,
    frame: usize,
    index: bool,
    rows: Vec<Row>,
) -> Option<Outcome> {
    let empties = empty_parts(heap, &rows);
    let pairs = conflict_pairs(heap, &rows);
    let distinct = pairs.is_empty();
    if !empties.is_empty() || (index && !distinct) {
        let mut reqs = Vec::new();
        let mut i = 0;
        while i < empties.len() {
            reqs.push(Req::KeyContainsValue(empties[i]));
            i += 1;
        }
        if index {
            let mut p = 0;
            while p < pairs.len() {
                reqs.push(Req::KeysDistinct(
                    copy_ids(&rows[pairs[p].0].key),
                    copy_ids(&rows[pairs[p].1].key),
                ));
                p += 1;
            }
        }
        raise_all(ctx, heap, frame, &reqs)
    } else if distinct {
        if index {
            Some(Outcome::Val(heap.intern(Cell::Keyed(rows))))
        } else {
            Some(Outcome::Val(value_bool(heap, true)))
        }
    } else {
        Some(Outcome::Val(value_bool(heap, false)))
    }
}

/// The scalars of values, none when a value has none.
fn scalars_of(heap: &Heap, vs: &[usize]) -> Option<Vec<Sc>> {
    let mut scalars = Vec::new();
    let mut i = 0;
    while i < vs.len() {
        match sc_of(heap, vs[i]) {
            Some(x) => scalars.push(x),
            None => return None,
        }
        i += 1;
    }
    Some(scalars)
}

/// Whether every part of a key matches its scalar, with as many scalars as parts.
fn key_matches(heap: &Heap, key: &[usize], ks: &[Sc]) -> bool {
    let mut ok = key.len() == ks.len();
    let mut i = 0;
    while ok && i < key.len() {
        ok = part_matches(heap, key[i], &ks[i]);
        i += 1;
    }
    ok
}

/// The instance of the row whose key matches the values: Lean `lookupOut`.
pub fn lookup_out(ctx: &Ctx, heap: &mut Heap, frame: usize, vs: &[usize]) -> Option<Outcome> {
    if vs.is_empty() {
        return None;
    }
    let rows = match &heap.cells[vs[0]] {
        Cell::Keyed(rows) => {
            let mut copy = Vec::new();
            let mut i = 0;
            while i < rows.len() {
                copy.push(Row {
                    instance: rows[i].instance,
                    key: copy_ids(&rows[i].key),
                });
                i += 1;
            }
            copy
        }
        _ => return None,
    };
    let keys = copy_tail(vs, 1);
    match scalars_of(heap, &keys) {
        None => None,
        Some(ks) => {
            let mut found = None;
            let mut i = 0;
            while found.is_none() && i < rows.len() {
                if key_matches(heap, &rows[i].key, &ks) {
                    found = Some(rows[i].instance);
                }
                i += 1;
            }
            match found {
                Some(instance) => Some(Outcome::Val(value_inst(heap, instance))),
                None => Some(raise(ctx, heap, frame, Req::Match(keys))),
            }
        }
    }
}
