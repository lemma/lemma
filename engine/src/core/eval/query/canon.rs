//! Canonical places: the roots of regions,
//! and the swap of the prefixes of two roots on the cells of the heap (Lean `swapK`, `rP`, `rV`,
//! `rT`, `rI`, `rF` of `Proofs/QueryRenameDefs.lean`).
//!
//! A root is a key that ends in a label and the position `0`: the path of the row at the position
//! `0` that `Supplied.rows` gives (`IsRoot`). The class of a root is its definition, its rows and
//! whether `AInstanceAt` reaches it (`OneClass`); the world decides the last (`world.rs`). Two roots
//! of one class are equal or neither is a prefix of the other (`incomparable`), so the swap of their
//! prefixes is an involution on keys, and on every cell that holds keys: it maps every key below one
//! root to the key below the other with the same part below, and fixes every other key.
//!
//! The swap is applied cell by cell with an explicit stack (the heap is acyclic: a cell holds only
//! earlier cells), memoised per pair of roots. A record holds no violation, so a violation, a source
//! or a subject is never renamed.

use crate::eval::cells::path_segments;
use crate::eval::heap::{Arg, Bind, Cell, Draft, Heap, Row, Seg};
use crate::eval::keyed::intern_table;
use crate::eval::outcome::Place;
use crate::eval::table::KeyTable;

/// The swap of the prefixes of two roots, given by their path ids (Lean `swapK a b`).
#[derive(Clone, Copy)]
pub struct Swap {
    pub a: usize,
    pub b: usize,
}

/// Two parts of a key are equal.
pub fn same_seg(x: Seg, y: Seg) -> bool {
    match (x, y) {
        (Seg::Label(p), Seg::Label(q)) => p == q,
        (Seg::Application(p), Seg::Application(q)) => p == q,
        (Seg::Position(p), Seg::Position(q)) => p == q,
        _ => false,
    }
}

/// The parts `pre` begin the parts `segs`.
pub fn starts_with(pre: &[Seg], segs: &[Seg]) -> bool {
    let mut ok = pre.len() <= segs.len();
    let mut i = 0;
    while ok && i < pre.len() {
        ok = same_seg(pre[i], segs[i]);
        i += 1;
    }
    ok
}

/// The key of some parts.
pub fn path_of(heap: &mut Heap, segs: &[Seg]) -> usize {
    let mut path = 0;
    let mut i = 0;
    while i < segs.len() {
        path = heap.intern(Draft::PathPush(path, segs[i]));
        i += 1;
    }
    path
}

/// A part is a label.
fn is_label(s: Seg) -> bool {
    matches!(s, Seg::Label(_))
}

/// A part is the position `0`.
fn is_position_zero(s: Seg) -> bool {
    match s {
        Seg::Position(j) => j == 0,
        _ => false,
    }
}

/// The length of the first prefix of a key, at least `start` parts long, that is a root: it ends in
/// a label and the position `0`.
pub fn first_root(segs: &[Seg], start: usize) -> Option<usize> {
    let mut i = 0;
    let mut found = None;
    while found.is_none() && i + 1 < segs.len() {
        if i + 2 >= start && is_label(segs[i]) && is_position_zero(segs[i + 1]) {
            found = Some(i + 2);
        }
        i += 1;
    }
    found
}

/// The length of the innermost root on the parts of a key (0 when there is none): the roots met
/// outermost first, as `World::canonicalize` meets them.
pub fn innermost_root(segs: &[Seg]) -> usize {
    let mut len = 0;
    let mut more = true;
    while more {
        match first_root(segs, len + 1) {
            Some(n) => len = n,
            None => more = false,
        }
    }
    len
}

/// Whether a key holds the position `0`.
pub fn has_zero(heap: &Heap, path: usize) -> bool {
    let segs = path_segments(heap, path);
    let mut found = false;
    let mut i = 0;
    while !found && i < segs.len() {
        found = matches!(segs[i], Seg::Position(0));
        i += 1;
    }
    found
}

/// The key with every position `0` made `1`: a key that it matches (`Key.Matches`), at the same
/// site, since a site reads a position only as at least `1` (`Site.row`).
pub fn zero_to_one(heap: &mut Heap, path: usize) -> usize {
    let mut segs = path_segments(heap, path);
    let mut i = 0;
    while i < segs.len() {
        if matches!(segs[i], Seg::Position(0)) {
            segs[i] = Seg::Position(1);
        }
        i += 1;
    }
    path_of(heap, &segs)
}

/// The key with the prefix of one root replaced by the other root, or the key itself when neither
/// root is a prefix of it (Lean `swapK`).
pub fn swap_path(heap: &mut Heap, s: Swap, path: usize) -> usize {
    let segs = path_segments(heap, path);
    let a = path_segments(heap, s.a);
    let b = path_segments(heap, s.b);
    let (from, to) = if starts_with(&a, &segs) {
        (a.len(), b)
    } else if starts_with(&b, &segs) {
        (b.len(), a)
    } else {
        return path;
    };
    let mut out = to;
    let mut i = from;
    while i < segs.len() {
        out.push(segs[i]);
        i += 1;
    }
    path_of(heap, &out)
}

/// The cells a cell holds whose swap its swap is made of.
fn kids(heap: &Heap, id: usize) -> Vec<usize> {
    let mut out = Vec::new();
    match heap.cells[id] {
        Cell::PathEnd
        | Cell::PathPush(_, _)
        | Cell::Bool(_)
        | Cell::Num(_)
        | Cell::Radical(_, _)
        | Cell::Pair(_, _)
        | Cell::Amount(_, _)
        | Cell::Text(_) => {}
        Cell::Range(a, b) => {
            out.push(a);
            out.push(b);
        }
        Cell::List(s) => out.extend_from_slice(heap.ids_of(s)),
        Cell::Inst(i) => out.push(i),
        Cell::Keyed(r, v) => {
            let rows = heap.rows_of(r);
            let mut k = 0;
            while k < rows.len() {
                out.push(rows[k].instance);
                k += 1;
            }
            out.extend_from_slice(heap.ids_of(v));
        }
        Cell::Ready(v) => out.push(v),
        Cell::Pending(_, f) => out.push(f),
        Cell::Instance(_, p, s) => {
            out.push(p);
            let args = heap.args_of(s);
            let mut k = 0;
            while k < args.len() {
                out.push(args[k].thunk);
                k += 1;
            }
        }
        Cell::FrameRoot(i, _) => out.push(i),
        Cell::Frame(i, _, b, parent) => {
            out.push(i);
            out.push(b.thunk);
            out.push(parent);
        }
        Cell::Subject(_, _, _) | Cell::Source(_, _) | Cell::Violation(_) => {
            panic!("BUG: a record and a place hold no violation, so none is renamed")
        }
    }
    out
}

/// The number of cells a cell holds (`kids`), without building them.
fn kid_count(heap: &Heap, id: usize) -> usize {
    match heap.cells[id] {
        Cell::PathEnd
        | Cell::PathPush(_, _)
        | Cell::Bool(_)
        | Cell::Num(_)
        | Cell::Radical(_, _)
        | Cell::Pair(_, _)
        | Cell::Amount(_, _)
        | Cell::Text(_) => 0,
        Cell::Range(_, _) => 2,
        Cell::List(s) => heap.ids_of(s).len(),
        Cell::Inst(_) => 1,
        Cell::Keyed(r, v) => heap.rows_of(r).len() + heap.ids_of(v).len(),
        Cell::Ready(_) => 1,
        Cell::Pending(_, _) => 1,
        Cell::Instance(_, _, s) => 1 + heap.args_of(s).len(),
        Cell::FrameRoot(_, _) => 1,
        Cell::Frame(_, _, _, _) => 3,
        Cell::Subject(_, _, _) | Cell::Source(_, _) | Cell::Violation(_) => {
            panic!("BUG: a record and a place hold no violation, so none is renamed")
        }
    }
}

/// The cell at the index `k` of the cells a cell holds (`kids`), for `k` below `kid_count`.
fn kid_at(heap: &Heap, id: usize, k: usize) -> usize {
    match heap.cells[id] {
        Cell::Range(a, b) => {
            if k == 0 {
                a
            } else {
                b
            }
        }
        Cell::List(s) => heap.ids_of(s)[k],
        Cell::Inst(i) => i,
        Cell::Keyed(r, v) => {
            let rows = heap.rows_of(r);
            if k < rows.len() {
                rows[k].instance
            } else {
                heap.ids_of(v)[k - rows.len()]
            }
        }
        Cell::Ready(v) => v,
        Cell::Pending(_, f) => f,
        Cell::Instance(_, p, s) => {
            if k == 0 {
                p
            } else {
                heap.args_of(s)[k - 1].thunk
            }
        }
        Cell::FrameRoot(i, _) => i,
        Cell::Frame(i, _, b, parent) => {
            if k == 0 {
                i
            } else if k == 1 {
                b.thunk
            } else {
                parent
            }
        }
        _ => panic!("BUG: a kid is of a cell that holds cells"),
    }
}

/// The swaps of cells made so far: (first root, second root, cell) to the swapped cell, with the
/// roots in increasing order (the swap of `a` and `b` is that of `b` and `a`).
pub struct Renamer {
    memo: KeyTable,
}

impl Renamer {
    pub fn new() -> Renamer {
        Renamer {
            memo: KeyTable::new(),
        }
    }

    #[cfg(test)]
    pub(super) fn memo_len(&self) -> usize {
        self.memo.entries.len()
    }

    fn key(s: Swap, id: usize) -> (usize, usize, usize) {
        if s.a <= s.b {
            (s.a, s.b, id)
        } else {
            (s.b, s.a, id)
        }
    }

    fn get(&self, s: Swap, id: usize) -> usize {
        match self.memo.get(Renamer::key(s, id)) {
            Some(x) => x,
            None => panic!("BUG: a cell is swapped after the cells it holds"),
        }
    }

    /// The cell from the swaps of the cells it holds.
    fn build(&mut self, heap: &mut Heap, s: Swap, id: usize) -> usize {
        let cell = heap.cells[id];
        let ks = kids(heap, id);
        let mut mapped = Vec::new();
        let mut same = true;
        let mut k = 0;
        while k < ks.len() {
            let x = self.get(s, ks[k]);
            same = same && x == ks[k];
            mapped.push(x);
            k += 1;
        }
        match cell {
            Cell::PathEnd | Cell::PathPush(_, _) => return swap_path(heap, s, id),
            _ => {}
        }
        if same {
            return id;
        }
        match cell {
            Cell::Range(_, _) => heap.intern(Draft::Range(mapped[0], mapped[1])),
            Cell::List(_) => heap.intern(Draft::List(&mapped)),
            Cell::Inst(_) => heap.intern(Draft::Inst(mapped[0])),
            Cell::Keyed(r, _) => {
                let old = heap.rows_of(r).to_vec();
                let mut rows: Vec<Row> = Vec::new();
                let mut k = 0;
                while k < old.len() {
                    rows.push(Row {
                        instance: mapped[k],
                        key_start: old[k].key_start,
                        key_len: old[k].key_len,
                    });
                    k += 1;
                }
                let values = mapped[old.len()..].to_vec();
                intern_table(heap, &rows, &values)
            }
            Cell::Ready(_) => heap.intern(Draft::Ready(mapped[0])),
            Cell::Pending(e, _) => heap.intern(Draft::Pending(e, mapped[0])),
            Cell::Instance(d, _, a) => {
                let old = heap.args_of(a).to_vec();
                let mut args: Vec<Arg> = Vec::new();
                let mut k = 0;
                while k < old.len() {
                    args.push(Arg {
                        label: old[k].label,
                        thunk: mapped[k + 1],
                    });
                    k += 1;
                }
                heap.intern(Draft::Instance(d, mapped[0], &args))
            }
            Cell::FrameRoot(_, o) => heap.intern(Draft::FrameRoot(mapped[0], o)),
            Cell::Frame(_, o, b, _) => heap.intern(Draft::Frame(
                mapped[0],
                o,
                Bind {
                    thunk: mapped[1],
                    position: b.position,
                    operator: b.operator,
                },
                mapped[2],
            )),
            _ => panic!("BUG: a cell with nothing to swap is itself"),
        }
    }

    /// The swap of a cell: a value, a thunk, an instance, a frame or a key. A walk in depth over
    /// the cells not yet swapped: `path` is the way from `id` to the cell on top, each cell with
    /// the index of its next kid. A cell holds only older cells, so the path holds each cell once
    /// and is no longer than the heap has cells.
    pub fn cell(&mut self, heap: &mut Heap, s: Swap, id: usize) -> usize {
        let mut path: Vec<usize> = Vec::new();
        let mut next: Vec<usize> = Vec::new();
        if self.memo.get(Renamer::key(s, id)).is_none() {
            path.push(id);
            next.push(0);
        }
        while !path.is_empty() {
            let n = path.len();
            let top = path[n - 1];
            let k = next[n - 1];
            if k < kid_count(heap, top) {
                next[n - 1] = k + 1;
                let kid = kid_at(heap, top, k);
                if self.memo.get(Renamer::key(s, kid)).is_none() {
                    path.push(kid);
                    next.push(0);
                }
            } else {
                let x = self.build(heap, s, top);
                self.memo.insert(Renamer::key(s, top), x);
                path.resize(n - 1, 0);
                next.resize(n - 1, 0);
            }
        }
        self.get(s, id)
    }

    /// The swap of a place: of its frame (Lean `rP`).
    pub fn place(&mut self, heap: &mut Heap, s: Swap, p: Place) -> Place {
        Place {
            frame: self.cell(heap, s, p.frame),
            expr: p.expr,
        }
    }
}

impl Default for Renamer {
    fn default() -> Renamer {
        Renamer::new()
    }
}

/// Whether every instance that a cell holds, at any depth, is at a key below the root (Lean
/// `oP (Below ..)` for the place of a region): the premise of `world_rename` for a place renamed.
/// A walk in depth over the cells not yet seen, as `Renamer::cell`: the path holds each cell once.
pub fn all_below(heap: &Heap, id: usize, root: usize) -> bool {
    let pre = path_segments(heap, root);
    let mut seen = KeyTable::new();
    let mut path: Vec<usize> = Vec::new();
    let mut next: Vec<usize> = Vec::new();
    let mut ok = true;
    seen.insert((id, 0, 0), 0);
    path.push(id);
    next.push(0);
    if let Cell::Instance(_, p, _) = heap.cells[id] {
        ok = starts_with(&pre, &path_segments(heap, p));
    }
    while ok && !path.is_empty() {
        let n = path.len();
        let top = path[n - 1];
        let k = next[n - 1];
        let count = if matches!(heap.cells[top], Cell::PathEnd | Cell::PathPush(_, _)) {
            0
        } else {
            kid_count(heap, top)
        };
        if k < count {
            next[n - 1] = k + 1;
            let kid = kid_at(heap, top, k);
            if seen.insert((kid, 0, 0), 0) {
                if let Cell::Instance(_, p, _) = heap.cells[kid] {
                    ok = starts_with(&pre, &path_segments(heap, p));
                }
                path.push(kid);
                next.push(0);
            }
        } else {
            path.resize(n - 1, 0);
            next.resize(n - 1, 0);
        }
    }
    ok
}

#[cfg(test)]
mod tests;
