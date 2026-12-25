//! Propagate the decisions of one condition over reverse operand edges.
//! Rows contain one edge per occurrence. A place enters the work stack
//! only at initialization or when its last outstanding vote arrives.

use super::inspection;
use super::machine::{pending_place, try_strict_parts, GivenAt, KeySet, RequiredKeys};
use super::table::{IdSet, PlaceTable};
use crate::eval::cells::{
    frame_binder, frame_instance, instance_argument, instance_definition, instance_path,
    FrameBuffer,
};
use crate::eval::context::Ctx;
use crate::eval::heap::Heap;
use crate::eval::outcome::{Memo, Place};
use crate::eval::steps::ApplicationBuffer;
use crate::eval::storage::Stop;
use crate::eval::table::{IndexBuffer, KeyTable};
use crate::ir::program::Node;
use crate::ir::syntax::{Elem, Ty};
use crate::plan::premises::TableBuffer;
use crate::plan::typing::Slot;

/// One reverse row per memo entry. A disabled rule needs a notification
/// and has no operands. A seed needs none.
struct Votes {
    users: Vec<Vec<usize>>,
    left: Vec<usize>,
}

impl Votes {
    fn new<M: TableBuffer<Vec<usize>> + TableBuffer<usize>>(
        n: usize,
        host: &mut M,
    ) -> Result<Self, Stop> {
        let mut users = host.fresh(n)?;
        let mut left = host.fresh(n)?;
        let mut i = 0;
        while i < n {
            users.push(Vec::new());
            left.push(1);
            i += 1;
        }
        Ok(Self { users, left })
    }

    fn edge<M: Slot<usize>>(
        &mut self,
        child: usize,
        parent: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        host.store(&mut self.users[child], parent)
    }

    /// The test alone suffices. For an unresolved test both arms must
    /// agree, so the test has two votes and each arm has one.
    fn choice<M: Slot<usize>>(
        &mut self,
        parent: usize,
        test: usize,
        yes: usize,
        no: usize,
        decision: Option<bool>,
        host: &mut M,
    ) -> Result<(), Stop> {
        self.edge(test, parent, host)?;
        match decision {
            Some(b) => self.edge(if b { yes } else { no }, parent, host),
            None => {
                self.edge(test, parent, host)?;
                self.edge(yes, parent, host)?;
                self.edge(no, parent, host)?;
                self.left[parent] = 2;
                Ok(())
            }
        }
    }

    fn finish<M: TableBuffer<usize>>(self, host: &mut M) -> Result<Vec<usize>, Stop> {
        propagate(&self.users, self.left, host)
    }
}

fn entry(memo: &Memo, p: Place) -> usize {
    match memo.index_of(p) {
        Some(i) => i,
        None => panic!("BUG: a condition operand is missing from the total answer"),
    }
}

fn member<M: FrameBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    instance: usize,
    label: usize,
    host: &mut M,
) -> Result<Place, Stop> {
    let d = instance_definition(heap, instance);
    match ctx.member(d, label) {
        Some(m) => {
            let frame = host.frame(heap, instance, Some(label))?;
            Ok(Place {
                frame,
                expr: m.expr,
            })
        }
        None => panic!("BUG: an evaluated name has no member"),
    }
}

/// Follow actual forwarding reads only. An unbound given with a fallback
/// can stop using that fallback when an input is supplied.
fn forwarding<M: FrameBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    p: Place,
    host: &mut M,
) -> Result<Option<Place>, Stop> {
    let instance = frame_instance(heap, p.frame);
    match &ctx.program.exprs.nodes[p.expr] {
        Node::Name(l) => Ok(Some(member(ctx, heap, instance, *l, host)?)),
        Node::Binder(k) => match frame_binder(heap, p.frame, *k) {
            Some(t) => Ok(pending_place(heap, t)),
            None => panic!("BUG: an evaluated binder has no binding"),
        },
        Node::Given(l, _) => match instance_argument(heap, instance, *l) {
            Some(t) => Ok(pending_place(heap, t)),
            None => Ok(None),
        },
        _ => Ok(None),
    }
}

fn free_parts(memo: &Memo, prior: &[bool], frame: usize, args: &[usize]) -> bool {
    let mut i = 0;
    let mut free = true;
    while i < args.len() && free {
        let q = Place {
            frame,
            expr: args[i],
        };
        free = prior[entry(memo, q)];
        i += 1;
    }
    free
}

fn free_input(ctx: Ctx, heap: &Heap, frame: usize, field: usize, label: (usize, bool)) -> bool {
    let instance = frame_instance(heap, frame);
    let definition = instance_definition(heap, instance);
    match ctx.member(definition, field) {
        Some(m) => {
            (field != label.0 || (instance_path(heap, instance) == 0) != label.1)
                && instance_argument(heap, instance, field).is_none()
                && matches!(&m.ty, Ty::Elem(Elem::Boolean | Elem::Number))
        }
        None => false,
    }
}

fn free_at<M: FrameBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    prior: &[bool],
    p: Place,
    label: (usize, bool),
    host: &mut M,
) -> Result<bool, Stop> {
    let frame = p.frame;
    match &ctx.program.exprs.nodes[p.expr] {
        Node::Number(_) | Node::Boolean(_) | Node::Text(_) => Ok(true),
        Node::Given(field, None) => Ok(free_input(ctx, heap, frame, *field, label)),
        Node::Name(l) => {
            let instance = frame_instance(heap, frame);
            let q = member(ctx, heap, instance, *l, host)?;
            Ok(prior[entry(memo, q)])
        }
        Node::Prim(_, args) | Node::Violate(_, args, _) => Ok(free_parts(memo, prior, frame, args)),
        Node::IsVeto(x) => Ok(prior[entry(memo, Place { frame, expr: *x })]),
        _ => Ok(false),
    }
}

/// Certify the absence of a particular input label in memo order.
/// Bound inputs and operands with possible unit reads remain candidates.
pub(super) fn label_free<M: FrameBuffer + TableBuffer<bool>>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    label: (usize, bool),
    host: &mut M,
) -> Result<Vec<bool>, Stop> {
    let mut prior = host.fresh(memo.entries.len())?;
    let mut i = 0;
    while i < memo.entries.len() {
        let free = free_at(ctx, heap, memo, &prior, memo.entries[i].place, label, host)?;
        prior.push(free);
        i += 1;
    }
    Ok(prior)
}

pub(super) fn flags<M: FrameBuffer + TableBuffer<bool>>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    guard: usize,
    host: &mut M,
) -> Result<Vec<bool>, Stop> {
    let mut same: Vec<bool> = host.fresh(memo.entries.len())?;
    let mut i = 0;
    while i < memo.entries.len() {
        let mut aligned = false;
        if i == guard {
            aligned = true;
        } else {
            let p = memo.entries[i].place;
            if let Some(q) = forwarding(ctx, heap, p, host)? {
                aligned = same[entry(memo, q)];
            }
        }
        same.push(aligned);
        i += 1;
    }
    Ok(same)
}

struct Split<'a> {
    same: &'a [bool],
    value: bool,
}

impl Votes {
    fn strict<M: Slot<usize>>(
        &mut self,
        memo: &Memo,
        parent: usize,
        frame: usize,
        parts: &[usize],
        host: &mut M,
    ) -> Result<(), Stop> {
        let mut i = 0;
        while i < parts.len() {
            let x = entry(
                memo,
                Place {
                    frame,
                    expr: parts[i],
                },
            );
            self.edge(x, parent, host)?;
            i += 1;
        }
        Ok(())
    }

    fn gate<M: Slot<usize> + FrameBuffer>(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        parent: usize,
        split: &Split,
        host: &mut M,
    ) -> Result<(), Stop> {
        let p = memo.entries[parent].place;
        let frame = p.frame;
        let node = &ctx.program.exprs.nodes[p.expr];
        match node {
            Node::Name(l) => {
                let instance = frame_instance(heap, frame);
                let child = member(ctx, heap, instance, *l, host)?;
                self.edge(entry(memo, child), parent, host)
            }
            Node::Choose(d, bs, _) if bs.len() == 1 => {
                let test = entry(
                    memo,
                    Place {
                        frame,
                        expr: bs[0].condition,
                    },
                );
                let yes = entry(
                    memo,
                    Place {
                        frame,
                        expr: bs[0].value,
                    },
                );
                let no = entry(memo, Place { frame, expr: *d });
                let decision = if split.same[test] {
                    Some(split.value)
                } else {
                    None
                };
                self.choice(parent, test, yes, no, decision, host)
            }
            _ => {
                let parts = try_strict_parts(node, host)?;
                self.strict(memo, parent, frame, &parts, host)
            }
        }
    }
}

/// One restricted mandatory-input pass. The base answers and forwarding
/// flags are each in the order of the total memo.
pub(super) fn restrict<
    M: FrameBuffer + TableBuffer<Vec<usize>> + TableBuffer<usize> + Slot<usize>,
>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    base: &[bool],
    same: &[bool],
    value: bool,
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let split = Split { same, value };
    let mut votes = Votes::new(memo.entries.len(), host)?;
    let mut i = 0;
    while i < memo.entries.len() {
        if base[i] {
            votes.left[i] = 0;
        } else {
            votes.gate(ctx, heap, memo, i, &split, host)?;
        }
        i += 1;
    }
    votes.finish(host)
}

/// For a missing input to be impossible, every compatible arm must
/// exclude it. Reading the condition can itself require the input.
struct Cut<'a> {
    free: &'a [bool],
    blocked: &'a [usize],
    same: &'a [bool],
    value: bool,
}

impl Votes {
    fn exclude_at<M: Slot<usize> + FrameBuffer>(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        parent: usize,
        cut: &Cut,
        host: &mut M,
    ) -> Result<(), Stop> {
        let p = memo.entries[parent].place;
        let frame = p.frame;
        match &ctx.program.exprs.nodes[p.expr] {
            Node::Name(l) => {
                let instance = frame_instance(heap, frame);
                let child = member(ctx, heap, instance, *l, host)?;
                self.edge(entry(memo, child), parent, host)
            }
            Node::Prim(_, args) => {
                self.left[parent] = args.len();
                self.strict(memo, parent, frame, args, host)
            }
            Node::Choose(d, bs, _) if bs.len() == 1 => {
                let test = entry(
                    memo,
                    Place {
                        frame,
                        expr: bs[0].condition,
                    },
                );
                if cut.free[test] {
                    let yes = entry(
                        memo,
                        Place {
                            frame,
                            expr: bs[0].value,
                        },
                    );
                    let no = entry(memo, Place { frame, expr: *d });
                    if cut.same[test] {
                        self.edge(if cut.value { yes } else { no }, parent, host)?;
                    } else {
                        self.left[parent] = 2;
                        self.edge(yes, parent, host)?;
                        self.edge(no, parent, host)?;
                    }
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
}

fn exclude<M: FrameBuffer + TableBuffer<Vec<usize>> + TableBuffer<usize> + Slot<usize>>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    cut: Cut,
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let mut votes = Votes::new(memo.entries.len(), host)?;
    let mut i = 0;
    while i < memo.entries.len() {
        if cut.free[i] || cut.blocked[i] == 0 {
            votes.left[i] = 0;
        } else {
            votes.exclude_at(ctx, heap, memo, i, &cut, host)?;
        }
        i += 1;
    }
    votes.finish(host)
}

struct Candidate<'a> {
    memo: &'a Memo,
    base: &'a [bool],
    free: &'a [bool],
    target: usize,
}

impl Candidate<'_> {
    fn survives<M: FrameBuffer + TableBuffer<Vec<usize>> + TableBuffer<usize> + Slot<usize>>(
        &self,
        ctx: Ctx,
        heap: &mut Heap,
        same: &[bool],
        value: bool,
        host: &mut M,
    ) -> Result<bool, Stop> {
        let blocked = restrict(ctx, heap, self.memo, self.base, same, value, host)?;
        let cut = Cut {
            free: self.free,
            blocked: &blocked,
            same,
            value,
        };
        let left = exclude(ctx, heap, self.memo, cut, host)?;
        Ok(left[self.target] != 0)
    }

    fn possible<
        M: FrameBuffer
            + TableBuffer<Vec<usize>>
            + TableBuffer<usize>
            + TableBuffer<bool>
            + Slot<usize>,
    >(
        &self,
        ctx: Ctx,
        heap: &mut Heap,
        guard: usize,
        host: &mut M,
    ) -> Result<bool, Stop> {
        let same = flags(ctx, heap, self.memo, guard, host)?;
        if self.survives(ctx, heap, &same, false, host)? {
            return Ok(true);
        }
        self.survives(ctx, heap, &same, true, host)
    }
}

pub(super) fn retain_label<
    M: FrameBuffer + TableBuffer<Vec<usize>> + TableBuffer<usize> + TableBuffer<bool> + Slot<usize>,
>(
    ctx: Ctx,
    heap: &mut Heap,
    selection: Selection,
    base: &[bool],
    label: (usize, bool),
    host: &mut M,
) -> Result<bool, Stop> {
    let free = label_free(ctx, heap, selection.memo, label, host)?;
    let candidate = Candidate {
        memo: selection.memo,
        base,
        free: &free,
        target: selection.target,
    };
    let mut keep = candidate.possible(ctx, heap, selection.target, host)?;
    let mut i = 0;
    while keep && i < selection.guards.len() {
        keep = candidate.possible(ctx, heap, selection.guards[i], host)?;
        i += 1;
    }
    Ok(keep)
}

/// Process one guard at a time. A key is necessary if both decision
/// passes require it, including when one decision cannot yield a value.
fn both<
    M: FrameBuffer + TableBuffer<Vec<usize>> + TableBuffer<usize> + TableBuffer<bool> + Slot<usize>,
>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    base: &[bool],
    target: usize,
    guard: usize,
    host: &mut M,
) -> Result<bool, Stop> {
    let same = flags(ctx, heap, memo, guard, host)?;
    let negative = restrict(ctx, heap, memo, base, &same, false, host)?;
    if negative[target] != 0 {
        return Ok(false);
    }
    let positive = restrict(ctx, heap, memo, base, &same, true, host)?;
    Ok(positive[target] == 0)
}

pub(super) fn mandatory<
    M: FrameBuffer + TableBuffer<Vec<usize>> + TableBuffer<usize> + TableBuffer<bool> + Slot<usize>,
>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    base: &[bool],
    target: usize,
    guards: &[usize],
    host: &mut M,
) -> Result<bool, Stop> {
    if base[target] {
        return Ok(true);
    }
    let mut found = both(ctx, heap, memo, base, target, target, host)?;
    let mut i = 0;
    while !found && i < guards.len() {
        found = both(ctx, heap, memo, base, target, guards[i], host)?;
        i += 1;
    }
    Ok(found)
}

/// A row points into the accepting table. Several occurrences can use
/// the same answer without copying its keys.
pub(super) struct Answers {
    pub(super) sets: Vec<KeySet>,
    pub(super) rows: Vec<usize>,
}

/// The accepting solver can retain entries from an earlier round. Only
/// finished rows have answers, and a total memo can also contain places
/// outside the target's dependencies.
impl Answers {
    fn slot(table: &PlaceTable, finished: &[bool], p: Place, outside: usize) -> usize {
        match table.id_of(p) {
            Some(id) if id < finished.len() && finished[id] => id,
            _ => outside,
        }
    }

    fn bind<M: IndexBuffer + FrameBuffer + ApplicationBuffer + TableBuffer<bool>>(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        i: usize,
        id: usize,
        host: &mut M,
    ) -> Result<(), Stop> {
        let p = memo.entries[i].place;
        if id != self.sets.len() - 1 && inspection::is_probe(ctx, p.expr) {
            let keys = inspection::try_scan(ctx, heap, memo, i, host)?;
            self.sets[id] = KeySet::Keys(keys);
        }
        self.rows.push(id);
        Ok(())
    }

    pub(super) fn columns<
        M: IndexBuffer
            + FrameBuffer
            + ApplicationBuffer
            + TableBuffer<bool>
            + TableBuffer<usize>
            + Slot<KeySet>,
    >(
        table: &PlaceTable,
        finished: &[bool],
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        mut sets: Vec<KeySet>,
        host: &mut M,
    ) -> Result<Answers, Stop> {
        let outside = sets.len();
        host.store(&mut sets, KeySet::All)?;
        let rows = host.fresh(memo.entries.len())?;
        let mut answers = Answers { sets, rows };
        let mut i = 0;
        while i < memo.entries.len() {
            let id = Self::slot(table, finished, memo.entries[i].place, outside);
            answers.bind(ctx, heap, memo, i, id, host)?;
            i += 1;
        }
        Ok(answers)
    }
}

impl Answers {
    /// The widening solve has no key columns. Its finite rows are viable.
    /// No accepting request or second solve is needed.
    pub(super) fn widening<M: TableBuffer<usize> + TableBuffer<bool> + Slot<KeySet>>(
        table: &PlaceTable,
        finished: &[bool],
        memo: &Memo,
        mut sets: Vec<KeySet>,
        host: &mut M,
    ) -> Result<(Self, Vec<bool>), Stop> {
        let outside = sets.len();
        host.store(&mut sets, KeySet::All)?;
        let mut rows = host.fresh(memo.entries.len())?;
        let mut blocked = host.fresh(memo.entries.len())?;
        let mut i = 0;
        while i < memo.entries.len() {
            let id = Self::slot(table, finished, memo.entries[i].place, outside);
            rows.push(id);
            blocked.push(sets[id].is_all());
            i += 1;
        }
        Ok((Answers { sets, rows }, blocked))
    }
}

fn decide_label<
    M: FrameBuffer + TableBuffer<Vec<usize>> + TableBuffer<usize> + TableBuffer<bool> + IndexBuffer,
>(
    ctx: Ctx,
    heap: &mut Heap,
    selection: Selection,
    base: &[bool],
    row: GivenAt,
    labels: &mut KeyTable,
    host: &mut M,
) -> Result<bool, Stop> {
    let root = row.instance == 0;
    let key = (row.label, if root { 1 } else { 0 }, 0);
    match labels.get(key) {
        Some(bit) => Ok(bit != 0),
        None => {
            let keep = retain_label(ctx, heap, selection, base, (row.label, root), host)?;
            host.remember(labels, key, if keep { 1 } else { 0 })?;
            Ok(keep)
        }
    }
}

/// A wildcard and any concrete rows at the same nested label share
/// the decision. Retain the original paths and their first-visit order.
pub(super) fn filter<
    M: FrameBuffer + TableBuffer<Vec<usize>> + TableBuffer<usize> + TableBuffer<bool> + IndexBuffer,
>(
    ctx: Ctx,
    heap: &mut Heap,
    selection: Selection,
    base: &[bool],
    mut givens: Vec<GivenAt>,
    host: &mut M,
) -> Result<Vec<GivenAt>, Stop> {
    let mut labels = host.index()?;
    let mut kept = 0;
    let mut i = 0;
    while i < givens.len() {
        let row = givens[i];
        let input = Selection {
            memo: selection.memo,
            target: selection.target,
            guards: selection.guards,
        };
        let keep = decide_label(ctx, heap, input, base, row, &mut labels, host)?;
        if keep {
            givens[kept] = row;
            kept += 1;
        }
        i += 1;
    }
    if kept < givens.len() {
        let first = givens[0];
        givens.resize(kept, first);
    }
    Ok(givens)
}

/// Forwarded values share a condition only when they lead to the same
/// concrete place, including the frame. Total visits each such read first.
fn anchors<M: FrameBuffer + TableBuffer<usize>>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let mut ids: Vec<usize> = host.fresh(memo.entries.len())?;
    let mut i = 0;
    while i < memo.entries.len() {
        let p = memo.entries[i].place;
        let id = match forwarding(ctx, heap, p, host)? {
            Some(q) => ids[entry(memo, q)],
            None => i,
        };
        ids.push(id);
        i += 1;
    }
    Ok(ids)
}

struct Occurrences {
    seen: IdSet,
    repeated: IdSet,
}

impl Occurrences {
    fn record<M: IndexBuffer>(&mut self, g: usize, host: &mut M) -> Result<(), Stop> {
        if !self.seen.try_insert(g, host)? {
            self.repeated.try_insert(g, host)?;
        }
        Ok(())
    }
}

impl Answers {
    pub(super) fn guards<M: IndexBuffer + FrameBuffer + TableBuffer<usize>>(
        &self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        host: &mut M,
    ) -> Result<Vec<usize>, Stop> {
        let ids = anchors(ctx, heap, memo, host)?;
        let seen = IdSet::try_new(host)?;
        let repeated = IdSet::try_new(host)?;
        let mut uses = Occurrences { seen, repeated };
        let mut i = 0;
        while i < memo.entries.len() {
            if self.rows[i] != self.sets.len() - 1 {
                let p = memo.entries[i].place;
                if let Node::Choose(_, bs, _) = &ctx.program.exprs.nodes[p.expr] {
                    if bs.len() == 1 {
                        let j = entry(
                            memo,
                            Place {
                                frame: p.frame,
                                expr: bs[0].condition,
                            },
                        );
                        uses.record(ids[j], host)?;
                    }
                }
            }
            i += 1;
        }
        Ok(uses.repeated.items)
    }
}

pub(super) struct Selection<'a> {
    pub(super) memo: &'a Memo,
    pub(super) target: usize,
    pub(super) guards: &'a [usize],
}

impl Answers {
    fn column<M: TableBuffer<bool>>(&self, key: usize, host: &mut M) -> Result<Vec<bool>, Stop> {
        let mut bits = host.fresh(self.rows.len())?;
        let mut i = 0;
        while i < self.rows.len() {
            let present = match &self.sets[self.rows[i]] {
                KeySet::All => true,
                KeySet::Keys(keys) => keys.contains(key),
            };
            bits.push(present);
            i += 1;
        }
        Ok(bits)
    }

    fn extend<M: IndexBuffer>(&self, i: usize, keys: &mut IdSet, host: &mut M) -> Result<(), Stop> {
        if let KeySet::Keys(row) = &self.sets[self.rows[i]] {
            keys.try_insert_all(row, host)?;
        }
        Ok(())
    }

    fn candidates<M: IndexBuffer>(&self, target: usize, host: &mut M) -> Result<Vec<usize>, Stop> {
        let mut keys = IdSet::try_new(host)?;
        self.extend(target, &mut keys, host)?;
        let mut i = 0;
        while i < self.rows.len() {
            if i != target {
                self.extend(i, &mut keys, host)?;
            }
            i += 1;
        }
        Ok(keys.items)
    }

    /// The empty path has heap id zero. Its necessity implies that every
    /// path is required, even one that does not occur in any finite row.
    pub(super) fn collect<
        M: FrameBuffer
            + TableBuffer<Vec<usize>>
            + TableBuffer<usize>
            + TableBuffer<bool>
            + IndexBuffer,
    >(
        &self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        target: usize,
        guards: &[usize],
        host: &mut M,
    ) -> Result<RequiredKeys, Stop> {
        let empty = self.column(0, host)?;
        if mandatory(ctx, heap, memo, &empty, target, guards, host)? {
            Ok(RequiredKeys::All)
        } else {
            self.finite(ctx, heap, memo, target, guards, host)
        }
    }

    fn select<
        M: FrameBuffer
            + TableBuffer<Vec<usize>>
            + TableBuffer<usize>
            + TableBuffer<bool>
            + IndexBuffer,
    >(
        &self,
        ctx: Ctx,
        heap: &mut Heap,
        selection: &Selection,
        key: usize,
        chosen: &mut Vec<usize>,
        host: &mut M,
    ) -> Result<(), Stop> {
        let base = self.column(key, host)?;
        if mandatory(
            ctx,
            heap,
            selection.memo,
            &base,
            selection.target,
            selection.guards,
            host,
        )? {
            host.store(chosen, key)?;
        }
        Ok(())
    }

    fn finite<
        M: FrameBuffer
            + TableBuffer<Vec<usize>>
            + TableBuffer<usize>
            + TableBuffer<bool>
            + IndexBuffer,
    >(
        &self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        target: usize,
        guards: &[usize],
        host: &mut M,
    ) -> Result<RequiredKeys, Stop> {
        let keys = self.candidates(target, host)?;
        let mut chosen = Vec::new();
        let mut i = 0;
        while i < keys.len() {
            let selection = Selection {
                memo,
                target,
                guards,
            };
            self.select(ctx, heap, &selection, keys[i], &mut chosen, host)?;
            i += 1;
        }
        Ok(RequiredKeys::Keys(chosen))
    }
}

fn notify(row: &[usize], left: &mut [usize], waiting: &mut Vec<usize>) {
    let mut i = 0;
    while i < row.len() {
        let y = row[i];
        let count = left[y];
        if count > 0 {
            left[y] = count - 1;
            if count == 1 {
                waiting.push(y);
            }
        }
        i += 1;
    }
}

pub(super) fn propagate<M: TableBuffer<usize>>(
    users: &[Vec<usize>],
    mut left: Vec<usize>,
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let mut waiting = host.fresh(left.len())?;
    let mut i = left.len();
    while i > 0 {
        i -= 1;
        if left[i] == 0 {
            waiting.push(i);
        }
    }
    while !waiting.is_empty() {
        let last = waiting.len() - 1;
        let x = waiting[last];
        waiting.resize(last, 0);
        notify(&users[x], &mut left, &mut waiting);
    }
    Ok(left)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::storage::Reservations;

    #[test]
    fn choice_distinguishes_selected_arms_from_independent_alternatives() {
        for decision in [None, Some(false), Some(true)] {
            for mask in 0..8 {
                let left = Reservations::check_prefixes(|host| {
                    let mut votes = Votes::new(4, host)?;
                    votes.choice(3, 0, 1, 2, decision, host)?;
                    for i in 0..3 {
                        if mask & (1 << i) != 0 {
                            votes.left[i] = 0;
                        }
                    }
                    votes.finish(host)
                });
                let arms = match decision {
                    Some(true) => mask & 2 != 0,
                    Some(false) => mask & 4 != 0,
                    None => mask & 6 == 6,
                };
                assert_eq!(left[3] == 0, mask & 1 != 0 || arms);
            }
        }
    }

    #[test]
    fn repeated_guard_votes_release_a_choice_once_and_leave_a_cycle_unsettled() {
        let users = [vec![2, 2], vec![2], vec![3], vec![], vec![5], vec![4]];
        let left =
            Reservations::check_prefixes(|host| propagate(&users, vec![0, 0, 2, 1, 1, 1], host));
        assert_eq!(left, [0, 0, 0, 0, 1, 1]);
    }
}
