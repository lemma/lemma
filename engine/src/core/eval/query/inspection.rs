//! Mandatory operands of a veto inspection. Every unconditional operand
//! precedes its user in the answer, including operands of a failed step.

use super::graph::unmarked;
use super::machine::{pending_place, try_strict_parts, RequiredKeys};
use super::table::IdSet;
use crate::eval::cells::{
    frame_binder, frame_instance, instance_argument, instance_definition, instance_path,
    FrameBuffer,
};
use crate::eval::context::Ctx;
use crate::eval::heap::{Heap, Seg};
use crate::eval::outcome::{Memo, Place};
use crate::eval::steps::ApplicationBuffer;
use crate::eval::storage::Stop;
use crate::eval::table::IndexBuffer;
use crate::ir::program::Node;
use crate::ir::syntax::Op;
use crate::plan::premises::TableBuffer;

/// Both polarities read the same operand before producing a Boolean.
pub(crate) fn is_probe(ctx: Ctx, expr: usize) -> bool {
    let nodes = &ctx.program.exprs.nodes;
    match &nodes[expr] {
        Node::IsVeto(_) => true,
        Node::Prim(Op::Not, args) => args.len() == 1 && matches!(&nodes[args[0]], Node::IsVeto(_)),
        _ => false,
    }
}

/// A strict answer needs exactly the keys found by following unconditional
/// operands. The memo is already in dependency order. Only marked entries
/// contribute keys, even when the answer includes other requested rules.
pub(crate) fn use_scan(ctx: Ctx, memo: &Memo, expr: usize) -> bool {
    if is_probe(ctx, expr) {
        return true;
    }
    let mut i = 0;
    let mut strict = true;
    while strict && i < memo.entries.len() {
        let id = memo.entries[i].place.expr;
        strict = !matches!(
            &ctx.program.exprs.nodes[id],
            Node::Choose(_, _, _)
                | Node::And(_)
                | Node::Or(_)
                | Node::Project(_, _, _, _)
                | Node::Violate(_, _, _)
                | Node::IsVeto(_)
                | Node::Binder(_)
        );
        i += 1;
    }
    strict
}

fn mark(memo: &Memo, marks: &mut [bool], place: Place) {
    match memo.index_of(place) {
        Some(i) => marks[i] = true,
        None => panic!("BUG: an unconditional inspection operand has no memo entry"),
    }
}

fn operands(memo: &Memo, marks: &mut [bool], frame: usize, parts: &[usize]) {
    let mut i = 0;
    while i < parts.len() {
        let q = Place {
            frame,
            expr: parts[i],
        };
        mark(memo, marks, q);
        i += 1;
    }
}

fn binding(heap: &Heap, memo: &Memo, marks: &mut [bool], thunk: usize) {
    if let Some(q) = pending_place(heap, thunk) {
        mark(memo, marks, q);
    }
}

struct Scan {
    marks: Vec<bool>,
    keys: IdSet,
}

impl Scan {
    fn visit<M: IndexBuffer + FrameBuffer + ApplicationBuffer>(
        &mut self,
        ctx: Ctx,
        heap: &mut Heap,
        memo: &Memo,
        p: Place,
        host: &mut M,
    ) -> Result<(), Stop> {
        let instance = frame_instance(heap, p.frame);
        let node = &ctx.program.exprs.nodes[p.expr];
        match node {
            Node::Given(l, fallback) => match instance_argument(heap, instance, *l) {
                Some(t) => binding(heap, memo, &mut self.marks, t),
                None => {
                    if fallback.is_none() {
                        crate::eval::storage::room(heap.cells.len())?;
                        let path = instance_path(heap, instance);
                        let key = host.extend(heap, path, Seg::Label(*l))?;
                        self.keys.try_insert(key, host)?;
                    }
                }
            },
            Node::Name(l) => {
                let d = instance_definition(heap, instance);
                match ctx.member(d, *l) {
                    Some(m) => {
                        let frame = host.frame(heap, instance, Some(*l))?;
                        mark(
                            memo,
                            &mut self.marks,
                            Place {
                                frame,
                                expr: m.expr,
                            },
                        );
                    }
                    None => panic!("BUG: an evaluated name has no member"),
                }
            }
            Node::Binder(i) => match frame_binder(heap, p.frame, *i) {
                Some(t) => binding(heap, memo, &mut self.marks, t),
                None => panic!("BUG: an evaluated binder has no binding"),
            },
            Node::IsVeto(x) => mark(
                memo,
                &mut self.marks,
                Place {
                    frame: p.frame,
                    expr: *x,
                },
            ),
            Node::Violate(_, args, _) => operands(memo, &mut self.marks, p.frame, args),
            _ => {
                let parts = try_strict_parts(node, host)?;
                operands(memo, &mut self.marks, p.frame, &parts);
            }
        }
        Ok(())
    }
}

pub(crate) fn try_inspection<
    M: IndexBuffer + FrameBuffer + ApplicationBuffer + TableBuffer<bool>,
>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    root: usize,
    host: &mut M,
) -> Result<RequiredKeys, Stop> {
    let keys = try_scan(ctx, heap, memo, root, host)?;
    Ok(RequiredKeys::Keys(keys.items))
}

/// Keep the membership index when a surrounding choice needs the same
/// inspection for several candidate keys.
pub(crate) fn try_scan<M: IndexBuffer + FrameBuffer + ApplicationBuffer + TableBuffer<bool>>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    root: usize,
    host: &mut M,
) -> Result<IdSet, Stop> {
    let mut n = root + 1;
    let space = host.fresh(n)?;
    let marks = unmarked(space, n);
    let keys = IdSet::try_new(host)?;
    let mut scan = Scan { marks, keys };
    scan.marks[root] = true;
    while n > 0 {
        n -= 1;
        if scan.marks[n] {
            scan.visit(ctx, heap, memo, memo.entries[n].place, host)?;
        }
    }
    Ok(scan.keys)
}
