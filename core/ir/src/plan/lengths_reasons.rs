//! The reasons of the kind `Lengths` (`Reports.lean`: `Spot.Fails` of `.lengths`, `Spot.Secondary` of
//! `.lengths`, `Long.FailsAt`, `Long.SecondaryAt`), for the spots of a member and of the size of a
//! unit.
//!
//! `Long` is a relation of an expression and its evidence, and `Expr.LongStep` is deterministic: a
//! step goes to the part that both the expression and the evidence have, with the frames, the
//! body-ness and the binders of that part. So the positions of the walk are the paths, each position
//! has one, and `Long.FailsAt` holds at the path of a position where the local checks fail (the shape
//! of the evidence, `Expr.TotalLocal`, `Expr.LongSelf`) while `Long` holds at every part of it. A
//! position is a failure of its own exactly then. The walk is a worklist in which a part is after its
//! parent, so the failures are found from the last position to the first.

use crate::ir::annotations::Annotations;
use crate::ir::program::{Node, Program};
use crate::ir::syntax::{Elem, Ty};
use crate::plan::bound::{counts, sat_add, sat_mul, LARGEST};
use crate::plan::lengths::{binders_of_part, Lengths};
use crate::plan::measures::{find_member, member_ty};
use crate::plan::occurrences::{body_op, node_parts};
use crate::plan::ranking::list_element;
use crate::plan::reports::{Limits, Reason, Rejection, Report, Spot};
use crate::plan::scope::fits;
use crate::plan::types::{clone_elem, clone_ty};
use crate::plan::typing::{least_type, Scope};
use crate::plan::{
    ann_length, ann_part, ann_parts_len, ann_total, member_ann, size_ann, AnnRef, Shared,
};

/// A position of the walk of the evidence of an expression: the expression and its evidence, the
/// context of `Expr.LongStep` (the frames, whether a list operator's body holds it, the lengths of
/// the binders), its path from the root, the position of its parent and its index among the parts of
/// the parent, and what the local checks say of it.
struct Walked {
    expr: usize,
    ann: AnnRef,
    frames: u128,
    in_body: bool,
    bl: Vec<usize>,
    path: Vec<usize>,
    parent: usize,
    index: usize,
    /// The local checks do not hold: not `hl ∧ hloc` of `Long.node`.
    failing: bool,
    /// The evidence has not the shape of the expression.
    mismatch: bool,
}

/// The path with one more index.
fn extended(path: &[usize], i: usize) -> Vec<usize> {
    let mut out = path.to_vec();
    out.push(i);
    out
}

/// A position with the result of its local checks.
fn judged(lengths: Lengths, d: usize, w: Walked) -> Walked {
    let program = lengths.program;
    let node = &program.exprs.nodes[w.expr];
    let mismatch = node_parts(node).len() != ann_parts_len(lengths.annotations, w.ann);
    let failing = mismatch
        || !lengths.total_local(d, w.frames, w.in_body, w.ann, node)
        || !lengths.long_self(d, &w.bl, w.ann, node);
    Walked {
        expr: w.expr,
        ann: w.ann,
        frames: w.frames,
        in_body: w.in_body,
        bl: w.bl,
        path: w.path,
        parent: w.parent,
        index: w.index,
        failing,
        mismatch,
    }
}

/// The positions of the walk of the expression `expr` with the evidence `a`, in the definition `d`
/// with `frames` frames, in no body and with no binder: the root, and after each position the parts
/// that the expression and the evidence both have.
fn walk(lengths: Lengths, d: usize, frames: u128, expr: usize, a: AnnRef) -> Vec<Walked> {
    let program = lengths.program;
    let an = lengths.annotations;
    let mut nodes: Vec<Walked> = Vec::new();
    nodes.push(judged(
        lengths,
        d,
        Walked {
            expr,
            ann: a,
            frames,
            in_body: false,
            bl: Vec::new(),
            path: Vec::new(),
            parent: 0,
            index: 0,
            failing: false,
            mismatch: false,
        },
    ));
    let mut next = 0;
    while next < nodes.len() {
        let node = &program.exprs.nodes[nodes[next].expr];
        let parts = node_parts(node);
        let count = ann_parts_len(an, nodes[next].ann);
        let is_body = body_op(node).is_some();
        let mut i = 0;
        while i < parts.len() && i < count {
            let body = is_body && i == 1;
            let mut part_frames = nodes[next].frames;
            let mut part_in_body = nodes[next].in_body;
            if body {
                part_frames = sat_add(
                    ann_total(an, ann_part(an, nodes[next].ann, 0)) as u128,
                    nodes[next].frames,
                );
                part_in_body = true;
            }
            let child = Walked {
                expr: parts[i],
                ann: ann_part(an, nodes[next].ann, i),
                frames: part_frames,
                in_body: part_in_body,
                bl: binders_of_part(&nodes[next].bl, body),
                path: extended(&nodes[next].path, i),
                parent: next,
                index: i,
                failing: false,
                mismatch: false,
            };
            nodes.push(judged(lengths, d, child));
            i += 1;
        }
        next += 1;
    }
    nodes
}

/// The positions where `Long.FailsAt` holds: the local checks fail, and `Long` holds at every part.
/// A part is after its parent, so going from the last position to the first, a position is told
/// whether `Long` holds at its parts when it is reached.
fn failures(nodes: &[Walked]) -> Vec<usize> {
    let mut parts_hold: Vec<bool> = Vec::new();
    let mut j = 0;
    while j < nodes.len() {
        parts_hold.push(true);
        j += 1;
    }
    let mut out = Vec::new();
    let mut j = nodes.len();
    while j > 0 {
        j -= 1;
        if nodes[j].failing && parts_hold[j] {
            out.push(j);
        }
        if (nodes[j].failing || !parts_hold[j]) && j > 0 {
            parts_hold[nodes[j].parent] = false;
        }
    }
    out
}

/// The scope of the part `1` of a list operator whose operand has the least element type `E`
/// (`Typed.LeastElem`), and whose own scope is `scope`: one more binder, of the type `E`.
fn pushed(d: usize, scope: &Scope, e: &Elem) -> Scope {
    let mut binders = Vec::new();
    binders.push(Ty::Elem(clone_elem(e)));
    let mut k = 0;
    while k < scope.binders.len() {
        binders.push(clone_ty(&scope.binders[k]));
        k += 1;
    }
    Scope {
        definition: d,
        binders,
    }
}

/// The path of the position is a walk of `Program.NameStep` (`Program.NameBreaks`): the operand of
/// every list operator that the path enters the body of has a least element type
/// (`Typed.LeastElem`).
fn reachable(program: &Program, d: usize, nodes: &[Walked], j: usize) -> bool {
    let mut chain = Vec::new();
    let mut k = j;
    while k > 0 {
        chain.push(k);
        k = nodes[k].parent;
    }
    let mut scope = Scope {
        definition: d,
        binders: Vec::new(),
    };
    let mut ok = true;
    let mut c = chain.len();
    while ok && c > 0 {
        c -= 1;
        let n = chain[c];
        if let Some((operand, _)) = body_op(&program.exprs.nodes[nodes[nodes[n].parent].expr]) {
            if nodes[n].index == 1 {
                match list_element(least_type(program, &scope, operand)) {
                    Some(e) => {
                        scope = pushed(d, &scope, &e);
                    }
                    None => {
                        ok = false;
                    }
                }
            }
        }
    }
    ok
}

/// `Long.SecondaryAt` at the position `j`: the evidence has not the shape of the expression, or the
/// position is a `given` of a member that the definition `d` has not, where the frames times the
/// length are above the total, the evidence of the root fits the root expression (`fit`), and the
/// path is reached by the names. The typer of `reachable` runs only where `fit` holds.
fn secondary(lengths: Lengths, d: usize, nodes: &[Walked], j: usize, fit: bool) -> bool {
    if nodes[j].mismatch {
        true
    } else {
        match &lengths.program.exprs.nodes[nodes[j].expr] {
            Node::Given(l, _) => {
                member_ty(lengths.program, d, *l).is_none()
                    && sat_mul(
                        nodes[j].frames,
                        ann_length(lengths.annotations, nodes[j].ann) as u128,
                    ) > ann_total(lengths.annotations, nodes[j].ann) as u128
                    && fit
                    && reachable(lengths.program, d, nodes, j)
            }
            _ => false,
        }
    }
}

/// A path where the lengths fail, and whether it is secondary.
struct Found {
    path: Vec<usize>,
    secondary: bool,
}

/// The two paths are one.
fn same_path(a: &[usize], b: &[usize]) -> bool {
    let mut same = a.len() == b.len();
    let mut k = 0;
    while same && k < a.len() {
        same = a[k] == b[k];
        k += 1;
    }
    same
}

/// A path where the lengths fail is among those found, once; it is secondary if one of the roots
/// that it is a failure of says so (`Spot.Secondary` is existential over the roots of a spot).
fn record(found: &mut Vec<Found>, path: &[usize], secondary: bool) {
    let mut at = found.len();
    let mut k = 0;
    while at == found.len() && k < found.len() {
        if same_path(&found[k].path, path) {
            at = k;
        }
        k += 1;
    }
    if at == found.len() {
        found.push(Found {
            path: path.to_vec(),
            secondary,
        });
    } else if secondary {
        found[at].secondary = true;
    }
}

/// The failures of the lengths in the root expression `expr` of the definition `d`, with `frames`
/// frames and the evidence `a`, added to `found`.
fn root_failures(
    lengths: Lengths,
    d: usize,
    frames: u128,
    root: (usize, AnnRef),
    found: &mut Vec<Found>,
) {
    let nodes = walk(lengths, d, frames, root.0, root.1);
    let failing = failures(&nodes);
    let fit = fits(lengths.program, lengths.annotations, root.0, root.1);
    let mut k = 0;
    while k < failing.len() {
        let j = failing[k];
        let s = secondary(lengths, d, &nodes, j, fit);
        record(found, &nodes[j].path, s);
        k += 1;
    }
}

/// The failures of the lengths in the sizes of the units named `u` of the tables of the measure `m`
/// of the definition `d`.
fn size_failures(
    lengths: Lengths,
    frames: u128,
    spot: (usize, usize, usize),
    found: &mut Vec<Found>,
) {
    let (d, m, u) = spot;
    let program = lengths.program;
    let a = size_ann(lengths.annotations, d, m, u);
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        if program.definitions[d].tables[t].measure == m {
            let mut r = 0;
            while r < program.definitions[d].tables[t].rows.len() {
                if program.definitions[d].tables[t].rows[r].name == u {
                    let size = program.definitions[d].tables[t].rows[r].size;
                    root_failures(lengths, d, frames, (size, a), found);
                }
                r += 1;
            }
        }
        t += 1;
    }
}

/// The program has more expressions or more scopes than `LARGEST`.
fn is_crowded(expressions: u128, scopes: u128) -> bool {
    let mut crowded = false;
    if expressions > LARGEST as u128 {
        crowded = true;
    }
    if scopes > LARGEST as u128 {
        crowded = true;
    }
    crowded
}

/// Every cause of the kind `Lengths` that holds at the spot, with its secondary flag, appended to
/// `out`: at a member the paths where `Long.FailsAt` holds, unless the program has too many
/// occurrences, and `total` if `TotalOk` does not hold; at the size of a unit the paths where it
/// holds in the size of a row with the measure and the name, each once.
pub(super) fn lengths_reports(
    program: &Program,
    annotations: &Annotations,
    limits: &Limits,
    shared: &Shared,
    spot: Spot,
    out: Vec<Report>,
) -> Vec<Report> {
    let mut out = out;
    let lengths = Lengths {
        program,
        annotations,
        apps: &shared.facts.applications,
        rows: limits.rows,
    };
    let (expressions, scopes) = counts(program, &shared.occs);
    let crowded = is_crowded(expressions, scopes);
    let mut found: Vec<Found> = Vec::new();
    let mut total_fails = false;
    match spot {
        Spot::Member(d, label) => {
            if d < program.definitions.len() {
                if let Some(mi) = find_member(&program.definitions[d], label) {
                    if !crowded {
                        root_failures(
                            lengths,
                            d,
                            shared.frames[d],
                            (
                                program.definitions[d].members[mi].expr,
                                member_ann(annotations, d, label),
                            ),
                            &mut found,
                        );
                    }
                    total_fails = !lengths.total_ok(d, mi);
                }
            }
        }
        Spot::Size(d, m, u) => {
            if d < program.definitions.len() && !crowded {
                size_failures(lengths, shared.frames[d], (d, m, u), &mut found);
            }
        }
        _ => {}
    }
    let mut k = 0;
    while k < found.len() {
        out.push(Report {
            spot,
            rejection: Rejection::Lengths,
            reason: Reason::Length(found[k].path.to_vec()),
            secondary: found[k].secondary,
        });
        k += 1;
    }
    if total_fails {
        out.push(Report {
            spot,
            rejection: Rejection::Lengths,
            reason: Reason::Total,
            secondary: false,
        });
    }
    out
}
