//! The lengths and totals (`Lengths.lean`, `Static.lean`): `Long`, `Expr.TotalLocal`,
//! `Expr.LongSelf`, `Program.TotalOk`, `Program.argTotal`, `Program.frames`, `Program.framesOf`.
//!
//! Frames, totals and sums are `u128` counts saturated at `CAP` (`bound.rs`): every comparison here
//! is of a count with a `usize`, so it is the comparison of the Lean.

use crate::ir::annotations::Annotations;
use crate::ir::program::{Argument, Node, Program};
use crate::ir::syntax::{Elem, Ty};
use crate::plan::bound::{sat_add, sat_mul};
use crate::plan::measures::member_ty;
use crate::plan::occurrences::{body_op, node_parts, Application, Occurrence};
use crate::plan::{ann_length, ann_part, ann_parts_len, ann_total, member_ann, AnnRef};

/// `Ty.IsSeq`: a list or a table with keys.
pub fn is_seq(t: &Ty) -> bool {
    matches!(t, Ty::List(_) | Ty::Keyed(_, _))
}

/// `Elem.NoInstance`.
fn no_instance(e: &Elem) -> bool {
    !matches!(e, Elem::Inst(_) | Elem::Row(_))
}

/// `Ty.Suppliable`: what a request can supply: a type with no instance type, or a list of
/// instances of one definition.
pub fn suppliable(t: &Ty) -> bool {
    match t {
        Ty::Elem(e) => no_instance(e),
        Ty::List(e) => match e {
            Elem::Inst(s) => s.len() == 1,
            Elem::Row(_) => true,
            _ => true,
        },
        Ty::Keyed(_, _) => false,
    }
}

/// `Program.frames` at the fuel of `Program.framesOf` (the number of definitions and one), for
/// every definition: the root has one frame; every application of the definition adds the frames of
/// its scope (those of the definition it occurs in, and inside a list operator's body the totals of
/// the operands of the bodies that hold it); a request counts twice `rows` when `request_rows` says
/// so.
/// `occs[p]` are the occurrences of the definition `p` with no frames.
pub fn frames_of_all(
    program: &Program,
    occs: &[Vec<Occurrence>],
    request_rows: &[bool],
    rows: usize,
) -> Vec<u128> {
    let n = program.definitions.len();
    let mut frames: Vec<u128> = Vec::new();
    let mut d = 0;
    while d < n {
        frames.push(0);
        d += 1;
    }
    let mut fuel = 0;
    while fuel < n + 1 {
        let mut next: Vec<u128> = Vec::new();
        let mut d = 0;
        while d < n {
            let mut count: u128 = 0;
            if d == program.root {
                count = 1;
            }
            if request_rows[d] {
                count = sat_add(count, 2 * rows as u128);
            }
            next.push(count);
            d += 1;
        }
        let mut p = 0;
        while p < n {
            let mut i = 0;
            while i < occs[p].len() {
                if let Some(f) = applied(program, occs[p][i].expr) {
                    if f < n {
                        let here = sat_add(occs[p][i].frames, frames[p]);
                        next[f] = sat_add(next[f], here);
                    }
                }
                i += 1;
            }
            p += 1;
        }
        // Every round applies the same function to the saturated frame counts.
        // Once it fixes the vector, every remaining round has the same result.
        if crate::plan::room::same_counts(&frames, &next) {
            return frames;
        }
        frames = next;
        fuel += 1;
    }
    frames
}

/// `a + b + ... <= total` for counts.
/// A count is within a total.
fn within(sum: u128, total: usize) -> bool {
    sum <= total as u128
}

/// The totals of the parts of the evidence `a` that the arguments `args` bind to the label `l`.
fn bound_totals(an: &Annotations, a: AnnRef, args: &[Argument], l: usize) -> u128 {
    let count = ann_parts_len(an, a);
    let mut sum: u128 = 0;
    let mut j = 0;
    while j < args.len() && j < count {
        if args[j].label == l {
            sum = sat_add(sum, ann_total(an, ann_part(an, a, j)) as u128);
        }
        j += 1;
    }
    sum
}

/// The definition that an expression applies, if it is an application.
fn applied(program: &Program, expr: usize) -> Option<usize> {
    match &program.exprs.nodes[expr] {
        Node::Apply(f, _, _) => Some(*f),
        _ => None,
    }
}

/// The sum of the totals of the parts at even positions.
fn even_totals(an: &Annotations, a: AnnRef) -> u128 {
    let mut sum: u128 = 0;
    let mut i = 0;
    while i < ann_parts_len(an, a) {
        if i % 2 == 0 {
            sum = sat_add(sum, ann_total(an, ann_part(an, a, i)) as u128);
        }
        i += 1;
    }
    sum
}
/// The length of the fallback of a `given` is within the length of the annotation.
fn fallback_within(an: &Annotations, a: AnnRef, none: bool, count: usize, length: usize) -> bool {
    if none || count == 0 {
        true
    } else {
        ann_length(an, ann_part(an, a, 0)) <= length
    }
}

/// A list that a request can supply is at most as long as the annotation says.
fn supplied_within(t: &Ty, rows: usize, length: usize) -> bool {
    if suppliable(t) {
        rows <= length
    } else {
        true
    }
}

/// Whether the parts at even positions have a length at most `length`.
fn even_lengths_within(an: &Annotations, a: AnnRef, length: usize) -> bool {
    let mut i = 0;
    while i < ann_parts_len(an, a) {
        if i % 2 == 0 && ann_length(an, ann_part(an, a, i)) > length {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether the member `l` of every definition of `s` has a length at most `length`.
fn members_within(an: &Annotations, s: &[usize], l: usize, length: usize) -> bool {
    let mut i = 0;
    while i < s.len() {
        if ann_length(an, member_ann(an, s[i], l)) > length {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether the parts of the evidence `a` of an application of `f` with the arguments `args` have a
/// length at most the length of the member they bind.
fn arguments_within(an: &Annotations, a: AnnRef, f: usize, args: &[Argument]) -> bool {
    let count = ann_parts_len(an, a);
    let mut i = 0;
    while i < args.len() && i < count {
        let part = ann_part(an, a, i);
        if ann_length(an, part) > ann_length(an, member_ann(an, f, args[i].label)) {
            return false;
        }
        i += 1;
    }
    true
}

/// The list `bl` with a binder of length 0 before it, if `body`, and `bl` itself otherwise.
pub(super) fn binders_of_part(bl: &[usize], body: bool) -> Vec<usize> {
    let mut out = Vec::new();
    if body {
        out.push(0);
    }
    let mut k = 0;
    while k < bl.len() {
        out.push(bl[k]);
        k += 1;
    }
    out
}

/// What the length checks read: the program, its evidence, its applications (`Program.applications`)
/// and `N`, the most rows and elements of a request.
#[derive(Clone, Copy)]
pub struct Lengths<'a> {
    pub program: &'a Program,
    pub annotations: &'a Annotations,
    pub apps: &'a [Application],
    pub rows: usize,
}

/// An expression with its evidence, to be checked in `Long`.
struct Item {
    expr: usize,
    ann: AnnRef,
    frames: u128,
    in_body: bool,
    bl: Vec<usize>,
}

impl Lengths<'_> {
    /// `Program.argTotal`: the totals of the arguments that bind the member `l` of the definition
    /// `d` in the applications of `d`.
    pub fn arg_total(self, d: usize, l: usize) -> u128 {
        let mut sum: u128 = 0;
        let mut i = 0;
        while i < self.apps.len() {
            if self.apps[i].applied == d {
                sum = sat_add(sum, self.bound_totals(i, l));
            }
            i += 1;
        }
        sum
    }

    /// The totals of the parts of the evidence of the application `i` that its arguments bind to
    /// the label `l`.
    fn bound_totals(self, i: usize, l: usize) -> u128 {
        match &self.program.exprs.nodes[self.apps[i].expr] {
            Node::Apply(_, _, args) => bound_totals(self.annotations, self.apps[i].ann, args, l),
            _ => panic!("BUG: an application is not an application node"),
        }
    }

    /// The total that a `given` of a list type must have, in the definition `d`, with the totals
    /// of its fallback `fb` (the annotation `a` of the `given`): `argTotal`, the fallback's total,
    /// and `N` when a request can supply it.
    fn given_total(self, d: usize, l: usize, has_fallback: bool, t: &Ty, a: AnnRef) -> u128 {
        let mut sum = self.arg_total(d, l);
        if has_fallback && ann_parts_len(self.annotations, a) >= 1 {
            let fallback = ann_part(self.annotations, a, 0);
            sum = sat_add(sum, ann_total(self.annotations, fallback) as u128);
        }
        if suppliable(t) {
            sum = sat_add(sum, self.rows as u128);
        }
        sum
    }

    /// `Expr.TotalLocal`: at least the frames of the scope times the length, or what the form
    /// gives. `in_body` is whether a list operator's body holds the expression.
    pub(super) fn total_local(
        self,
        d: usize,
        frames: u128,
        in_body: bool,
        a: AnnRef,
        node: &Node,
    ) -> bool {
        let an = self.annotations;
        let total = ann_total(an, a);
        let count = ann_parts_len(an, a);
        if within(sat_mul(frames, ann_length(an, a) as u128), total) {
            return true;
        }
        match node {
            Node::Append(_, _) => {
                count != 2
                    || within(
                        sat_add(
                            ann_total(an, ann_part(an, a, 0)) as u128,
                            ann_total(an, ann_part(an, a, 1)) as u128,
                        ),
                        total,
                    )
            }
            Node::Map(_, _) | Node::Filter(_, _) | Node::Sort(_, _, _) | Node::Top(_, _) => {
                count != 2 || ann_total(an, ann_part(an, a, 0)) <= total
            }
            Node::Index(_) => count != 1 || ann_total(an, ann_part(an, a, 0)) <= total,
            Node::Choose(_, _, _) => within(even_totals(an, a), total),
            Node::Name(l) => !in_body && ann_total(an, member_ann(an, d, *l)) <= total,
            Node::Given(l, fb) => match member_ty(self.program, d, *l) {
                Some(t) => is_seq(t) && within(self.given_total(d, *l, fb.is_some(), t, a), total),
                None => false,
            },
            _ => false,
        }
    }

    /// `Expr.LongSelf`: the lengths by what the expression is. `bl` has the lengths of the binders.
    pub(super) fn long_self(self, d: usize, bl: &[usize], a: AnnRef, node: &Node) -> bool {
        let an = self.annotations;
        let length = ann_length(an, a);
        let count = ann_parts_len(an, a);
        match node {
            Node::List(es, _) => es.len() <= length,
            Node::Append(_, _) => {
                count != 2
                    || sat_add(
                        ann_length(an, ann_part(an, a, 0)) as u128,
                        ann_length(an, ann_part(an, a, 1)) as u128,
                    ) <= length as u128
            }
            Node::Map(_, _) | Node::Filter(_, _) | Node::Sort(_, _, _) | Node::Top(_, _) => {
                count != 2 || ann_length(an, ann_part(an, a, 0)) <= length
            }
            Node::Index(_) => count != 1 || ann_length(an, ann_part(an, a, 0)) <= length,
            Node::Choose(_, _, _) => even_lengths_within(an, a, length),
            Node::Name(l) => ann_length(an, member_ann(an, d, *l)) <= length,
            Node::Project(_, l, s, _) => members_within(an, s, *l, length),
            Node::Binder(k) => *k >= bl.len() || bl[*k] <= length,
            Node::Apply(f, _, args) => arguments_within(an, a, *f, args),
            Node::Given(l, fb) => match member_ty(self.program, d, *l) {
                Some(t) => {
                    if !is_seq(t) {
                        return true;
                    }
                    let fallback = fallback_within(an, a, fb.is_none(), count, length);
                    fallback && supplied_within(t, self.rows, length)
                }
                None => true,
            },
            _ => true,
        }
    }

    /// `Long P A N d F b bl e a` at the root of a member or of a size, with `frames` frames, in no
    /// body and with no binder: the evidence has the lengths and the totals of every expression
    /// right.
    pub fn long(self, d: usize, frames: u128, expr: usize, a: AnnRef) -> bool {
        let an = self.annotations;
        let mut stack = Vec::new();
        stack.push(Item {
            expr,
            ann: a,
            frames,
            in_body: false,
            bl: Vec::new(),
        });
        let mut next = 0;
        while next < stack.len() {
            let item = Item {
                expr: stack[next].expr,
                ann: stack[next].ann,
                frames: stack[next].frames,
                in_body: stack[next].in_body,
                bl: binders_of_part(&stack[next].bl, false),
            };
            next += 1;
            let node = &self.program.exprs.nodes[item.expr];
            let parts = node_parts(node);
            if parts.len() != ann_parts_len(an, item.ann) {
                return false;
            }
            if !self.total_local(d, item.frames, item.in_body, item.ann, node) {
                return false;
            }
            if !self.long_self(d, &item.bl, item.ann, node) {
                return false;
            }
            let is_body = body_op(node).is_some();
            let mut i = 0;
            while i < parts.len() {
                let part = ann_part(an, item.ann, i);
                let body = is_body && i == 1;
                let bl = binders_of_part(&item.bl, body);
                let mut frames = item.frames;
                let mut in_body = item.in_body;
                if body {
                    frames = sat_add(
                        ann_total(an, ann_part(an, item.ann, 0)) as u128,
                        item.frames,
                    );
                    in_body = true;
                }
                stack.push(Item {
                    expr: parts[i],
                    ann: part,
                    frames,
                    in_body,
                    bl,
                });
                i += 1;
            }
        }
        true
    }

    /// `Program.TotalOk` for the member at an index of the definition `d`: the total of a member with
    /// a `given` of a list type holds the totals of its fallback, of the arguments that bind it, and
    /// `N` when a request can supply it.
    pub fn total_ok(self, d: usize, member: usize) -> bool {
        let m = &self.program.definitions[d].members[member];
        match &self.program.exprs.nodes[m.expr] {
            Node::Given(l, fb) if *l == m.label => match member_ty(self.program, d, m.label) {
                Some(t) => {
                    if !is_seq(t) {
                        return true;
                    }
                    let a = member_ann(self.annotations, d, m.label);
                    within(
                        self.given_total(d, m.label, fb.is_some(), t, a),
                        ann_total(self.annotations, a),
                    )
                }
                None => true,
            },
            _ => true,
        }
    }
}
