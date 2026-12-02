//! Saturating arithmetic for the counts of `plan`, and the bound (`Program.bound`).
//!
//! The frames of a definition, a total and the bound are natural numbers in the Lean that no machine
//! word holds: the frames of a definition are a sum over the applications of the definitions that
//! apply it, to a depth of the number of definitions. Here a count is a `u128` that is at most `CAP`,
//! and `CAP` is above every number that a count is compared with: a length, a total, a rank, a limit
//! (a `usize`, less than `2^64`) and `longest`. `clamp(x) = min(x, CAP)` commutes with sums and
//! products of naturals (`clamp(clamp a + clamp b) = clamp(a + b)`, and the same for the product), so
//! a count computed with `sat_add` and `sat_mul` is `clamp` of the number of the Lean; and for a
//! `v < CAP`, `clamp(x) <= v` exactly when `x <= v`, and `clamp(x) == v` exactly when `x == v`. Every
//! comparison of a count in `plan` is with such a `v`, so every decision is that of the Lean.

use crate::ir::annotations::Annotations;
use crate::ir::program::{Node, Program};
use crate::plan::occurrences::{body_op, node_parts, roots_of, Occurrence};
use crate::plan::reports::Limits;
use crate::plan::{ann_length, ann_part, ann_parts_len, ann_total, AnnRef};

/// The greatest count: `2^100`, above every `usize`.
pub const CAP: u128 = 1 << 100;

/// The most an expression, a definition, a measure, a member, a unit or an operand may be in number
/// (`largest`).
pub const LARGEST: usize = 1048576;

/// The most a length or a bound may be (`longest`).
pub const LONGEST: usize = 1073741823;

/// The most pairs of rows that the `index` expressions of a program may find in conflict
/// (`indexLimit`): `2^40`.
pub const INDEX_LIMIT: u128 = 1099511627776;

/// `min(a + b, CAP)` for `a, b <= CAP`.
pub fn sat_add(a: u128, b: u128) -> u128 {
    if a > CAP - b {
        CAP
    } else {
        a + b
    }
}

/// `min(a * b, CAP)` for `a, b <= CAP`.
pub fn sat_mul(a: u128, b: u128) -> u128 {
    if a == 0 || b == 0 {
        0
    } else if a > CAP / b {
        CAP
    } else {
        a * b
    }
}

/// `Program.bound` (saturated): the sum over the definitions of the frames of the scope of every
/// occurrence (the frames of the definition outside a list operator's body, the total of the operand
/// inside one), and of the frames of the definition times its unit rows. `occs[p]` are the
/// occurrences of the definition `p` with no frames, `frames` those of `frames_of_all`.
pub fn program_bound(program: &Program, occs: &[Vec<Occurrence>], frames: &[u128]) -> u128 {
    let mut sum: u128 = 0;
    let mut p = 0;
    while p < program.definitions.len() {
        let mut i = 0;
        while i < occs[p].len() {
            let here = if occs[p][i].in_body {
                occs[p][i].frames as u128
            } else {
                frames[p]
            };
            sum = sat_add(sum, here);
            i += 1;
        }
        sum = sat_add(sum, sat_mul(frames[p], row_count(program, p) as u128));
        p += 1;
    }
    sum
}

/// `Ann.Within n a`: every part of the annotation has a length at most `n`.
pub(super) fn within(annotations: &Annotations, n: usize, a: AnnRef) -> bool {
    let mut stack = Vec::new();
    stack.push(a);
    let mut next = 0;
    while next < stack.len() {
        let x = stack[next];
        next += 1;
        if ann_length(annotations, x) > n {
            return false;
        }
        let mut i = 0;
        while i < ann_parts_len(annotations, x) {
            stack.push(ann_part(annotations, x, i));
            i += 1;
        }
    }
    true
}

/// `Expr.operandCount`: the branches of a `choose`, the parts of any other expression.
pub(super) fn operand_count(node: &Node) -> usize {
    match node {
        Node::Choose(_, bs, _) => bs.len(),
        _ => node_parts(node).len(),
    }
}

/// The occurrences of a definition have at most `LARGEST` operands each.
fn operands_small(program: &Program, occs: &[Occurrence]) -> bool {
    let mut i = 0;
    while i < occs.len() {
        if operand_count(&program.exprs.nodes[occs[i].expr]) > LARGEST {
            return false;
        }
        i += 1;
    }
    true
}

/// The tables of a definition have at most `LARGEST` units each.
fn tables_small(program: &Program, d: usize) -> bool {
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        if program.definitions[d].tables[t].rows.len() > LARGEST {
            return false;
        }
        t += 1;
    }
    true
}

/// Every annotation of the roots of a definition has a length at most `LONGEST`.
fn roots_short(program: &Program, annotations: &Annotations, d: usize) -> bool {
    let roots = roots_of(program, annotations, d);
    let mut r = 0;
    while r < roots.len() {
        if !within(annotations, LONGEST, roots[r].ann) {
            return false;
        }
        r += 1;
    }
    true
}

/// The number of occurrences of the definitions, and of those of a list operator with a body,
/// saturated at `CAP` (above `LARGEST`).
pub(super) fn counts(program: &Program, occs: &[Vec<Occurrence>]) -> (u128, u128) {
    let mut expressions: u128 = 0;
    let mut scopes: u128 = 0;
    let mut d = 0;
    while d < program.definitions.len() {
        expressions = sat_add(expressions, occs[d].len() as u128);
        scopes = sat_add(scopes, bodies(program, &occs[d]) as u128);
        d += 1;
    }
    (expressions, scopes)
}

/// The number of occurrences of a list operator with a body.
fn bodies(program: &Program, occs: &[Occurrence]) -> usize {
    let mut n = 0;
    let mut i = 0;
    while i < occs.len() {
        if body_op(&program.exprs.nodes[occs[i].expr]).is_some() {
            n += 1;
        }
        i += 1;
    }
    n
}

/// The definition `d` is too large: too many members, or a table, an expression or an annotation.
fn definition_too_large(
    program: &Program,
    annotations: &Annotations,
    occs: &[Occurrence],
    d: usize,
) -> bool {
    program.definitions[d].members.len() > LARGEST
        || !tables_small(program, d)
        || !operands_small(program, occs)
        || !roots_short(program, annotations, d)
}

/// What an occurrence gives to `Program.indexPairs`: for an `index` with one annotation part, the
/// length times the total of the part; else nothing.
fn index_pairs_of(program: &Program, annotations: &Annotations, o: &Occurrence) -> u128 {
    match &program.exprs.nodes[o.expr] {
        Node::Index(_) => {
            if ann_parts_len(annotations, o.ann) == 1 {
                let ax = ann_part(annotations, o.ann, 0);
                sat_mul(
                    ann_length(annotations, ax) as u128,
                    ann_total(annotations, ax) as u128,
                )
            } else {
                0
            }
        }
        _ => 0,
    }
}

/// `Program.indexPairs` (saturated): the sum over the occurrences of the definitions.
pub(super) fn index_pairs(
    program: &Program,
    annotations: &Annotations,
    occs: &[Vec<Occurrence>],
) -> u128 {
    let mut sum: u128 = 0;
    let mut d = 0;
    while d < program.definitions.len() {
        let mut i = 0;
        while i < occs[d].len() {
            sum = sat_add(sum, index_pairs_of(program, annotations, &occs[d][i]));
            i += 1;
        }
        d += 1;
    }
    sum
}

/// `TooLarge P A` (`Static.lean`): more than `largest` definitions, measures, expressions,
/// scopes, members of a definition, units of a table or operands of an expression, or an
/// annotation with a length above `longest`, or more index pairs than `INDEX_LIMIT`. `occs[d]` are the occurrences of the definition `d`
/// with no frames.
pub fn too_large(program: &Program, annotations: &Annotations, occs: &[Vec<Occurrence>]) -> bool {
    if program.definitions.len() > LARGEST || program.measures.len() > LARGEST {
        return true;
    }
    let (expressions, scopes) = counts(program, occs);
    if expressions > LARGEST as u128 || scopes > LARGEST as u128 {
        return true;
    }
    let mut d = 0;
    while d < program.definitions.len() {
        if definition_too_large(program, annotations, &occs[d], d) {
            return true;
        }
        d += 1;
    }
    index_pairs(program, annotations, occs) > INDEX_LIMIT
}

/// The bound is within the limits (`Spot.Holds .steps .program`): at most the steps and at most
/// `longest`. `bound` is `Program.bound`, saturated.
pub fn steps_hold(bound: u128, limits: &Limits) -> bool {
    bound <= limits.steps as u128 && bound <= LONGEST as u128
}

/// The tables' rows of a definition (`(D.tables.map fun t => t.rows.length).sum`).
pub fn row_count(program: &Program, d: usize) -> usize {
    let mut n = 0;
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        n += program.definitions[d].tables[t].rows.len();
        t += 1;
    }
    n
}
