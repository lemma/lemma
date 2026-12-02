//! The reasons of the kind `Size` (`Reports.lean`: `Spot.Fails .size .program`, which is
//! `Program.TooLargeFails`; no reason of the kind is secondary), at the spot of the program.
//!
//! The reasons that are of the whole program or of a definition or a table are counted. The reasons
//! `tooManyOperands` and `lengthTooLong` carry the path of a sub-expression of a root of a definition,
//! and are not reported of a program with too many occurrences (`Reason.InExpression`). A path is
//! listed by a walk of the sub-expressions with a queue, so a sub-expression of the table that occurs
//! at several paths gives a report for each. A root is the expression of a member, or the size of a
//! unit (`Definition.RootAt`); two members of one label, or two units of one measure and name, are
//! one root, so a path of that root is reported once, at the first of them that has it.

use crate::ir::annotations::Annotations;
use crate::ir::program::Program;
use crate::plan::bound::{
    counts, index_pairs, operand_count, within, INDEX_LIMIT, LARGEST, LONGEST,
};
use crate::plan::occurrences::node_parts;
use crate::plan::reports::{Reason, Rejection, Report, Root, Spot};
use crate::plan::{ann_length, ann_part, ann_parts_len, member_ann, size_ann, AnnRef, Shared};

/// A root of a definition, with the expression and the evidence of one that is it
/// (`Definition.RootAt`).
#[derive(Clone, Copy)]
struct Candidate {
    key: Root,
    expr: usize,
    ann: AnnRef,
}

/// A node of the walk: the expression, its evidence and its path from the root.
struct Visit {
    expr: usize,
    ann: AnnRef,
    path: Vec<usize>,
}

/// The reports of `out` and one of the kind `Size` with this reason.
fn size_report(out: Vec<Report>, reason: Reason) -> Vec<Report> {
    let mut out = out;
    out.push(Report {
        spot: Spot::Program,
        rejection: Rejection::Size,
        reason,
        secondary: false,
    });
    out
}

/// Every cause of the kind `Size` that holds at the spot, appended to `out`: there are causes at the
/// spot of the program only.
pub(super) fn size_reports(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: Spot,
    out: Vec<Report>,
) -> Vec<Report> {
    match spot {
        Spot::Program => program_reports(program, annotations, shared, out),
        _ => out,
    }
}

/// Whether the program has no more than `LARGEST` occurrences of expressions and scopes, so that the
/// paths of its expressions are listed.
fn few_occurrences(expressions: u128, scopes: u128) -> bool {
    expressions <= LARGEST as u128 && scopes <= LARGEST as u128
}

/// The reasons of the program: its numbers of definitions, measures and occurrences, those of each
/// definition, and the pairs of rows that its `index` expressions can find in conflict.
fn program_reports(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    out: Vec<Report>,
) -> Vec<Report> {
    let mut out = out;
    if program.definitions.len() > LARGEST {
        out = size_report(out, Reason::TooManyDefinitions);
    }
    if program.measures.len() > LARGEST {
        out = size_report(out, Reason::TooManyMeasures);
    }
    let (expressions, scopes) = counts(program, &shared.occs);
    let many_expressions = expressions > LARGEST as u128;
    let many_scopes = scopes > LARGEST as u128;
    if many_expressions {
        out = size_report(out, Reason::TooManyOccurrences);
    }
    if many_scopes {
        out = size_report(out, Reason::TooManyBodyOccurrences);
    }
    let paths = few_occurrences(expressions, scopes);
    let mut d = 0;
    while d < program.definitions.len() {
        out = definition_reports(program, annotations, d, paths, out);
        d += 1;
    }
    if index_pairs(program, annotations, &shared.occs) > INDEX_LIMIT {
        out = size_report(out, Reason::TooManyIndexPairs);
    }
    out
}

/// The reasons of the definition `d`: its members, the units of its tables, and when `paths` the
/// operands and the lengths of the roots.
fn definition_reports(
    program: &Program,
    annotations: &Annotations,
    d: usize,
    paths: bool,
    out: Vec<Report>,
) -> Vec<Report> {
    let mut out = out;
    if program.definitions[d].members.len() > LARGEST {
        out = size_report(out, Reason::TooManyMembers(d));
    }
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        if program.definitions[d].tables[t].rows.len() > LARGEST {
            out = size_report(out, Reason::TooManyRows(d, t));
        }
        t += 1;
    }
    if paths {
        let candidates = root_candidates(program, annotations, d);
        let mut j = 0;
        while j < candidates.len() {
            out = candidate_reports(program, annotations, d, &candidates, j, false, out);
            out = candidate_reports(program, annotations, d, &candidates, j, true, out);
            j += 1;
        }
    }
    out
}

/// The roots of the definition `d`: the expression of each member, then the size of each unit of
/// each table, each with its key.
fn root_candidates(program: &Program, annotations: &Annotations, d: usize) -> Vec<Candidate> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < program.definitions[d].members.len() {
        let label = program.definitions[d].members[i].label;
        out.push(Candidate {
            key: Root::Member(label),
            expr: program.definitions[d].members[i].expr,
            ann: member_ann(annotations, d, label),
        });
        i += 1;
    }
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        let measure = program.definitions[d].tables[t].measure;
        let mut r = 0;
        while r < program.definitions[d].tables[t].rows.len() {
            let name = program.definitions[d].tables[t].rows[r].name;
            out.push(Candidate {
                key: Root::Size(measure, name),
                expr: program.definitions[d].tables[t].rows[r].size,
                ann: size_ann(annotations, d, measure, name),
            });
            r += 1;
        }
        t += 1;
    }
    out
}

/// Whether two keys are one root.
fn same_root(a: Root, b: Root) -> bool {
    match a {
        Root::Member(x) => match b {
            Root::Member(y) => x == y,
            Root::Size(_, _) => false,
        },
        Root::Size(m, u) => match b {
            Root::Member(_) => false,
            Root::Size(n, v) => m == n && u == v,
        },
    }
}

/// The number of parts of a node that a step of the walk goes to: of the evidence only when
/// `ann_only` (`Ann.Step`), else of the expression and the evidence (`Expr.AnnStep`).
fn kid_count(
    program: &Program,
    annotations: &Annotations,
    ann_only: bool,
    expr: usize,
    ann: AnnRef,
) -> usize {
    let count = ann_parts_len(annotations, ann);
    if ann_only {
        count
    } else {
        let n = node_parts(&program.exprs.nodes[expr]).len();
        if n < count {
            n
        } else {
            count
        }
    }
}

/// The part `i` of a node of the walk, for an `i` below `kid_count`.
fn kid(
    program: &Program,
    annotations: &Annotations,
    ann_only: bool,
    expr: usize,
    ann: AnnRef,
    i: usize,
) -> (usize, AnnRef) {
    let a = ann_part(annotations, ann, i);
    if ann_only {
        (expr, a)
    } else {
        (node_parts(&program.exprs.nodes[expr])[i], a)
    }
}

/// Whether every part of the evidence has every length at most `LONGEST`.
fn parts_within(annotations: &Annotations, ann: AnnRef) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < ann_parts_len(annotations, ann) {
        if !within(annotations, LONGEST, ann_part(annotations, ann, i)) {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Whether the node is a reason: it has more than `LARGEST` operands, or, when `ann_only`, its
/// length is above `LONGEST` and every part of it has every length at most `LONGEST` (the innermost
/// place where `Ann.Within` fails).
fn node_hit(
    program: &Program,
    annotations: &Annotations,
    ann_only: bool,
    expr: usize,
    ann: AnnRef,
) -> bool {
    if ann_only {
        ann_length(annotations, ann) > LONGEST && parts_within(annotations, ann)
    } else {
        operand_count(&program.exprs.nodes[expr]) > LARGEST
    }
}

/// Whether the path leads from the root to a node that is a reason.
fn path_hit(
    program: &Program,
    annotations: &Annotations,
    ann_only: bool,
    root: (usize, AnnRef),
    path: &[usize],
) -> bool {
    let mut expr = root.0;
    let mut ann = root.1;
    let mut ok = true;
    let mut j = 0;
    while j < path.len() && ok {
        let i = path[j];
        if i < kid_count(program, annotations, ann_only, expr, ann) {
            let (e, a) = kid(program, annotations, ann_only, expr, ann, i);
            expr = e;
            ann = a;
        } else {
            ok = false;
        }
        j += 1;
    }
    ok && node_hit(program, annotations, ann_only, expr, ann)
}

/// The nodes of the walk from a root, each with its path, a part after its parent.
fn walk(
    program: &Program,
    annotations: &Annotations,
    ann_only: bool,
    root: (usize, AnnRef),
) -> Vec<Visit> {
    let mut queue = Vec::new();
    queue.push(Visit {
        expr: root.0,
        ann: root.1,
        path: Vec::new(),
    });
    let mut next = 0;
    while next < queue.len() {
        let expr = queue[next].expr;
        let ann = queue[next].ann;
        let n = kid_count(program, annotations, ann_only, expr, ann);
        let mut i = 0;
        while i < n {
            let (e, a) = kid(program, annotations, ann_only, expr, ann, i);
            let mut path = Vec::new();
            path.extend_from_slice(&queue[next].path);
            path.push(i);
            queue.push(Visit {
                expr: e,
                ann: a,
                path,
            });
            i += 1;
        }
        next += 1;
    }
    queue
}

/// Whether a root before the candidate `j` is its root and has the path as a reason.
fn earlier_hit(
    program: &Program,
    annotations: &Annotations,
    ann_only: bool,
    candidates: &[Candidate],
    j: usize,
    path: &[usize],
) -> bool {
    let mut found = false;
    let mut k = 0;
    while k < j {
        if same_root(candidates[k].key, candidates[j].key)
            && path_hit(
                program,
                annotations,
                ann_only,
                (candidates[k].expr, candidates[k].ann),
                path,
            )
        {
            found = true;
        }
        k += 1;
    }
    found
}

/// The report of the path of the root of the candidate: operands, or lengths when `ann_only`.
fn path_report(
    d: usize,
    key: Root,
    ann_only: bool,
    path: &[usize],
    out: Vec<Report>,
) -> Vec<Report> {
    let mut copy = Vec::new();
    copy.extend_from_slice(path);
    if ann_only {
        size_report(out, Reason::LengthTooLong(d, key, copy))
    } else {
        size_report(out, Reason::TooManyOperands(d, key, copy))
    }
}

/// The reports of the paths of the candidate `j` that are reasons, of the operands or of the
/// lengths, and are not those of an earlier candidate of the same root.
fn candidate_reports(
    program: &Program,
    annotations: &Annotations,
    d: usize,
    candidates: &[Candidate],
    j: usize,
    ann_only: bool,
    out: Vec<Report>,
) -> Vec<Report> {
    let mut out = out;
    let visits = walk(
        program,
        annotations,
        ann_only,
        (candidates[j].expr, candidates[j].ann),
    );
    let mut v = 0;
    while v < visits.len() {
        if node_hit(
            program,
            annotations,
            ann_only,
            visits[v].expr,
            visits[v].ann,
        ) && !earlier_hit(
            program,
            annotations,
            ann_only,
            candidates,
            j,
            &visits[v].path,
        ) {
            out = path_report(d, candidates[j].key, ann_only, &visits[v].path, out);
        }
        v += 1;
    }
    out
}
