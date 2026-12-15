//! The reasons of the kind scope (`Reports.lean`: `Spot.Fails` for `Rejection.scope`,
//! `Program.ScopeFails`). They are never secondary. `scope_failures` is called at a spot where the
//! premise of the scope does not hold, and appends every reason that holds there, each once.
//!
//! A path lists the indices of the parts from the root expression (`Expr.parts`; the operand of a
//! list operator is part 0, its body part 1). The expressions of the table are hash-consed, so an
//! expression that occurs at several paths gives a position for each. The positions are found by a
//! walk with a queue (no recursion): the walk of the evidence (`Expr.AnnStep`) takes the parts that
//! the expression and the evidence both have. The walk of the names (`Program.NameStep`) takes
//! every part, but the body of a list operator whose operand has no least element type; where the
//! evidence of the spot fits, it is a walk of the same positions, and `scope_at` gives its scope.

use crate::ir::annotations::Annotations;
use crate::ir::program::{Node, Program};
use crate::ir::syntax::Ty;
use crate::plan::bound::{counts, LARGEST};
use crate::plan::measures::find_member;
use crate::plan::occurrences::{body_op, children, node_parts, Occurrence};
use crate::plan::ranking::list_element;
use crate::plan::reports::{Reason, Rejection, Report, Spot};
use crate::plan::scope::{
    arguments_given, closed_below, copy_scope, fits, labels_distinct, name_ok, push_scope,
};
use crate::plan::typing::{least_type, Scope};
use crate::plan::{ann_parts_len, member_ann, size_ann, AnnRef, Shared};

/// A position of the walk of the evidence: the expression, its evidence, whether it is in the body
/// of a list operator, and its path.
struct AnnPos {
    expr: usize,
    ann: AnnRef,
    in_body: bool,
    path: Vec<usize>,
}

/// The path with one index more.
fn extended(path: &[usize], k: usize) -> Vec<usize> {
    let mut out = path.to_vec();
    out.push(k);
    out
}

/// Whether two paths are equal.
fn same_path(p: &[usize], q: &[usize]) -> bool {
    if p.len() != q.len() {
        return false;
    }
    let mut i = 0;
    while i < p.len() {
        if p[i] != q[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether two reasons are the same: the same constructor of the scope with a path, and the same
/// path.
fn same_reason(a: &Reason, b: &Reason) -> bool {
    match a {
        Reason::AnnotationShape(p) => match b {
            Reason::AnnotationShape(q) => same_path(p, q),
            _ => false,
        },
        Reason::UnresolvedName(p) => match b {
            Reason::UnresolvedName(q) => same_path(p, q),
            _ => false,
        },
        Reason::UnknownDefinition(p) => match b {
            Reason::UnknownDefinition(q) => same_path(p, q),
            _ => false,
        },
        Reason::DuplicateArgument(p) => match b {
            Reason::DuplicateArgument(q) => same_path(p, q),
            _ => false,
        },
        Reason::ArgumentNotGiven(p) => match b {
            Reason::ArgumentNotGiven(q) => same_path(p, q),
            _ => false,
        },
        Reason::ApplicationOpen(p) => match b {
            Reason::ApplicationOpen(q) => same_path(p, q),
            _ => false,
        },
        _ => panic!("BUG: a reason of the scope with a path is expected"),
    }
}

/// Whether a report from `start` on has the reason.
fn present(out: &[Report], start: usize, reason: &Reason) -> bool {
    let mut i = start;
    while i < out.len() {
        if same_reason(&out[i].reason, reason) {
            return true;
        }
        i += 1;
    }
    false
}

/// The report of the reason where `holds`, unless the reports from `start` on have it.
fn add(mut out: Vec<Report>, at: (Spot, usize), holds: bool, reason: Reason) -> Vec<Report> {
    let (spot, start) = at;
    if holds && !present(&out, start, &reason) {
        out.push(Report {
            spot,
            rejection: Rejection::Scope,
            reason,
            secondary: false,
        });
    }
    out
}

/// Every position that the walk of the evidence (`Expr.AnnStep`) reaches from the root.
fn ann_positions(
    program: &Program,
    annotations: &Annotations,
    expr: usize,
    ann: AnnRef,
) -> Vec<AnnPos> {
    let mut queue = Vec::new();
    queue.push(AnnPos {
        expr,
        ann,
        in_body: false,
        path: Vec::new(),
    });
    let mut next = 0;
    while next < queue.len() {
        let kids = children(
            program,
            annotations,
            Occurrence {
                expr: queue[next].expr,
                frames: 0,
                in_body: queue[next].in_body,
                ann: queue[next].ann,
            },
        );
        let mut k = 0;
        while k < kids.len() {
            let path = extended(&queue[next].path, k);
            queue.push(AnnPos {
                expr: kids[k].expr,
                ann: kids[k].ann,
                in_body: kids[k].in_body,
                path,
            });
            k += 1;
        }
        next += 1;
    }
    queue
}

/// The scope that the walk of the names (`Program.NameStep`) has at the end of the path from the
/// expression `expr` of the definition `d`, where it reaches it: the scope of a part is that of its
/// expression, and that of the body of a list operator has a binder more when the operand has the
/// least element type `E` (`Typed.LeastElem`), and is none otherwise. The path leads to a part at each step.
fn scope_at(program: &Program, d: usize, expr: usize, path: &[usize]) -> Option<Scope> {
    let mut scope = Some(Scope {
        definition: d,
        binders: Vec::new(),
    });
    let mut e = expr;
    let mut i = 0;
    while i < path.len() {
        let node = &program.exprs.nodes[e];
        scope = match &scope {
            Some(s) => step_scope(program, s, node, path[i]),
            None => None,
        };
        e = node_parts(node)[path[i]];
        i += 1;
    }
    scope
}

/// The scope of the part `k` of an expression that has the scope `scope`.
fn step_scope(program: &Program, scope: &Scope, node: &Node, k: usize) -> Option<Scope> {
    match body_op(node) {
        Some((l, _)) => {
            if k == 1 {
                list_element(least_type(program, scope, l))
                    .map(|elem| push_scope(scope, Ty::Elem(elem)))
            } else {
                Some(copy_scope(scope))
            }
        }
        None => Some(copy_scope(scope)),
    }
}

/// The evidence at the position has not the shape of the expression there, while it has at every
/// part that both have (`Walk.Innermost` of `Ann.Fits`): the number of its parts is not that of the
/// expression, and every part that both have fits.
fn innermost_misfit(program: &Program, annotations: &Annotations, p: &AnnPos) -> bool {
    if node_parts(&program.exprs.nodes[p.expr]).len() == ann_parts_len(annotations, p.ann) {
        return false;
    }
    let kids = children(
        program,
        annotations,
        Occurrence {
            expr: p.expr,
            frames: 0,
            in_body: p.in_body,
            ann: p.ann,
        },
    );
    let mut k = 0;
    while k < kids.len() {
        if !fits(program, annotations, kids[k].expr, kids[k].ann) {
            return false;
        }
        k += 1;
    }
    true
}

/// The expression is an application of a definition that the program does not have.
fn unknown_application(program: &Program, node: &Node) -> bool {
    match node {
        Node::Apply(f, _, _) => *f >= program.definitions.len(),
        _ => false,
    }
}

/// The expression is an application of a definition of the program that is not closed below
/// (`sealed`, the decisions of `Program.Sealed`).
fn open_application(program: &Program, sealed: &[bool], node: &Node) -> bool {
    match node {
        Node::Apply(f, _, args) => {
            *f < program.definitions.len() && !closed_below(program, sealed, *f, args)
        }
        _ => false,
    }
}

/// The expression is an application that binds a member twice.
fn duplicate_arguments(node: &Node) -> bool {
    match node {
        Node::Apply(_, _, args) => !labels_distinct(args),
        _ => false,
    }
}

/// The expression is an application that binds a member that is not a `given` of its definition
/// (of a definition that the program does not have, every member is not).
fn ungiven_arguments(program: &Program, node: &Node) -> bool {
    match node {
        Node::Apply(f, _, args) => {
            if *f < program.definitions.len() {
                !arguments_given(program, *f, args)
            } else {
                !args.is_empty()
            }
        }
        _ => false,
    }
}

/// The expression is no application and its names do not resolve in the scope.
fn unresolved_name(program: &Program, scope: &Scope, node: &Node) -> bool {
    match node {
        Node::Apply(_, _, _) => false,
        _ => !name_ok(program, scope, node),
    }
}

/// The reasons at one position of the walk of the evidence of an expression of the definition `d`
/// with the root `expr`: `AnnotationShape` where the evidence of the spot does not fit,
/// `UnknownDefinition` where it fits (`Reports.lean`: `UnknownDefinition`, `UnresolvedName`,
/// `DuplicateArgument` and `ArgumentNotGiven` walk the expression alone, `Reason.WalksExpression`),
/// and where it fits the reasons of the names in the scope that the walk of the names has there.
fn position_reasons(
    program: &Program,
    annotations: &Annotations,
    root: (usize, usize),
    at: (Spot, usize),
    fit: bool,
    pos: &AnnPos,
    mut out: Vec<Report>,
) -> Vec<Report> {
    let (d, expr) = root;
    let node = &program.exprs.nodes[pos.expr];
    let misfit = !fit && innermost_misfit(program, annotations, pos);
    out = add(out, at, misfit, Reason::AnnotationShape(pos.path.to_vec()));
    let unknown = fit && unknown_application(program, node);
    out = add(
        out,
        at,
        unknown,
        Reason::UnknownDefinition(pos.path.to_vec()),
    );
    if fit {
        if let Some(scope) = scope_at(program, d, expr, &pos.path) {
            let unresolved = unresolved_name(program, &scope, node);
            out = add(
                out,
                at,
                unresolved,
                Reason::UnresolvedName(pos.path.to_vec()),
            );
            let duplicate = duplicate_arguments(node);
            out = add(
                out,
                at,
                duplicate,
                Reason::DuplicateArgument(pos.path.to_vec()),
            );
            let ungiven = ungiven_arguments(program, node);
            out = add(
                out,
                at,
                ungiven,
                Reason::ArgumentNotGiven(pos.path.to_vec()),
            );
        }
    }
    out
}

/// The program has more expressions or scopes than `LARGEST` (`Program.TooManyOccurrences`).
fn too_many_occurrences(program: &Program, shared: &Shared) -> bool {
    let (expressions, scopes) = counts(program, &shared.occs);
    expressions > LARGEST as u128 || scopes > LARGEST as u128
}

/// The reasons of the scope in the expression `expr` of the definition `d` with the evidence `ann`;
/// those of the names only where the evidence of the spot fits (`fit`). At each position, those of
/// `position_reasons`, then `ApplicationOpen` (`sealed`, the decisions of `Program.Sealed`).
fn expression_reasons(
    program: &Program,
    annotations: &Annotations,
    sealed: &[bool],
    root: (usize, usize, AnnRef),
    at: (Spot, usize),
    fit: bool,
    mut out: Vec<Report>,
) -> Vec<Report> {
    let (d, expr, ann) = root;
    let positions = ann_positions(program, annotations, expr, ann);
    let mut i = 0;
    while i < positions.len() {
        out = position_reasons(program, annotations, (d, expr), at, fit, &positions[i], out);
        let node = &program.exprs.nodes[positions[i].expr];
        let open = positions[i].in_body && open_application(program, sealed, node);
        out = add(
            out,
            at,
            open,
            Reason::ApplicationOpen(positions[i].path.to_vec()),
        );
        i += 1;
    }
    out
}

/// Whether the evidence fits the size of every row of a table of the measure `m` of the definition
/// `d` with the name `u` (`Spot.RootFits`).
fn sizes_fit(program: &Program, annotations: &Annotations, unit: (usize, usize, usize)) -> bool {
    let (d, m, u) = unit;
    let ann = size_ann(annotations, d, m, u);
    let mut ok = true;
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        if program.definitions[d].tables[t].measure == m {
            let mut r = 0;
            while r < program.definitions[d].tables[t].rows.len() {
                if program.definitions[d].tables[t].rows[r].name == u {
                    let size = program.definitions[d].tables[t].rows[r].size;
                    if !fits(program, annotations, size, ann) {
                        ok = false;
                    }
                }
                r += 1;
            }
        }
        t += 1;
    }
    ok
}

/// The reasons of the scope in the sizes of the units of the tables of the measure `m` of the
/// definition `d` with the name `u`, each once.
fn size_reasons_of(
    program: &Program,
    annotations: &Annotations,
    sealed: &[bool],
    at: (Spot, usize),
    unit: (usize, usize, usize),
    mut out: Vec<Report>,
) -> Vec<Report> {
    let (d, m, u) = unit;
    let ann = size_ann(annotations, d, m, u);
    let fit = sizes_fit(program, annotations, unit);
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        if program.definitions[d].tables[t].measure == m {
            let mut r = 0;
            while r < program.definitions[d].tables[t].rows.len() {
                if program.definitions[d].tables[t].rows[r].name == u {
                    let size = program.definitions[d].tables[t].rows[r].size;
                    out = expression_reasons(
                        program,
                        annotations,
                        sealed,
                        (d, size, ann),
                        at,
                        fit,
                        out,
                    );
                }
                r += 1;
            }
        }
        t += 1;
    }
    out
}

/// Every reason of the kind `Scope` that holds at the spot, appended to `out`: called where the
/// premise of the scope does not hold at the spot. The reasons in an expression are not reported
/// of a program with too many occurrences.
pub(super) fn scope_failures(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: Spot,
    mut out: Vec<Report>,
) -> Vec<Report> {
    let start = out.len();
    match spot {
        Spot::Program => out.push(Report {
            spot,
            rejection: Rejection::Scope,
            reason: Reason::Cycle,
            secondary: false,
        }),
        Spot::Definition(_) => out.push(Report {
            spot,
            rejection: Rejection::Scope,
            reason: Reason::DuplicateName,
            secondary: false,
        }),
        Spot::Member(d, l) => {
            if !too_many_occurrences(program, shared) {
                if let Some(mi) = find_member(&program.definitions[d], l) {
                    let expr = program.definitions[d].members[mi].expr;
                    let ann = member_ann(annotations, d, l);
                    let fit = fits(program, annotations, expr, ann);
                    out = expression_reasons(
                        program,
                        annotations,
                        &shared.facts.sealed,
                        (d, expr, ann),
                        (spot, start),
                        fit,
                        out,
                    );
                }
            }
        }
        Spot::Size(d, m, u) => {
            if !too_many_occurrences(program, shared) {
                out = size_reasons_of(
                    program,
                    annotations,
                    &shared.facts.sealed,
                    (spot, start),
                    (d, m, u),
                    out,
                );
            }
        }
        Spot::Measure(_) => {}
    }
    out
}
