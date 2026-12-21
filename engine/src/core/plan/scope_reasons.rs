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

use crate::eval::storage::Stop;
use crate::eval::table::KeyTable;
use crate::ir::annotations::Annotations;
use crate::ir::program::{Node, Program};
use crate::ir::syntax::{same_ids, Ty};
use crate::plan::occurrences::root_annotation;
use crate::plan::occurrences::{body_op, child_at, part, part_len, Occurrence};
use crate::plan::ranking::list_element;
use crate::plan::reports::{Reason, Rejection, Report, ReportBuffer, Spot};
use crate::plan::scope::{
    arguments_given, closed_below, labels_distinct, member_fits, occurrences_fit, try_name_ok,
};
use crate::plan::typing::Scope;
use crate::plan::{ann_parts_len, size_ann, AnnRef, Shared};

/// A position of the walk of the evidence: the expression, its evidence, whether it is in the body
/// of a list operator, and its path.
pub(crate) struct AnnPos {
    expr: usize,
    ann: AnnRef,
    in_body: bool,
    children_fit: bool,
    path: Vec<usize>,
}

/// A diagnostic under consideration, before it owns a copy of the path.
#[derive(Clone, Copy)]
enum Fault {
    AnnotationShape,
    UnresolvedName,
    UnknownDefinition,
    DuplicateArgument,
    ArgumentNotGiven,
    ApplicationOpen,
}

fn at_path(fault: Fault, path: Vec<usize>) -> Reason {
    match fault {
        Fault::AnnotationShape => Reason::AnnotationShape(path),
        Fault::UnresolvedName => Reason::UnresolvedName(path),
        Fault::UnknownDefinition => Reason::UnknownDefinition(path),
        Fault::DuplicateArgument => Reason::DuplicateArgument(path),
        Fault::ArgumentNotGiven => Reason::ArgumentNotGiven(path),
        Fault::ApplicationOpen => Reason::ApplicationOpen(path),
    }
}

fn same_reason(reason: &Reason, fault: Fault, path: &[usize]) -> bool {
    match reason {
        Reason::AnnotationShape(p) => match fault {
            Fault::AnnotationShape => same_ids(p, path),
            _ => false,
        },
        Reason::UnresolvedName(p) => match fault {
            Fault::UnresolvedName => same_ids(p, path),
            _ => false,
        },
        Reason::UnknownDefinition(p) => match fault {
            Fault::UnknownDefinition => same_ids(p, path),
            _ => false,
        },
        Reason::DuplicateArgument(p) => match fault {
            Fault::DuplicateArgument => same_ids(p, path),
            _ => false,
        },
        Reason::ArgumentNotGiven(p) => match fault {
            Fault::ArgumentNotGiven => same_ids(p, path),
            _ => false,
        },
        Reason::ApplicationOpen(p) => match fault {
            Fault::ApplicationOpen => same_ids(p, path),
            _ => false,
        },
        _ => panic!("BUG: a reason of the scope with a path is expected"),
    }
}

/// Whether a report from `start` on has the reason.
fn present(out: &[Report], start: usize, fault: Fault, path: &[usize]) -> bool {
    let mut i = start;
    while i < out.len() {
        if same_reason(&out[i].reason, fault, path) {
            return true;
        }
        i += 1;
    }
    false
}

/// The report of the reason where `holds`, unless the reports from `start` on have it.
fn add<M: ReportBuffer>(
    output: (&mut M, Vec<Report>),
    at: (Spot, usize),
    holds: bool,
    fault: Fault,
    path: &[usize],
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let (spot, start) = at;
    if holds && !present(&out, start, fault, path) {
        let owned = host.path(path)?;
        host.report(
            &mut out,
            Report {
                spot,
                rejection: Rejection::Scope,
                reason: at_path(fault, owned),
                secondary: false,
            },
        )?;
    }
    Ok(out)
}

fn enqueue_children<M: ReportBuffer>(
    program: &Program,
    annotations: &Annotations,
    mut queue: Vec<AnnPos>,
    next: usize,
    host: &mut M,
) -> Result<Vec<AnnPos>, Stop> {
    let parent = Occurrence {
        expr: queue[next].expr,
        in_body: queue[next].in_body,
        ann: queue[next].ann,
    };
    let node = &program.exprs.nodes[parent.expr];
    let count = ann_parts_len(annotations, parent.ann);
    let mut k = 0;
    while k < count {
        let Some(child) = child_at(node, annotations, parent, count, k) else {
            break;
        };
        let path = host.child_path(&queue[next].path, k)?;
        host.position(
            &mut queue,
            AnnPos {
                expr: child.expr,
                ann: child.ann,
                in_body: child.in_body,
                children_fit: true,
                path,
            },
        )?;
        k += 1;
    }
    Ok(queue)
}

/// Every position that the walk of the evidence (`Expr.AnnStep`) reaches from the root.
fn ann_positions<M: ReportBuffer>(
    program: &Program,
    annotations: &Annotations,
    expr: usize,
    ann: AnnRef,
    host: &mut M,
) -> Result<Vec<AnnPos>, Stop> {
    let mut queue = Vec::new();
    host.position(
        &mut queue,
        AnnPos {
            expr,
            ann,
            in_body: false,
            children_fit: true,
            path: Vec::new(),
        },
    )?;
    let mut next = 0;
    while next < queue.len() {
        queue = enqueue_children(program, annotations, queue, next, host)?;
        next += 1;
    }
    Ok(queue)
}

/// The scope that the walk of the names (`Program.NameStep`) has at the end of the path from the
/// expression `expr` of the definition `d`, where it reaches it: the scope of a part is that of its
/// expression, and that of the body of a list operator has a binder more when the operand has the
/// least element type `E` (`Typed.LeastElem`), and is none otherwise. The path leads to a part at each step.
fn scope_at<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    program: &Program,
    d: usize,
    expr: usize,
    path: &[usize],
) -> Result<Option<Scope>, Stop> {
    let mut scope = Some(Scope {
        definition: d,
        binders: Vec::new(),
    });
    let mut e = expr;
    let mut i = 0;
    while i < path.len() {
        let node = &program.exprs.nodes[e];
        scope = match scope {
            Some(s) => step_scope(host, members, program, s, node, path[i])?,
            None => None,
        };
        e = part(node, path[i]);
        i += 1;
    }
    Ok(scope)
}

/// The scope of the part `k` of an expression that has the scope `scope`.
fn step_scope<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    program: &Program,
    scope: Scope,
    node: &Node,
    k: usize,
) -> Result<Option<Scope>, Stop> {
    if let Some((l, _)) = body_op(node) {
        if k == 1 {
            let Some(elem) = list_element(host.infer(members, program, &scope, None, l)?) else {
                return Ok(None);
            };
            return Ok(Some(enter_body(host, scope, Ty::Elem(elem))?));
        }
    }
    Ok(Some(scope))
}

/// This walk owns the parent. Move the nearest binder to the front and
/// carry each displaced type forward without cloning its nested storage.
fn enter_body<M: ReportBuffer>(
    host: &mut M,
    mut scope: Scope,
    mut value: Ty,
) -> Result<Scope, Stop> {
    let mut i = 0;
    while i < scope.binders.len() {
        core::mem::swap(&mut value, &mut scope.binders[i]);
        i += 1;
    }
    host.binder(&mut scope.binders, value)?;
    Ok(scope)
}

/// The queue appends each sibling group in order. Reading the groups from
/// the end gives each parent its children's verdicts before it is visited.
fn mark_children(
    program: &Program,
    annotations: &Annotations,
    mut positions: Vec<AnnPos>,
) -> Vec<AnnPos> {
    let mut end = positions.len();
    let mut next = end;
    while next > 0 {
        next -= 1;
        let operands = part_len(&program.exprs.nodes[positions[next].expr]);
        let parts = ann_parts_len(annotations, positions[next].ann);
        let count = if operands < parts { operands } else { parts };
        let start = end - count;
        let fit = group_fits(program, annotations, &positions, start, end);
        positions[next].children_fit = fit;
        end = start;
    }
    positions
}

fn group_fits(
    program: &Program,
    annotations: &Annotations,
    positions: &[AnnPos],
    start: usize,
    end: usize,
) -> bool {
    let mut i = start;
    while i < end {
        let p = &positions[i];
        if !p.children_fit
            || part_len(&program.exprs.nodes[p.expr]) != ann_parts_len(annotations, p.ann)
        {
            return false;
        }
        i += 1;
    }
    true
}

fn innermost_misfit(program: &Program, annotations: &Annotations, p: &AnnPos) -> bool {
    p.children_fit && part_len(&program.exprs.nodes[p.expr]) != ann_parts_len(annotations, p.ann)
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
fn ungiven_arguments(members: &KeyTable, program: &Program, node: &Node) -> bool {
    match node {
        Node::Apply(f, _, args) => {
            if *f < program.definitions.len() {
                !arguments_given(members, program, *f, args)
            } else {
                !args.is_empty()
            }
        }
        _ => false,
    }
}

/// The expression is no application and its names do not resolve in the scope.
fn unresolved_name<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    program: &Program,
    scope: &Scope,
    node: &Node,
) -> Result<bool, Stop> {
    match node {
        Node::Apply(_, _, _) => Ok(false),
        _ => Ok(!try_name_ok(host, members, program, scope, node)?),
    }
}

/// The reasons at one position of the walk of the evidence of an expression of the definition `d`
/// with the root `expr`: `AnnotationShape` where the evidence of the spot does not fit,
/// `UnknownDefinition` where it fits (`Reports.lean`: `UnknownDefinition`, `UnresolvedName`,
/// `DuplicateArgument` and `ArgumentNotGiven` walk the expression alone, `Reason.WalksExpression`),
/// and where it fits the reasons of the names in the scope that the walk of the names has there.
fn position_reasons<M: ReportBuffer>(
    members: &KeyTable,
    program: &Program,
    annotations: &Annotations,
    root: (usize, usize, bool),
    at: (Spot, usize),
    pos: &AnnPos,
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let (d, expr, fit) = root;
    let node = &program.exprs.nodes[pos.expr];
    let misfit = !fit && innermost_misfit(program, annotations, pos);
    out = add((host, out), at, misfit, Fault::AnnotationShape, &pos.path)?;
    let unknown = fit && unknown_application(program, node);
    out = add(
        (host, out),
        at,
        unknown,
        Fault::UnknownDefinition,
        &pos.path,
    )?;
    if fit {
        if let Some(scope) = scope_at(host, members, program, d, expr, &pos.path)? {
            let unresolved = unresolved_name(host, members, program, &scope, node)?;
            out = add(
                (host, out),
                at,
                unresolved,
                Fault::UnresolvedName,
                &pos.path,
            )?;
            let duplicate = duplicate_arguments(node);
            out = add(
                (host, out),
                at,
                duplicate,
                Fault::DuplicateArgument,
                &pos.path,
            )?;
            let ungiven = ungiven_arguments(members, program, node);
            out = add((host, out), at, ungiven, Fault::ArgumentNotGiven, &pos.path)?;
        }
    }
    Ok(out)
}

/// The reasons of the scope in the expression `expr` of the definition `d` with the evidence `ann`;
/// those of the names only where the evidence of the spot fits (`fit`). At each position, those of
/// `position_reasons`, then `ApplicationOpen` (`sealed`, the decisions of `Program.Sealed`).
fn expression_reasons<M: ReportBuffer>(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    root: (usize, usize, AnnRef),
    at: (Spot, usize),
    fit: bool,
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, out) = output;
    let (d, expr, ann) = root;
    let positions = ann_positions(program, annotations, expr, ann, host)?;
    emit_positions(
        program,
        annotations,
        shared,
        (d, expr, fit),
        at,
        positions,
        (host, out),
    )
}

fn emit_positions<M: ReportBuffer>(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    root: (usize, usize, bool),
    at: (Spot, usize),
    positions: Vec<AnnPos>,
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let positions = if root.2 {
        positions
    } else {
        mark_children(program, annotations, positions)
    };
    let mut i = 0;
    while i < positions.len() {
        out = position_reasons(
            &shared.members,
            program,
            annotations,
            root,
            at,
            &positions[i],
            (host, out),
        )?;
        let node = &program.exprs.nodes[positions[i].expr];
        let open = positions[i].in_body && open_application(program, &shared.facts.sealed, node);
        out = add(
            (host, out),
            at,
            open,
            Fault::ApplicationOpen,
            &positions[i].path,
        )?;
        i += 1;
    }
    Ok(out)
}

/// Whether the evidence fits the size of every row of a table of the measure `m` of the definition
/// `d` with the name `u` (`Spot.RootFits`).
pub(super) fn sizes_fit(
    program: &Program,
    annotations: &Annotations,
    unit: (usize, usize, usize),
    shared: &Shared,
) -> bool {
    let (d, m, u) = unit;
    let mut ok = true;
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        if program.definitions[d].tables[t].measure == m {
            let mut r = 0;
            while r < program.definitions[d].tables[t].rows.len() {
                if program.definitions[d].tables[t].rows[r].name == u {
                    let occs = shared.occs[d].walk.row(&program.definitions[d], t, r);
                    ok = ok && occurrences_fit(program, annotations, occs);
                }
                r += 1;
            }
        }
        t += 1;
    }
    ok
}

/// Visit one matching table. The first refused write stops the row walk.
fn row_reasons<M: ReportBuffer>(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    at: (Spot, usize),
    row: (usize, usize, usize),
    evidence: (AnnRef, bool),
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let (d, t, u) = row;
    let (ann, fit) = evidence;
    let mut r = 0;
    while r < program.definitions[d].tables[t].rows.len() {
        if program.definitions[d].tables[t].rows[r].name == u {
            let size = program.definitions[d].tables[t].rows[r].size;
            out = expression_reasons(
                program,
                annotations,
                shared,
                (d, size, ann),
                at,
                fit,
                (host, out),
            )?;
        }
        r += 1;
    }
    Ok(out)
}

/// The reasons of the scope in the sizes of the units of the tables of the measure `m` of the
/// definition `d` with the name `u`, each once.
fn size_reasons_of<M: ReportBuffer>(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    at: (Spot, usize),
    unit: (usize, usize, usize),
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let (d, m, u) = unit;
    let ann = size_ann(annotations, d, m, u);
    let fit = sizes_fit(program, annotations, unit, shared);
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        if program.definitions[d].tables[t].measure == m {
            out = row_reasons(
                program,
                annotations,
                shared,
                at,
                (d, t, u),
                (ann, fit),
                (host, out),
            )?;
        }
        t += 1;
    }
    Ok(out)
}

/// Every reason of the kind `Scope` that holds at the spot, appended to `out`: called where the
/// premise of the scope does not hold at the spot.
pub(super) fn scope_failures<M: ReportBuffer>(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: Spot,
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let start = out.len();
    match spot {
        Spot::Program => host.report(
            &mut out,
            Report {
                spot,
                rejection: Rejection::Scope,
                reason: Reason::Cycle,
                secondary: false,
            },
        )?,
        Spot::Definition(_) => host.report(
            &mut out,
            Report {
                spot,
                rejection: Rejection::Scope,
                reason: Reason::DuplicateName,
                secondary: false,
            },
        )?,
        Spot::Member(d, l) => {
            if let Some(mi) = shared.members.get((d, l, 0)) {
                let expr = program.definitions[d].members[mi].expr;
                let ann = root_annotation(annotations, &shared.roots, d, l);
                let fit = member_fits(program, annotations, shared, d, mi);
                out = expression_reasons(
                    program,
                    annotations,
                    shared,
                    (d, expr, ann),
                    (spot, start),
                    fit,
                    (host, out),
                )?;
            }
        }
        Spot::Size(d, m, u) => {
            out = size_reasons_of(
                program,
                annotations,
                shared,
                (spot, start),
                (d, m, u),
                (host, out),
            )?;
        }
        Spot::Measure(_) => {}
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::syntax::Elem;
    use crate::plan::tests::Reservations;
    #[test]
    fn shape_diagnostics_keep_only_innermost_mismatches_in_queue_order() {
        let (program, mut annotations) = crate::plan::tests::base();
        annotations.nodes[3].parts.push(0);
        annotations.nodes[1].parts.push(0);
        annotations.nodes[2].parts.push(0);
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: 5,
        };
        let queue = ann_positions(&program, &annotations, 3, AnnRef::Node(3), &mut host).unwrap();
        let storage = queue.as_ptr();
        let positions = mark_children(&program, &annotations, queue);
        assert_eq!(storage, positions.as_ptr());
        let faults: Vec<_> = positions
            .iter()
            .filter(|p| innermost_misfit(&program, &annotations, p))
            .map(|p| p.path.as_slice())
            .collect();
        assert_eq!(faults, [&[0], &[1]]);
        assert_eq!(host.sizes, [1, 1, 2, 1, 3]);
    }

    #[test]
    fn entering_a_body_moves_existing_binders_and_funds_only_the_extra_slot() {
        for grants in 0..=1 {
            let ids = vec![3, 5];
            let stored = ids.as_ptr();
            let parent = Scope {
                definition: 2,
                binders: vec![Ty::Elem(Elem::Inst(ids)), Ty::List(Elem::Number)],
            };
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let result = enter_body(&mut host, parent, Ty::Elem(Elem::Text));
            assert_eq!(host.sizes, [3]);
            if grants == 0 {
                assert!(matches!(result, Err(Stop::Refused)));
            } else {
                let child = result.unwrap();
                assert_eq!(child.definition, 2);
                let [Ty::Elem(Elem::Text), Ty::Elem(Elem::Inst(values)), Ty::List(Elem::Number)] =
                    child.binders.as_slice()
                else {
                    panic!("unexpected binder order");
                };
                assert_eq!(values, &[3, 5]);
                assert_eq!(values.as_ptr(), stored);
            }
        }
    }

    #[test]
    fn an_untyped_operand_does_not_acquire_a_body_scope() {
        let (mut program, annotations) = crate::plan::tests::base();
        let missing = program.exprs.intern(Node::Name(9));
        let body = program.exprs.intern(Node::Binder(0));
        let root = program.exprs.intern(Node::Map(missing, body));
        let shared = Shared::new(&program, &annotations);
        let requests = [16, 1, 1, 1, 1];
        for grants in 0..=requests.len() {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let result = scope_at(&mut host, &shared.members, &program, 0, root, &[1]);
            if grants < requests.len() {
                assert!(matches!(result, Err(Stop::Refused)));
                assert_eq!(host.sizes, requests[..=grants]);
            } else {
                assert!(matches!(result, Ok(None)));
                assert_eq!(host.sizes, requests);
            }
        }
    }

    #[test]
    fn list_inference_precedes_the_body_binder_reservation() {
        let (mut program, annotations) = crate::plan::tests::base();
        let list = program.exprs.intern(Node::List(Vec::new(), Elem::Number));
        let body = program.exprs.intern(Node::Binder(0));
        let root = program.exprs.intern(Node::Map(list, body));
        let shared = Shared::new(&program, &annotations);
        let requests = [16, 1, 1, 1, 1, 1];
        for grants in 0..=requests.len() {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let result = scope_at(&mut host, &shared.members, &program, 0, root, &[1]);
            if grants < requests.len() {
                assert!(matches!(result, Err(Stop::Refused)));
                assert_eq!(host.sizes, requests[..=grants]);
            } else {
                let scope = result.unwrap().unwrap();
                assert!(matches!(scope.binders.as_slice(), [Ty::Elem(Elem::Number)]));
                assert_eq!(host.sizes, requests);
            }
        }
    }

    #[test]
    fn unit_name_checks_stop_at_the_first_refusal_or_missing_size() {
        use crate::ir::program::{Factor, MeasureDecl};

        let (mut program, annotations) = crate::plan::tests::base();
        program.measures.push(MeasureDecl::Own);
        let given = program.definitions[0].members[0].expr;
        let instance = program.exprs.intern(Node::SelfInstance);
        let factor = |instance, measure| Factor {
            instance,
            measure,
            unit: 0,
            exponent: 1,
        };
        let shared = Shared::new(&program, &annotations);
        let scope = Scope {
            definition: 0,
            binders: Vec::new(),
        };
        for (factors, requests, missing) in [
            (vec![factor(instance, 1)], &[][..], true),
            (vec![factor(given, 0)], &[16, 1, 1, 1, 1][..], false),
            (
                vec![factor(given, 0), factor(instance, 0), factor(given, 0)],
                &[16, 1, 1, 1, 1, 16, 1, 1, 1, 1, 1, 1][..],
                true,
            ),
        ] {
            let node = Node::Unit(factors);
            for grants in 0..=requests.len() {
                let mut host = Reservations {
                    sizes: Vec::new(),
                    grants,
                };
                let result = unresolved_name(&mut host, &shared.members, &program, &scope, &node);
                if grants < requests.len() {
                    assert!(matches!(result, Err(Stop::Refused)));
                    assert_eq!(host.sizes, requests[..=grants]);
                } else {
                    assert_eq!(result.unwrap(), missing);
                    assert_eq!(host.sizes, requests);
                }
            }
        }
    }

    #[test]
    fn scope_queue_stops_before_writing_a_denied_path_or_position() {
        let (program, annotations) = crate::plan::tests::base();
        let requests = [1, 1, 2, 1, 3];
        for grants in 0..=requests.len() {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let result = ann_positions(&program, &annotations, 3, AnnRef::Node(3), &mut host);
            if grants < requests.len() {
                assert!(matches!(result, Err(Stop::Refused)));
                assert_eq!(host.sizes, requests[..=grants]);
            } else {
                let queue = result.unwrap();
                assert_eq!(host.sizes, requests);
                assert_eq!(queue.len(), 3);
                assert!(queue[0].path.is_empty());
                assert_eq!(queue[1].path, [0]);
                assert_eq!(queue[2].path, [1]);
            }
        }
    }

    #[test]
    fn only_a_new_scope_reason_reserves_its_path_and_report() {
        let at = (Spot::Member(0, 7), 0);
        let path = [1, 0, 2];
        for grants in 0..=2 {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let empty = add(
                (&mut host, Vec::new()),
                at,
                false,
                Fault::UnresolvedName,
                &path,
            )
            .unwrap();
            assert!(empty.is_empty());
            assert!(host.sizes.is_empty());
            let first = add((&mut host, empty), at, true, Fault::UnresolvedName, &path);
            if grants == 0 {
                assert!(matches!(first, Err(Stop::Refused)));
                assert_eq!(host.sizes, [3]);
            } else if grants == 1 {
                assert!(matches!(first, Err(Stop::Refused)));
                assert_eq!(host.sizes, [3, 1]);
            } else {
                let found = add(
                    (&mut host, first.unwrap()),
                    at,
                    true,
                    Fault::UnresolvedName,
                    &path,
                )
                .unwrap();
                assert_eq!(host.sizes, [3, 1]);
                assert!(matches!(found.as_slice(), [Report {
                    spot: Spot::Member(0, 7),
                    rejection: Rejection::Scope,
                    reason: Reason::UnresolvedName(indices),
                    secondary: false,
                }] if indices == &path));
            }
        }
    }

    #[test]
    fn a_root_reason_needs_only_a_report_slot() {
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: 0,
        };
        let result = add(
            (&mut host, Vec::new()),
            (Spot::Member(0, 7), 0),
            true,
            Fault::UnknownDefinition,
            &[],
        );
        assert!(matches!(result, Err(Stop::Refused)));
        assert_eq!(host.sizes, [1]);
    }
}
