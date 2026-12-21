//! The scope premises (`Static.lean`, `Reports.lean`): `Program.ScopeOk`, `Program.NameOk`,
//! `Program.Resolves` with `Program.InScope`, `Ann.Fits`, the names of the applications of a
//! definition, and `Program.Acyclic`.

use crate::eval::storage::{clear_slots, Stop};
use crate::eval::table::KeyTable;
use crate::ir::annotations::Annotations;
use crate::ir::program::{Argument, Factor, Node, Program};
use crate::ir::syntax::{KeyPart, Ty};
use crate::plan::ann_parts_len;
use crate::plan::measures::find_size;
use crate::plan::occurrences::Direct;
use crate::plan::occurrences::{body_op, part, part_len, Application, Occurrence};
use crate::plan::premises::TableBuffer;
use crate::plan::ranking::{instance_set, list_element};
use crate::plan::reports::ReportBuffer;
use crate::plan::types::try_ty;
use crate::plan::typing::Scope;

/// The optional head is already owned. Copy inherited types in binder order.
pub(super) fn try_scope<
    M: TableBuffer<Ty> + TableBuffer<usize> + TableBuffer<(usize, i64)> + TableBuffer<KeyPart>,
>(
    s: &Scope,
    head: Option<Ty>,
    host: &mut M,
) -> Result<Scope, Stop> {
    let count = if head.is_some() {
        match s.binders.len().checked_add(1) {
            Some(n) => n,
            None => return Err(Stop::Index),
        }
    } else {
        s.binders.len()
    };
    let mut binders = host.fresh(count)?;
    if let Some(t) = head {
        binders.push(t);
    }
    let mut i = 0;
    while i < s.binders.len() {
        binders.push(try_ty(&s.binders[i], host)?);
        i += 1;
    }
    Ok(Scope {
        definition: s.definition,
        binders,
    })
}

pub(super) fn direct_scope(s: &Scope, head: Option<Ty>) -> Scope {
    match try_scope(s, head, &mut Direct) {
        Ok(scope) => scope,
        Err(_) => panic!("BUG: a direct scope must fit its binder depth"),
    }
}

pub fn push_scope(s: &Scope, t: Ty) -> Scope {
    direct_scope(s, Some(t))
}

pub fn copy_scope(s: &Scope) -> Scope {
    direct_scope(s, None)
}

/// A stored walk contains the root and every paired child. A difference
/// in arity is observable at its parent even when one side has no child.
pub(super) fn occurrences_fit(
    program: &Program,
    annotations: &Annotations,
    occs: &[Occurrence],
) -> bool {
    let mut i = 0;
    while i < occs.len() {
        let o = occs[i];
        if part_len(&program.exprs.nodes[o.expr]) != ann_parts_len(annotations, o.ann) {
            return false;
        }
        i += 1;
    }
    true
}

pub(super) fn member_fits(
    program: &Program,
    annotations: &Annotations,
    shared: &super::Shared,
    d: usize,
    mi: usize,
) -> bool {
    occurrences_fit(program, annotations, shared.occs[d].walk.at(mi))
}

/// Whether the label of the argument `i` is the label of an earlier argument.
fn label_before(args: &[Argument], i: usize) -> bool {
    let mut j = 0;
    while j < i {
        if args[j].label == args[i].label {
            return true;
        }
        j += 1;
    }
    false
}

/// The arguments of an application bind distinct labels.
pub fn labels_distinct(args: &[Argument]) -> bool {
    let mut i = 0;
    while i < args.len() {
        if label_before(args, i) {
            return false;
        }
        i += 1;
    }
    true
}

/// Every argument binds a member of the definition `f` whose expression is a `given`.
pub fn arguments_given(members: &KeyTable, program: &Program, f: usize, args: &[Argument]) -> bool {
    let mut i = 0;
    while i < args.len() {
        match members.get((f, args[i].label, 0)) {
            Some(k) => {
                if !matches!(
                    program.exprs.nodes[program.definitions[f].members[k].expr],
                    Node::Given(_, _)
                ) {
                    return false;
                }
            }
            None => return false,
        }
        i += 1;
    }
    true
}

/// Every definition of `ss` has a size for the unit `u` of the measure `m`.
fn sizes_exist(program: &Program, ss: &[usize], m: usize, u: usize) -> bool {
    let mut k = 0;
    while k < ss.len() {
        if ss[k] >= program.definitions.len()
            || find_size(&program.definitions[ss[k]], m, u).is_none()
        {
            return false;
        }
        k += 1;
    }
    true
}

/// Every possible instance of this factor must provide its unit size.
fn factor_sizes(program: &Program, f: &Factor, least: Option<Ty>) -> bool {
    match instance_set(least) {
        Some(ss) => sizes_exist(program, ss.as_slice(), f.measure, f.unit),
        None => true,
    }
}

/// Check factors in source order. A bad measure needs no inference.
fn factors_ok<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    program: &Program,
    scope: &Scope,
    fs: &[Factor],
) -> Result<bool, Stop> {
    let mut i = 0;
    while i < fs.len() {
        let f = &fs[i];
        if f.measure >= program.measures.len() {
            return Ok(false);
        }
        let least = host.infer(members, program, scope, None, f.instance)?;
        if !factor_sizes(program, f, least) {
            return Ok(false);
        }
        i += 1;
    }
    Ok(true)
}

/// The member `l` exists in every definition of `s`.
fn project_ok(members: &KeyTable, l: usize, s: &[usize]) -> bool {
    let mut i = 0;
    while i < s.len() {
        if members.get((s[i], l, 0)).is_none() {
            return false;
        }
        i += 1;
    }
    true
}

/// `Program.NameOk P Γ e`: the names of one expression resolve in the scope.
pub(super) fn try_name_ok<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    program: &Program,
    scope: &Scope,
    node: &Node,
) -> Result<bool, Stop> {
    Ok(match node {
        Node::Given(l, _) => members.get((scope.definition, *l, 0)).is_some(),
        Node::Name(l) => members.get((scope.definition, *l, 0)).is_some(),
        Node::Binder(j) => *j < scope.binders.len(),
        Node::Project(_, l, s, _) => project_ok(members, *l, s),
        Node::Apply(f, _, args) => {
            *f < program.definitions.len()
                && labels_distinct(args)
                && arguments_given(members, program, *f, args)
        }
        Node::Unit(fs) => return factors_ok(host, members, program, scope, fs),
        _ => true,
    })
}

fn resolve_parts<M: ReportBuffer>(
    host: &mut M,
    mut stack: Vec<(usize, Scope)>,
    scope: &Scope,
    node: &Node,
) -> Result<Vec<(usize, Scope)>, Stop> {
    let length = part_len(node);
    let mut i = 0;
    while i < length {
        let inherited = host.child_scope(scope, None)?;
        stack = host.resolution(stack, (part(node, i), inherited))?;
        i += 1;
    }
    Ok(stack)
}

/// Consume the current entry. Only siblings need copies of its binders.
fn resolve_at<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    program: &Program,
    mut stack: Vec<(usize, Scope)>,
    next: usize,
) -> Result<(bool, Vec<(usize, Scope)>), Stop> {
    let e = stack[next].0;
    let mut scope = Scope {
        definition: stack[next].1.definition,
        binders: Vec::new(),
    };
    core::mem::swap(&mut scope, &mut stack[next].1);
    let node = &program.exprs.nodes[e];
    let valid = try_name_ok(host, members, program, &scope, node)?;
    if valid {
        match body_op(node) {
            Some((l, b)) => {
                if let Some(elem) = list_element(host.infer(members, program, &scope, None, l)?) {
                    let inner = host.child_scope(&scope, Some(Ty::Elem(elem)))?;
                    stack = host.resolution(stack, (b, inner))?;
                }
                stack = host.resolution(stack, (l, scope))?;
            }
            None => {
                stack = resolve_parts(host, stack, &scope, node)?;
            }
        }
    }
    Ok((valid, stack))
}

/// `Program.Resolves P ⟨d, []⟩ e`: the names of every occurrence of the expression resolve in its
/// scope. The scopes are those of `Program.InScope`: a part has the scope of its expression, and
/// the body of a list operator that of the operator with a binder of the least element type of the
/// operand (`Typed.LeastElem`; an operand with no least element type has no scope for its body, and
/// what is premised of that body holds vacuously).
fn resolves<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    program: &Program,
    d: usize,
    expr: usize,
) -> Result<bool, Stop> {
    let root = Scope {
        definition: d,
        binders: Vec::new(),
    };
    let mut stack = host.resolution(Vec::new(), (expr, root))?;
    let mut next = 0;
    let mut valid = true;
    while valid && next < stack.len() {
        (valid, stack) = resolve_at(host, members, program, stack, next)?;
        next += 1;
    }
    Ok(valid)
}

/// `Program.Closed P f args`: the application binds every member of `f` whose expression is a
/// `given`.
pub fn closed(program: &Program, f: usize, args: &[Argument]) -> bool {
    let def = &program.definitions[f];
    let mut i = 0;
    while i < def.members.len() {
        if let Node::Given(_, _) = program.exprs.nodes[def.members[i].expr] {
            let mut bound = false;
            let mut j = 0;
            while j < args.len() {
                if args[j].label == def.members[i].label {
                    bound = true;
                }
                j += 1;
            }
            if !bound {
                return false;
            }
        }
        i += 1;
    }
    true
}

/// `Program.ClosedBelow P A f args`: the application of the definition `f` of the program is
/// closed, and `f` is sealed (`sealed`, the decisions of `Program.Sealed`).
pub fn closed_below(program: &Program, sealed: &[bool], f: usize, args: &[Argument]) -> bool {
    closed(program, f, args) && sealed[f]
}

/// `Program.ScopeOk P A d e a` (`Reports.lean`): the evidence fits, the names resolve, and every
/// application in `occs` (the occurrences of the expression with the evidence) is of a definition
/// of the program and, in the body of a list operator, closed below (`sealed`, the decisions of
/// `Program.Sealed`).
pub(super) fn scope_ok<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    program: &Program,
    annotations: &Annotations,
    sealed: &[bool],
    root: (usize, usize),
    occs: &[Occurrence],
) -> Result<bool, Stop> {
    let (d, expr) = root;
    if !occurrences_fit(program, annotations, occs) || !resolves(host, members, program, d, expr)? {
        return Ok(false);
    }
    Ok(applications_ok(program, sealed, occs))
}

fn applications_ok(program: &Program, sealed: &[bool], occs: &[Occurrence]) -> bool {
    let mut i = 0;
    while i < occs.len() {
        if let Node::Apply(f, _, args) = &program.exprs.nodes[occs[i].expr] {
            if *f >= program.definitions.len() {
                return false;
            }
            if occs[i].in_body && !closed_below(program, sealed, *f, args) {
                return false;
            }
        }
        i += 1;
    }
    true
}

/// Marks the successors of the definition `x` that are not seen, and pushes them: the marks and
/// the stack after.
fn visit_successors(
    successors: &[Vec<usize>],
    x: usize,
    mut seen: Vec<bool>,
    mut stack: Vec<usize>,
) -> (Vec<bool>, Vec<usize>) {
    let mut k = 0;
    while k < successors[x].len() {
        let y = successors[x][k];
        if !seen[y] {
            seen[y] = true;
            stack.push(y);
        }
        k += 1;
    }
    (seen, stack)
}

type Successors = (Vec<Vec<usize>>, Vec<usize>);

fn count_successors(apps: &[Application], n: usize, mut counts: Vec<usize>) -> Vec<usize> {
    let mut i = 0;
    while i < apps.len() {
        if apps[i].applied < n {
            counts[apps[i].definition] += 1;
        }
        i += 1;
    }
    counts
}

pub(crate) fn successor_rows<T, M: TableBuffer<T>>(
    counts: &[usize],
    mut rows: Vec<Vec<T>>,
    host: &mut M,
) -> Result<Vec<Vec<T>>, Stop> {
    let mut d = 0;
    while d < counts.len() {
        rows.push(host.fresh(counts[d])?);
        d += 1;
    }
    Ok(rows)
}

fn fill_successors(apps: &[Application], n: usize, mut rows: Vec<Vec<usize>>) -> Vec<Vec<usize>> {
    let mut i = 0;
    while i < apps.len() {
        if apps[i].applied < n {
            rows[apps[i].definition].push(apps[i].applied);
        }
        i += 1;
    }
    rows
}

/// Count each valid destination once per occurrence. Each source row receives
/// one reservation. The counts become the traversal queue after the last row.
fn successors<M: TableBuffer<Vec<usize>> + TableBuffer<usize>>(
    program: &Program,
    apps: &[Application],
    host: &mut M,
) -> Result<Successors, Stop> {
    let n = program.definitions.len();
    let headers = host.fresh(n)?;
    let queue = host.fresh(n)?;
    let counts = count_successors(apps, n, clear_slots(queue, n));
    let rows = successor_rows(&counts, headers, host)?;
    let mut queue = counts;
    reset(&mut queue, 0);
    Ok((fill_successors(apps, n, rows), queue))
}

/// Keep the allocation across starts. Aeneas models shrinking with
/// `resize`. The fill value is never copied when shrinking to length zero.
pub(crate) fn reset<T: Clone>(cells: &mut Vec<T>, fill: T) {
    cells.resize(0, fill);
}

/// The definitions that the definition `start` applies, directly or through others, marked. They
/// are marked when they are first reached, so that the stack holds a definition once.
fn reached(
    successors: &[Vec<usize>],
    start: usize,
    mut seen: Vec<bool>,
    mut stack: Vec<usize>,
) -> (Vec<bool>, Vec<usize>) {
    reset(&mut seen, false);
    reset(&mut stack, 0);
    let mut d = 0;
    while d < successors.len() {
        seen.push(false);
        d += 1;
    }
    let (mut seen, mut stack) = visit_successors(successors, start, seen, stack);
    let mut next = 0;
    while next < stack.len() {
        let x = stack[next];
        next += 1;
        let (seen1, stack1) = visit_successors(successors, x, seen, stack);
        seen = seen1;
        stack = stack1;
    }
    (seen, stack)
}

/// `Program.Acyclic`: no definition applies itself, directly or through others. A definition that
/// is not in the program applies nothing, so it is on no cycle.
pub fn acyclic(program: &Program, apps: &[Application]) -> bool {
    let successors = match successors(program, apps, &mut Direct) {
        Ok((rows, _)) => rows,
        Err(_) => panic!("BUG: direct graph construction cannot refuse storage"),
    };
    let mut start = 0;
    while start < successors.len() {
        if reached(&successors, start, Vec::new(), Vec::new()).0[start] {
            return false;
        }
        start += 1;
    }
    true
}

/// The application is of a definition of the program and not closed (`Program.Closed`).
fn open_app(program: &Program, app: &Application) -> bool {
    match &program.exprs.nodes[app.expr] {
        Node::Apply(f, _, args) => *f < program.definitions.len() && !closed(program, *f, args),
        _ => false,
    }
}

/// `Program.Sealed` of every definition: every application in it, and in every definition that it
/// applies, directly or through others, is closed. An application of a definition that is not in
/// the program is closed (it has no member with a `given`).
pub(super) fn sealed<M: TableBuffer<Vec<usize>> + TableBuffer<bool> + TableBuffer<usize>>(
    program: &Program,
    apps: &[Application],
    host: &mut M,
) -> Result<(Vec<bool>, bool), Stop> {
    let (graph, queue) = successors(program, apps, host)?;
    let open = host.fresh(program.definitions.len())?;
    let out = host.fresh(program.definitions.len())?;
    let marks = host.fresh(program.definitions.len())?;
    Ok(seal_rows(program, apps, graph, open, out, marks, queue))
}

fn seal_rows(
    program: &Program,
    apps: &[Application],
    successors: Vec<Vec<usize>>,
    mut open: Vec<bool>,
    mut out: Vec<bool>,
    mut marks: Vec<bool>,
    mut queue: Vec<usize>,
) -> (Vec<bool>, bool) {
    let n = program.definitions.len();
    let mut d = 0;
    while d < n {
        open.push(false);
        d += 1;
    }
    let mut i = 0;
    while i < apps.len() {
        let d = apps[i].definition;
        if open_app(program, &apps[i]) {
            open[d] = true;
        }
        i += 1;
    }
    let mut acyclic = true;
    let mut f = 0;
    while f < n {
        let (seen, stack) = reached(&successors, f, marks, queue);
        if seen[f] {
            acyclic = false;
        }
        let mut ok = !open[f];
        let mut g = 0;
        while g < n {
            if seen[g] && open[g] {
                ok = false;
            }
            g += 1;
        }
        out.push(ok);
        marks = seen;
        queue = stack;
        f += 1;
    }
    (out, acyclic)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::program::Definition;
    use crate::plan::tests::Reservations;
    use crate::plan::AnnRef;

    #[test]
    fn resolving_names_stops_before_a_denied_scope_or_queue_entry() {
        use crate::ir::syntax::{Elem, Op};
        use crate::plan::Shared;

        let (mut program, annotations) = crate::plan::tests::base();
        let list = program.exprs.intern(Node::List(Vec::new(), Elem::Number));
        let item = program.exprs.intern(Node::Binder(0));
        let sum = program.exprs.intern(Node::Prim(Op::Add, vec![item, item]));
        let mapped = program.exprs.intern(Node::Map(list, sum));
        let missing = program.exprs.intern(Node::Name(9));
        let unresolved = program.exprs.intern(Node::Map(missing, sum));
        let shared = Shared::new(&program, &annotations);
        let full = [1, 16, 1, 1, 1, 1, 1, 2, 3, 1, 4, 1, 5];
        let operand_only = [1, 16, 1, 1, 1, 1, 2];
        for (root, valid, requests) in [
            (mapped, true, full.as_slice()),
            (unresolved, false, operand_only.as_slice()),
        ] {
            for grants in 0..=requests.len() {
                let mut host = Reservations {
                    sizes: Vec::new(),
                    grants,
                };
                let result = resolves(&mut host, &shared.members, &program, 0, root);
                assert_eq!(host.sizes, requests[..requests.len().min(grants + 1)]);
                if grants < requests.len() {
                    assert!(matches!(result, Err(Stop::Refused)));
                } else {
                    assert_eq!(result.unwrap(), valid);
                }
            }
        }
    }

    #[test]
    fn successor_rows_reserve_valid_occurrences_in_source_order() {
        let (mut program, _) = crate::plan::tests::base();
        for _ in 0..2 {
            program.definitions.push(Definition {
                members: Vec::new(),
                key: Vec::new(),
                tables: Vec::new(),
            });
        }
        let apps =
            [(0, 2), (0, 1), (0, 2), (1, 3), (2, 1)].map(|(definition, applied)| Application {
                definition,
                applied,
                expr: 0,
                in_body: false,
                ann: AnnRef::Default,
            });
        let sizes = [3, 3, 3, 1];
        for grants in 0..=sizes.len() {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let result = successors(&program, &apps, &mut host);
            assert_eq!(host.sizes, sizes[..sizes.len().min(grants + 1)]);
            if grants < sizes.len() {
                assert!(matches!(result, Err(Stop::Refused)));
            } else {
                let (rows, queue) = result.expect("all reservations granted");
                assert_eq!(rows, [vec![2, 1, 2], vec![], vec![1]]);
                assert!(queue.is_empty());
                assert!(queue.capacity() >= 3);
            }
        }
    }
}
