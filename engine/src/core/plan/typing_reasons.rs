//! The reasons of the kind `Typing` (`Reports.lean`: `Spot.Fails .typing`, `Spot.Secondary`): at one
//! spot, every clause of the premises of the typing that fails, each once, with its secondary flag.
//!
//! The reason `NoType` (`SizeNoType` for the size of a unit) carries the path of the innermost
//! sub-expression with no type (`Typed.NoTypeAt`): the walk goes from the root, by the index of a part,
//! into the parts that have no type, in the scope of `Program.TypeStep` (the body of a list operator
//! in the scope with a binder of the least element type of its operand); it stops at a sub-expression
//! with no type whose reachable parts all have one. The walk keeps its own stack, and a part that a
//! hash-consed expression has at several paths is found at each of them. The flag is the one of
//! `Typed.SecondaryAt`: the walk of the names (`Program.NameStep`) reaches the sub-expression, and a
//! fact that the typing asks of the names (`Program.NameUsed`) does not hold there.

use crate::eval::storage::Stop;
use crate::eval::table::KeyTable;
use crate::ir::annotations::Annotations;
use crate::ir::program::{MeasureDecl, Node, Program};
use crate::ir::syntax::{same_ids, Elem, Ty};
use crate::plan::measures::{
    dimension_from, distinct_labels, distinct_tables, factor_count, factor_exponent,
    factor_measure, is_own, key_distinct, key_shape, linked, reachable_measures, wide_within,
};
use crate::plan::occurrences::{body_op, part, part_len, DefinitionWalk};
use crate::plan::premises::{
    all_applications_bind, factor_size, is_given_node, literal_positive, program_root_ok,
    row_arguments_ok, row_fallback_ok, try_size_ty,
};
use crate::plan::ranking::list_element;
use crate::plan::reports::{Reason, Rejection, Report, ReportBuffer, Spot};
use crate::plan::scope::{arguments_given, member_fits, try_name_ok};
use crate::plan::scope_reasons::sizes_fit;
use crate::plan::types::{is_instance, ty_wf};
use crate::plan::typing::{check_type, Scope};
use crate::plan::Shared;

/// A report of the kind `Typing`.
fn report(spot: Spot, reason: Reason, secondary: bool) -> Report {
    Report {
        spot,
        rejection: Rejection::Typing,
        reason,
        secondary,
    }
}

/// `Spot.Fails .typing .program`.
fn program_reasons<M: ReportBuffer>(
    program: &Program,
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    if !program_root_ok(program) {
        host.report(
            &mut out,
            report(Spot::Program, Reason::RootOutOfRange, false),
        )?;
    }
    Ok(out)
}

/// `Program.MeasureFails` of the measure `i`.
fn measure_reasons<M: ReportBuffer>(
    program: &Program,
    i: usize,
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let spot = Spot::Measure(i);
    if i < program.measures.len() {
        if is_own(program, i) {
            if !linked(host, program, i)? {
                host.report(&mut out, report(spot, Reason::OwnNotLinked, false))?;
            }
        } else {
            let mut out_of_range = false;
            let mut zero = false;
            let mut j = 0;
            while j < factor_count(program, i) {
                if factor_measure(program, i, j) >= program.measures.len() {
                    out_of_range = true;
                }
                if factor_exponent(program, i, j) == 0 {
                    zero = true;
                }
                j += 1;
            }
            if out_of_range {
                host.report(&mut out, report(spot, Reason::FactorOutOfRange, false))?;
            }
            if zero {
                host.report(&mut out, report(spot, Reason::FactorExponentZero, false))?;
            }
            let (ids, cycle) = reachable_measures(host, program, i, true)?;
            if cycle {
                host.report(&mut out, report(spot, Reason::MeasureCycle, false))?;
            }
            let d = dimension_from(host, program, i, ids)?;
            if d.is_empty() {
                host.report(&mut out, report(spot, Reason::DimensionEmpty, false))?;
            }
            if !wide_within(&d, 1024) {
                host.report(&mut out, report(spot, Reason::DimensionTooLarge, false))?;
            }
        }
    }
    Ok(out)
}

/// The names of the units of the table `t` of the definition `d` are distinct.
fn unit_names_distinct(program: &Program, d: usize, t: usize) -> bool {
    let n = program.definitions[d].tables[t].rows.len();
    let mut ok = true;
    let mut i = 0;
    while ok && i < n {
        let mut j = i + 1;
        while ok && j < n {
            ok = program.definitions[d].tables[t].rows[i].name
                != program.definitions[d].tables[t].rows[j].name;
            j += 1;
        }
        i += 1;
    }
    ok
}

/// Every label of the key of the definition `d` is a member of it.
fn key_members_exist(members: &KeyTable, program: &Program, d: usize) -> bool {
    let def = &program.definitions[d];
    let mut ok = true;
    let mut i = 0;
    while ok && i < def.key.len() {
        ok = members.get((d, def.key[i], 0)).is_some();
        i += 1;
    }
    ok
}

/// The reasons of the tables of the definition `d`: a table of a measure that the program has not, and
/// a table with a name twice.
fn table_reasons<M: ReportBuffer>(
    program: &Program,
    d: usize,
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let spot = Spot::Definition(d);
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        if program.definitions[d].tables[t].measure >= program.measures.len() {
            host.report(
                &mut out,
                report(spot, Reason::TableMeasureOutOfRange(t), false),
            )?;
        }
        if !unit_names_distinct(program, d, t) {
            host.report(&mut out, report(spot, Reason::DuplicateUnitName(t), false))?;
        }
        t += 1;
    }
    Ok(out)
}

/// `Program.ShapeFails` of the definition `d`.
fn definition_reasons<M: ReportBuffer>(
    members: &KeyTable,
    program: &Program,
    d: usize,
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let spot = Spot::Definition(d);
    if d < program.definitions.len() {
        if !distinct_labels(members, d, &program.definitions[d]) {
            host.report(&mut out, report(spot, Reason::DuplicateMemberLabel, false))?;
        }
        if !distinct_tables(&program.definitions[d]) {
            host.report(&mut out, report(spot, Reason::DuplicateTableMeasure, false))?;
        }
        out = table_reasons(program, d, (host, out))?;
        if !key_distinct(program, d) {
            host.report(&mut out, report(spot, Reason::DuplicateKeyLabel, false))?;
        }
        let members_exist = key_members_exist(members, program, d);
        if !members_exist {
            host.report(&mut out, report(spot, Reason::KeyMemberMissing, false))?;
        }
        if !program.definitions[d].key.is_empty()
            && members_exist
            && !key_shape(members, d, &program.definitions[d])
        {
            host.report(&mut out, report(spot, Reason::KeyNotPart, false))?;
        }
    }
    Ok(out)
}

/// A pending expression owns its lexical scope and its path from the root.
/// The flag records whether the name walk reaches the expression.
pub(crate) struct Pending {
    expr: usize,
    scope: Scope,
    path: Vec<usize>,
    alive: bool,
}

fn name_used<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    program: &Program,
    scope: &Scope,
    node: &Node,
) -> Result<bool, Stop> {
    match node {
        Node::Apply(f, _, args) => {
            Ok(*f < program.definitions.len() && arguments_given(members, program, *f, args))
        }
        _ => try_name_ok(host, members, program, scope, node),
    }
}

fn push_child<M: ReportBuffer>(
    host: &mut M,
    stack: &mut Vec<Pending>,
    from: usize,
    i: usize,
    part: usize,
    head: Option<Ty>,
    alive: bool,
) -> Result<(), Stop> {
    let scope = host.child_scope(&stack[from].scope, head)?;
    let path = host.child_path(&stack[from].path, i)?;
    host.pending(
        stack,
        Pending {
            expr: part,
            scope,
            path,
            alive,
        },
    )
}

/// Only a child that enters the queue needs its own scope.
fn enqueue_part<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    program: &Program,
    stack: &mut Vec<Pending>,
    at: usize,
    i: usize,
    child: usize,
) -> Result<(), Stop> {
    if host
        .infer(members, program, &stack[at].scope, None, child)?
        .is_none()
    {
        let alive = stack[at].alive;
        push_child(host, stack, at, i, child, None, alive)
    } else {
        Ok(())
    }
}

fn enqueue_parts<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    program: &Program,
    stack: &mut Vec<Pending>,
    at: usize,
    node: &Node,
) -> Result<(), Stop> {
    let length = part_len(node);
    let mut i = 0;
    while i < length {
        enqueue_part(host, members, program, stack, at, i, part(node, i))?;
        i += 1;
    }
    Ok(())
}

/// Follow the untyped parts of a pending expression in their lexical scopes.
/// A body is reachable only if the list operand establishes a binder type.
fn expand<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    program: &Program,
    stack: &mut Vec<Pending>,
    at: usize,
) -> Result<bool, Stop> {
    let before = stack.len();
    let alive = stack[at].alive;
    let node = &program.exprs.nodes[stack[at].expr];
    match body_op(node) {
        Some((l, b)) => match host.infer(members, program, &stack[at].scope, None, l)? {
            None => {
                push_child(host, stack, at, 0, l, None, alive)?;
            }
            Some(operand) => {
                if let Some(base) = list_element(Some(operand)) {
                    let head = Ty::Elem(base);
                    if host
                        .infer(members, program, &stack[at].scope, Some(&head), b)?
                        .is_none()
                    {
                        push_child(host, stack, at, 1, b, Some(head), alive)?;
                    }
                }
            }
        },
        None => {
            enqueue_parts(host, members, program, stack, at, node)?;
        }
    }
    Ok(stack.len() > before)
}

/// A leaf transfers its path once, after its secondary flag has been decided.
fn visit_pending<M: ReportBuffer>(
    members: &KeyTable,
    program: &Program,
    stack: &mut Vec<Pending>,
    next: usize,
    output: (&mut M, &mut Vec<(Vec<usize>, bool)>),
) -> Result<(), Stop> {
    let (host, found) = output;
    if !expand(host, members, program, stack, next)? {
        let node = &program.exprs.nodes[stack[next].expr];
        let secondary =
            stack[next].alive && !name_used(host, members, program, &stack[next].scope, node)?;
        let mut path = Vec::new();
        core::mem::swap(&mut path, &mut stack[next].path);
        host.failure(found, (path, secondary))
    } else {
        Ok(())
    }
}

/// `Typed.NoTypeAt` of the expression `root` of the definition `d`, which has no type: the paths of
/// the innermost sub-expressions with no type, with `Typed.SecondaryAt` of each. The stack lists the
/// sub-expressions that have no type, each once at its path, and `next` is the first not expanded.
fn no_type_paths<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    program: &Program,
    d: usize,
    root: usize,
) -> Result<Vec<(Vec<usize>, bool)>, Stop> {
    let mut found = Vec::new();
    let mut stack = Vec::new();
    host.pending(
        &mut stack,
        Pending {
            expr: root,
            scope: Scope {
                definition: d,
                binders: Vec::new(),
            },
            path: Vec::new(),
            alive: true,
        },
    )?;
    let mut next = 0;
    while next < stack.len() {
        visit_pending(members, program, &mut stack, next, (host, &mut found))?;
        next += 1;
    }
    Ok(found)
}

/// Each failure is consumed once, in discovery order. Its path becomes
/// the report payload or is dropped when a matching row already supplied it.
fn take_failure(failure: &mut (Vec<usize>, bool)) -> (Vec<usize>, bool) {
    let mut path = Vec::new();
    core::mem::swap(&mut path, &mut failure.0);
    (path, failure.1)
}

/// The report of the reasons `NoType` of the root, at the spot of a member: one for each path.
fn push_no_type<M: ReportBuffer>(
    members: &KeyTable,
    program: &Program,
    spot: Spot,
    d: usize,
    root: usize,
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let mut found = no_type_paths(host, members, program, d, root)?;
    let mut k = 0;
    while k < found.len() {
        let (path, secondary) = take_failure(&mut found[k]);
        host.report(&mut out, report(spot, Reason::NoType(path), secondary))?;
        k += 1;
    }
    Ok(out)
}

/// The member is `given` of its own label with no fallback, of the type of an instance.
fn is_open_instance(program: &Program, d: usize, mi: usize) -> bool {
    let mut open = false;
    let m = &program.definitions[d].members[mi];
    if let Node::Given(named, None) = &program.exprs.nodes[m.expr] {
        if *named == m.label {
            if let Ty::Elem(e) = &m.ty {
                open = is_instance(e);
            }
        }
    }
    open
}

/// `Program.MemberFails` of the member at the index `mi` of the definition `d`, clause 1 but for the
/// typing: the declared type is well formed, no member is a row, a member that is a list of rows is
/// a `given` of the definition itself with the empty list as its fallback.
fn declared_reasons<M: ReportBuffer>(
    program: &Program,
    spot: Spot,
    d: usize,
    mi: usize,
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let expr = program.definitions[d].members[mi].expr;
    let ty = &program.definitions[d].members[mi].ty;
    if !ty_wf(program, d, ty) {
        host.report(
            &mut out,
            report(spot, Reason::DeclaredTypeNotWellFormed, false),
        )?;
    }
    let bad_rows = match ty {
        Ty::Elem(Elem::Row(_)) => true,
        Ty::List(Elem::Row(r)) => !(*r == d && is_given_node(program, expr)),
        _ => false,
    };
    if bad_rows {
        host.report(&mut out, report(spot, Reason::RowMemberType, false))?;
    }
    if !row_fallback_ok(program, ty, expr) {
        host.report(&mut out, report(spot, Reason::RowFallbackNotEmpty, false))?;
    }
    Ok(out)
}

/// `Program.MemberFails` of the member at the index `mi` of the definition `d`, clause 1, the
/// typing of the expression with the declared type. The typer walks the tree of the expression, which
/// is as large as its evidence only where the evidence fits it (`Spot.RootFits`): elsewhere no
/// reason of the typing is found.
fn typed_reasons<M: ReportBuffer>(
    program: &Program,
    shared: &Shared,
    annotations: &Annotations,
    spot: Spot,
    d: usize,
    mi: usize,
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let expr = program.definitions[d].members[mi].expr;
    let ty = &program.definitions[d].members[mi].ty;
    if member_fits(program, annotations, shared, d, mi) {
        let scope = Scope {
            definition: d,
            binders: Vec::new(),
        };
        match host.infer(&shared.members, program, &scope, None, expr)? {
            Some(have) => {
                if !check_type(program, d, &have, ty) {
                    let wf = ty_wf(program, d, ty);
                    host.report(&mut out, report(spot, Reason::DeclaredTypeMismatch, !wf))?;
                }
            }
            None => {
                out = push_no_type(&shared.members, program, spot, d, expr, (host, out))?;
            }
        }
    }
    Ok(out)
}

fn given_whole(program: &Program, expr: usize, walk: &DefinitionWalk, mi: usize) -> bool {
    let occ = walk.at(mi);
    let mut whole = true;
    let mut i = 0;
    while whole && i < occ.len() {
        if is_given_node(program, occ[i].expr) {
            whole = occ[i].expr == expr;
        }
        i += 1;
    }
    whole
}

/// `Program.MemberFails` of the member at the index `mi` of the definition `d`, clause 5: a `given`
/// is the whole expression of the member whose label it names.
fn given_reasons<M: ReportBuffer>(
    program: &Program,
    shared: &Shared,
    spot: Spot,
    d: usize,
    mi: usize,
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let expr = program.definitions[d].members[mi].expr;
    let label = program.definitions[d].members[mi].label;
    if !given_whole(program, expr, &shared.occs[d].walk, mi) {
        host.report(&mut out, report(spot, Reason::GivenNotWhole, false))?;
    }
    let mismatch = match &program.exprs.nodes[expr] {
        Node::Given(named, _) => *named != label,
        _ => false,
    };
    if mismatch {
        host.report(&mut out, report(spot, Reason::GivenLabelMismatch, false))?;
    }
    Ok(out)
}

/// `Program.MemberFails` of the member at the index `mi` of the definition `d`, clause 6: an
/// instance with no fallback is bound by every application, and no request makes one.
fn instance_reasons<M: ReportBuffer>(
    program: &Program,
    shared: &Shared,
    spot: Spot,
    d: usize,
    mi: usize,
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let label = program.definitions[d].members[mi].label;
    let open_instance = is_open_instance(program, d, mi);
    if open_instance && !all_applications_bind(&shared.facts, d, label) {
        host.report(&mut out, report(spot, Reason::InstanceNotBound, false))?;
    }
    if open_instance && shared.facts.request_makes(program, d) {
        host.report(&mut out, report(spot, Reason::RequestMakesInstance, false))?;
    }
    Ok(out)
}

/// `Program.MemberFails` of the member at the index `mi` of the definition `d`, clause 7: the
/// member it is about is a member of the definition, and a `given` is about itself.
fn about_reasons<M: ReportBuffer>(
    program: &Program,
    shared: &Shared,
    spot: Spot,
    d: usize,
    mi: usize,
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let expr = program.definitions[d].members[mi].expr;
    let about = program.definitions[d].members[mi].about;
    let label = program.definitions[d].members[mi].label;
    if shared.members.get((d, about, 0)).is_none() {
        host.report(&mut out, report(spot, Reason::AboutMissing, false))?;
    }
    if is_given_node(program, expr) && about != label {
        host.report(&mut out, report(spot, Reason::GivenAboutOther, false))?;
    }
    Ok(out)
}

/// `Spot.Fails .typing (.member d l)`: the first member with the label, if there is one.
fn member_reasons<M: ReportBuffer>(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: Spot,
    d: usize,
    l: usize,
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    if d < program.definitions.len() {
        if let Some(mi) = shared.members.get((d, l, 0)) {
            out = declared_reasons(program, spot, d, mi, (host, out))?;
            if !row_arguments_ok(
                Some(&shared.members),
                Some(&shared.roots),
                program,
                annotations,
                &shared.occs[d].walk.entries,
                d,
                mi,
            ) {
                host.report(&mut out, report(spot, Reason::RowArguments, false))?;
            }
            out = typed_reasons(program, shared, annotations, spot, d, mi, (host, out))?;
            out = given_reasons(program, shared, spot, d, mi, (host, out))?;
            out = instance_reasons(program, shared, spot, d, mi, (host, out))?;
            out = about_reasons(program, shared, spot, d, mi, (host, out))?;
        }
    }
    Ok(out)
}

/// Resume the ordered scan at the first unread row. Repeated unit names
/// and repeated tables each contribute all of their matching rows.
pub(super) fn next_row(
    program: &Program,
    d: usize,
    unit: (usize, usize),
    cursor: (usize, usize),
) -> Option<(usize, usize)> {
    let (mut t, mut r) = cursor;
    while t < program.definitions[d].tables.len() {
        let table = &program.definitions[d].tables[t];
        if table.measure == unit.0 && r < table.rows.len() {
            if table.rows[r].name == unit.1 {
                return Some((t, r));
            }
            r += 1;
        } else {
            t += 1;
            r = 0;
        }
    }
    None
}

/// Some row has a size that has a type, and not the type of the sizes of the measure or one below it.
fn size_mismatch<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    program: &Program,
    d: usize,
    want: &Ty,
    unit: (usize, usize),
) -> Result<bool, Stop> {
    let scope = Scope {
        definition: d,
        binders: Vec::new(),
    };
    let mut found = false;
    let mut cursor = (0, 0);
    while let Some((t, r)) = next_row(program, d, unit, cursor) {
        let size = program.definitions[d].tables[t].rows[r].size;
        if let Some(have) = host.infer(members, program, &scope, None, size)? {
            if !check_type(program, d, &have, want) {
                found = true;
            }
        }
        cursor = (t, r + 1);
    }
    Ok(found)
}

/// The reasons `SizeNoType` of every row, each once, from `start` in `out`, with the flag of some row.
fn size_no_type<M: ReportBuffer>(
    members: &KeyTable,
    program: &Program,
    spot: Spot,
    d: usize,
    unit: (usize, usize),
    start: usize,
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let scope = Scope {
        definition: d,
        binders: Vec::new(),
    };
    let mut cursor = (0, 0);
    while let Some((t, r)) = next_row(program, d, unit, cursor) {
        let size = program.definitions[d].tables[t].rows[r].size;
        if host.infer(members, program, &scope, None, size)?.is_none() {
            let found = no_type_paths(host, members, program, d, size)?;
            out = size_failures(spot, start, (host, out), found)?;
        }
        cursor = (t, r + 1);
    }
    Ok(out)
}

/// Consume one row's failures before looking at the next row.
fn size_failures<M: ReportBuffer>(
    spot: Spot,
    start: usize,
    output: (&mut M, Vec<Report>),
    mut found: Vec<(Vec<usize>, bool)>,
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let mut j = 0;
    while j < found.len() {
        let (path, secondary) = take_failure(&mut found[j]);
        out = add_path((host, out), start, spot, path, secondary)?;
        j += 1;
    }
    Ok(out)
}

/// Appends the report of the reason `SizeNoType` of the path to `out`, unless `out` from `start` has
/// one of that path: then its flag is the or of both (`Spot.Secondary` asks for some row of the spot).
fn add_path<M: ReportBuffer>(
    output: (&mut M, Vec<Report>),
    start: usize,
    spot: Spot,
    path: Vec<usize>,
    secondary: bool,
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let mut found = false;
    let mut k = start;
    while !found && k < out.len() {
        let same = match &out[k].reason {
            Reason::SizeNoType(p) => same_ids(p, &path),
            _ => false,
        };
        if same {
            out[k].secondary = out[k].secondary || secondary;
            found = true;
        }
        k += 1;
    }
    if !found {
        host.report(&mut out, report(spot, Reason::SizeNoType(path), secondary))?;
    }
    Ok(out)
}

/// Some row has a size that is a number that is not greater than zero.
fn size_not_positive(program: &Program, d: usize, unit: (usize, usize)) -> bool {
    let mut found = false;
    let mut cursor = (0, 0);
    while let Some((t, r)) = next_row(program, d, unit, cursor) {
        let size = program.definitions[d].tables[t].rows[r].size;
        if !literal_positive(program, size) {
            found = true;
        }
        cursor = (t, r + 1);
    }
    found
}

/// Some row has a size that reads a `given`.
fn size_reads_given(
    program: &Program,
    walk: &DefinitionWalk,
    d: usize,
    unit: (usize, usize),
) -> bool {
    let mut found = false;
    let mut cursor = (0, 0);
    while let Some((t, r)) = next_row(program, d, unit, cursor) {
        if !crate::plan::premises::no_given(program, walk.row(&program.definitions[d], t, r)) {
            found = true;
        }
        cursor = (t, r + 1);
    }
    found
}

/// Some row has a size that is not a combination of the units of the factors `fs`.
fn size_not_combination(
    program: &Program,
    d: usize,
    fs: &[(usize, i64)],
    unit: (usize, usize),
) -> bool {
    let mut found = false;
    let mut cursor = (0, 0);
    while let Some((t, r)) = next_row(program, d, unit, cursor) {
        let size = program.definitions[d].tables[t].rows[r].size;
        if !factor_size(program, fs, size) {
            found = true;
        }
        cursor = (t, r + 1);
    }
    found
}

/// Some row of a unit of a derived measure has a size that is not a combination of the units of the
/// factors.
fn size_not_factor_form(program: &Program, d: usize, m: usize, unit: (usize, usize)) -> bool {
    let mut found = false;
    if m < program.measures.len() {
        if let MeasureDecl::Derived(fs) = &program.measures[m] {
            found = size_not_combination(program, d, fs, unit);
        }
    }
    found
}

/// `Spot.Fails .typing (.size d m u)`: the reasons of every row of every table of the measure with
/// the name, each once.
fn size_spot_reasons<M: ReportBuffer>(
    shared: &Shared,
    program: &Program,
    annotations: &Annotations,
    spot: Spot,
    place: (usize, usize, usize),
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let (d, m, u) = place;
    if d < program.definitions.len() {
        let unit = (m, u);
        let start = out.len();
        if sizes_fit(program, annotations, place, shared) {
            match try_size_ty(host, program, m)? {
                Some(want) => {
                    if size_mismatch(host, &shared.members, program, d, &want, unit)? {
                        let wf = ty_wf(program, d, &want);
                        host.report(&mut out, report(spot, Reason::SizeTypeMismatch, !wf))?;
                    }
                }
                None => {
                    panic!("BUG: the dimension of a measure has an exponent that no i64 holds")
                }
            }
            out = size_no_type(&shared.members, program, spot, d, unit, start, (host, out))?;
        }
        if size_not_positive(program, d, unit) {
            host.report(&mut out, report(spot, Reason::SizeNotPositive, false))?;
        }
        if size_reads_given(program, &shared.occs[d].walk, d, unit) {
            host.report(&mut out, report(spot, Reason::SizeReadsGiven, false))?;
        }
        if size_not_factor_form(program, d, m, unit) {
            host.report(&mut out, report(spot, Reason::SizeNotFactorForm, false))?;
        }
    }
    Ok(out)
}

/// Every reason of the kind `Typing` that holds at the spot, with its secondary flag, appended to
/// `out`.
pub(super) fn reasons<M: ReportBuffer>(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: Spot,
    out: Vec<Report>,
    host: &mut M,
) -> Result<Vec<Report>, Stop> {
    match spot {
        Spot::Program => program_reasons(program, (host, out)),
        Spot::Measure(i) => measure_reasons(program, i, (host, out)),
        Spot::Definition(d) => definition_reasons(&shared.members, program, d, (host, out)),
        Spot::Member(d, l) => member_reasons(program, annotations, shared, spot, d, l, (host, out)),
        Spot::Size(d, m, u) => {
            size_spot_reasons(shared, program, annotations, spot, (d, m, u), (host, out))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{add_path, take_failure, Reason, Rejection, Report, Spot};
    use crate::eval::storage::Stop;
    use crate::plan::tests::Reservations;

    #[test]
    fn typing_discovery_stops_at_the_first_denied_write() {
        use crate::ir::program::Node;
        use crate::ir::syntax::Op;
        let (mut program, annotations) = crate::plan::tests::base();
        let shared = crate::plan::Shared::new(&program, &annotations);
        let missing = program.exprs.intern(Node::Name(9));
        let root = program
            .exprs
            .intern(Node::Prim(Op::Add, vec![missing, missing]));
        let name = [16, 1, 1, 1, 1];
        let writes = [&[1][..], &name, &[1, 2], &name, &[1, 3], &[1, 2]].concat();
        for grants in 0..=writes.len() {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let result = super::no_type_paths(&mut host, &shared.members, &program, 0, root);
            if grants < writes.len() {
                assert!(matches!(result, Err(Stop::Refused)));
                assert_eq!(host.sizes, writes[..=grants]);
            } else {
                assert_eq!(result.unwrap(), [(vec![0], true), (vec![1], true)]);
                assert_eq!(host.sizes, writes);
            }
        }
    }

    #[test]
    fn nested_body_scopes_are_funded_before_paths_and_queue_slots() {
        use crate::ir::program::Node;
        use crate::ir::syntax::Elem;

        let (mut program, annotations) = crate::plan::tests::base();
        let list = program.exprs.intern(Node::List(vec![2], Elem::Number));
        let missing = program.exprs.intern(Node::Name(9));
        let inner = program.exprs.intern(Node::Map(list, missing));
        let root = program.exprs.intern(Node::Map(list, inner));
        let shared = crate::plan::Shared::new(&program, &annotations);
        let outer_list = [16, 1, 2, 1, 1, 1, 1, 1, 2, 2];
        let outer_body = [16, 1, 1, 2, 3, 1, 1, 1, 1, 1, 2, 2, 1, 2, 1, 3, 3, 1, 4, 4];
        let inner_list = [16, 1, 1, 2, 1, 1, 1, 1, 1, 2, 2];
        let inner_body = [16, 1, 2, 1, 1, 1, 1];
        let writes = [
            &[1][..],
            &outer_list,
            &outer_body,
            &[1, 1, 2],
            &inner_list,
            &inner_body,
            &[2, 2, 3],
            &[1],
        ]
        .concat();
        for grants in 0..=writes.len() {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let result = super::no_type_paths(&mut host, &shared.members, &program, 0, root);
            if grants < writes.len() {
                assert!(matches!(result, Err(Stop::Refused)));
                assert_eq!(host.sizes, writes[..=grants]);
            } else {
                assert_eq!(result.unwrap(), [(vec![1, 1], true)]);
                assert_eq!(host.sizes, writes);
            }
        }
    }

    #[test]
    fn unit_scan_keeps_duplicate_rows_in_table_order() {
        use crate::plan::typing::fixtures::{base, definition, table};
        let mut program = base();
        let mut owner = definition(Vec::new());
        owner.tables = vec![
            table(0, vec![(3, 0), (1, 0), (3, 0)]),
            table(1, vec![(3, 0)]),
            table(0, Vec::new()),
            table(0, vec![(3, 0)]),
        ];
        program.definitions.push(owner);
        let next = |cursor| super::next_row(&program, 0, (0, 3), cursor);
        assert_eq!(next((0, 0)), Some((0, 0)));
        assert_eq!(next((0, 1)), Some((0, 2)));
        assert_eq!(next((0, 3)), Some((3, 0)));
        assert_eq!(next((3, 1)), None);
        assert_eq!(super::next_row(&program, 0, (0, 2), (0, 0)), None);
    }

    #[test]
    fn both_size_scans_stop_at_each_refused_inference_buffer() {
        use crate::ir::syntax::{Elem, Ty};
        use crate::plan::typing::fixtures::table;
        let (mut program, annotations) = crate::plan::tests::base();
        let shared = crate::plan::Shared::new(&program, &annotations);
        program.definitions[0].tables = vec![table(0, vec![(3, 2), (1, 2), (3, 2)])];
        let members = &shared.members;
        let unit = (0, 3);
        let want = Ty::Elem(Elem::Boolean);
        let writes = [16, 1, 1, 1, 1].repeat(4);
        for grants in 0..=writes.len() {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let result = super::size_mismatch(&mut host, members, &program, 0, &want, unit)
                .and_then(|mismatch| {
                    assert!(mismatch);
                    super::size_no_type(
                        members,
                        &program,
                        Spot::Size(0, 0, 3),
                        0,
                        unit,
                        0,
                        (&mut host, Vec::new()),
                    )
                });
            if grants < writes.len() {
                assert!(matches!(result, Err(Stop::Refused)));
                assert_eq!(host.sizes, writes[..=grants]);
            } else {
                assert!(result.unwrap().is_empty());
                assert_eq!(host.sizes, writes);
            }
        }
    }

    #[test]
    fn size_failure_stops_at_the_first_unfunded_distinct_path() {
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: 1,
        };
        let found = vec![
            (vec![0], false),
            (vec![0], true),
            (vec![1], false),
            (vec![2], true),
        ];
        let result = super::size_failures(Spot::Size(2, 1, 0), 0, (&mut host, Vec::new()), found);
        assert!(matches!(result, Err(Stop::Refused)));
        assert_eq!(host.sizes, [1, 2]);
    }

    #[test]
    fn size_reports_reuse_the_first_rows_path_and_merge_flags() {
        let spot = Spot::Size(2, 1, 0);
        let mut rows = [(vec![1, 0], false), (vec![2], true), (vec![1, 0], true)];
        let first = rows[0].0.as_ptr();
        let second = rows[1].0.as_ptr();
        let mut reports = Vec::new();
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: 2,
        };
        for row in &mut rows {
            let (path, secondary) = take_failure(row);
            assert!(row.0.is_empty());
            reports = add_path((&mut host, reports), 0, spot, path, secondary).unwrap();
        }
        assert_eq!(host.sizes, [1, 2]);
        assert!(matches!(reports.as_slice(), [
            Report { spot: Spot::Size(2, 1, 0), rejection: Rejection::Typing,
                reason: Reason::SizeNoType(a), secondary: true },
            Report { spot: Spot::Size(2, 1, 0), rejection: Rejection::Typing,
                reason: Reason::SizeNoType(b), secondary: true },
        ] if a == &[1, 0] && b == &[2] && a.as_ptr() == first && b.as_ptr() == second));
    }
}
