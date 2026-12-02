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

use crate::ir::annotations::Annotations;
use crate::ir::program::{MeasureDecl, Node, Program};
use crate::ir::syntax::{same_ids, Elem, Ty};
use crate::plan::bound::{counts, LARGEST};
use crate::plan::measures::{
    dim_wide, distinct_labels, distinct_tables, factor_count, factor_exponent, factor_measure,
    find_member, is_own, key_parts, linked, made_of_itself, only_last_range, wide_within,
};
use crate::plan::occurrences::{body_op, node_parts, occurrences};
use crate::plan::premises::{
    all_applications_bind, factor_size, is_given_node, literal_positive, program_root_ok,
    reads_no_given, row_fallback_ok, size_ty,
};
use crate::plan::reports::{Reason, Rejection, Report, Spot};
use crate::plan::scope::{arguments_given, fits, name_ok};
use crate::plan::types::{clone_ty, inst_defs, ty_wf};
use crate::plan::typing::{least_type, Scope, Typer};
use crate::plan::{member_ann, size_ann, Shared};

/// A report of the kind `Typing`.
fn report(spot: Spot, reason: Reason, secondary: bool) -> Report {
    Report {
        spot,
        rejection: Rejection::Typing,
        reason,
        secondary,
    }
}

/// The program has more occurrences than `largest`: of expressions and scopes, or of list operators
/// with a body (`Program.TooManyOccurrences`). Of such a program the reasons that carry a path in an
/// expression are not reported.
fn too_many_occurrences(program: &Program, shared: &Shared) -> bool {
    let (expressions, scopes) = counts(program, &shared.occs);
    expressions > LARGEST as u128 || scopes > LARGEST as u128
}

/// `Spot.Fails .typing .program`.
fn program_reasons(program: &Program, out: &mut Vec<Report>) {
    if !program_root_ok(program) {
        out.push(report(Spot::Program, Reason::RootOutOfRange, false));
    }
}

/// `Program.MeasureFails` of the measure `i`.
fn measure_reasons(program: &Program, i: usize, out: &mut Vec<Report>) {
    let spot = Spot::Measure(i);
    if i < program.measures.len() {
        if is_own(program, i) {
            if !linked(program, i) {
                out.push(report(spot, Reason::OwnNotLinked, false));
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
                out.push(report(spot, Reason::FactorOutOfRange, false));
            }
            if zero {
                out.push(report(spot, Reason::FactorExponentZero, false));
            }
            if made_of_itself(program, i) {
                out.push(report(spot, Reason::MeasureCycle, false));
            }
            let d = dim_wide(program, i);
            if d.is_empty() {
                out.push(report(spot, Reason::DimensionEmpty, false));
            }
            if !wide_within(&d, 1024) {
                out.push(report(spot, Reason::DimensionTooLarge, false));
            }
        }
    }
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

/// The key of the definition `d` has no label twice.
fn key_distinct(program: &Program, d: usize) -> bool {
    let key = &program.definitions[d].key;
    let mut ok = true;
    let mut i = 0;
    while ok && i < key.len() {
        let mut j = i + 1;
        while ok && j < key.len() {
            ok = key[i] != key[j];
            j += 1;
        }
        i += 1;
    }
    ok
}

/// Every label of the key of the definition `d` is a member of it.
fn key_members_exist(program: &Program, d: usize) -> bool {
    let def = &program.definitions[d];
    let mut ok = true;
    let mut i = 0;
    while ok && i < def.key.len() {
        ok = find_member(def, def.key[i]).is_some();
        i += 1;
    }
    ok
}

/// The reasons of the tables of the definition `d`: a table of a measure that the program has not, and
/// a table with a name twice.
fn table_reasons(program: &Program, d: usize, out: &mut Vec<Report>) {
    let spot = Spot::Definition(d);
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        if program.definitions[d].tables[t].measure >= program.measures.len() {
            out.push(report(spot, Reason::TableMeasureOutOfRange(t), false));
        }
        if !unit_names_distinct(program, d, t) {
            out.push(report(spot, Reason::DuplicateUnitName(t), false));
        }
        t += 1;
    }
}

/// `Program.ShapeFails` of the definition `d`.
fn definition_reasons(program: &Program, d: usize, out: &mut Vec<Report>) {
    let spot = Spot::Definition(d);
    if d < program.definitions.len() {
        if !distinct_labels(&program.definitions[d]) {
            out.push(report(spot, Reason::DuplicateMemberLabel, false));
        }
        if !distinct_tables(&program.definitions[d]) {
            out.push(report(spot, Reason::DuplicateTableMeasure, false));
        }
        table_reasons(program, d, out);
        if !key_distinct(program, d) {
            out.push(report(spot, Reason::DuplicateKeyLabel, false));
        }
        let members_exist = key_members_exist(program, d);
        if !members_exist {
            out.push(report(spot, Reason::KeyMemberMissing, false));
        }
        if !program.definitions[d].key.is_empty() && members_exist {
            match key_parts(&program.definitions[d]) {
                None => out.push(report(spot, Reason::KeyNotPart, false)),
                Some(ps) => {
                    if !only_last_range(&ps) {
                        out.push(report(spot, Reason::KeyPartRange, false));
                    }
                }
            }
        }
    }
}

/// A walk of the typing that has not ended: an expression, the binders of its scope (the nearest
/// first), its path from the root, and whether the walk of the names (`Program.NameStep`) reaches it.
struct Pending {
    expr: usize,
    binders: Vec<Ty>,
    path: Vec<usize>,
    alive: bool,
}

/// A copy of the binders of a scope.
fn copy_binders(binders: &[Ty]) -> Vec<Ty> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < binders.len() {
        out.push(clone_ty(&binders[i]));
        i += 1;
    }
    out
}

/// `Program.NameUsed` of an expression in the scope of the definition `d` with these binders.
fn name_used(program: &Program, d: usize, binders: &[Ty], node: &Node) -> bool {
    match node {
        Node::Apply(f, _, args) => {
            *f < program.definitions.len() && arguments_given(program, *f, args)
        }
        _ => {
            let scope = Scope {
                definition: d,
                binders: copy_binders(binders),
            };
            name_ok(program, &scope, node)
        }
    }
}

/// The part `part` at the index `i` of the pending expression `from`, with the binders of its scope,
/// pushed on the stack.
fn push_child(
    stack: &mut Vec<Pending>,
    from: usize,
    i: usize,
    part: usize,
    binders: Vec<Ty>,
    alive: bool,
) {
    let mut path = stack[from].path.to_vec();
    path.push(i);
    stack.push(Pending {
        expr: part,
        binders,
        path,
        alive,
    });
}

/// Pushes the parts of the pending expression `at`, which has no type, that have none in the scope
/// of the part (`Program.TypeStep`: the body of a list operator in the scope with a binder of the
/// least element type of its operand, `Typed.LeastElem`). Whether it pushed any.
fn expand(program: &Program, typer: &Typer, d: usize, stack: &mut Vec<Pending>, at: usize) -> bool {
    let before = stack.len();
    let alive = stack[at].alive;
    let node = &program.exprs.nodes[stack[at].expr];
    let scope = Scope {
        definition: d,
        binders: copy_binders(&stack[at].binders),
    };
    match body_op(node) {
        Some((l, b)) => match least_type(program, &scope, l) {
            None => {
                let binders = copy_binders(&stack[at].binders);
                push_child(stack, at, 0, l, binders, alive);
            }
            Some(operand) => {
                if let Some(base) = typer.list_base(program, &operand) {
                    let mut inner = Vec::new();
                    inner.push(Ty::Elem(base));
                    let mut k = 0;
                    while k < stack[at].binders.len() {
                        inner.push(clone_ty(&stack[at].binders[k]));
                        k += 1;
                    }
                    let inner_scope = Scope {
                        definition: d,
                        binders: copy_binders(&inner),
                    };
                    if least_type(program, &inner_scope, b).is_none() {
                        push_child(stack, at, 1, b, inner, alive);
                    }
                }
            }
        },
        None => {
            let parts = node_parts(node);
            let mut i = 0;
            while i < parts.len() {
                if least_type(program, &scope, parts[i]).is_none() {
                    let binders = copy_binders(&stack[at].binders);
                    push_child(stack, at, i, parts[i], binders, alive);
                }
                i += 1;
            }
        }
    }
    stack.len() > before
}

/// `Typed.NoTypeAt` of the expression `root` of the definition `d`, which has no type: the paths of
/// the innermost sub-expressions with no type, with `Typed.SecondaryAt` of each. The stack lists the
/// sub-expressions that have no type, each once at its path, and `next` is the first not expanded.
fn no_type_paths(program: &Program, d: usize, root: usize) -> Vec<(Vec<usize>, bool)> {
    let typer = Typer::new(program, d);
    let mut found = Vec::new();
    let mut stack = Vec::new();
    stack.push(Pending {
        expr: root,
        binders: Vec::new(),
        path: Vec::new(),
        alive: true,
    });
    let mut next = 0;
    while next < stack.len() {
        if !expand(program, &typer, d, &mut stack, next) {
            let node = &program.exprs.nodes[stack[next].expr];
            let secondary = stack[next].alive && !name_used(program, d, &stack[next].binders, node);
            found.push((stack[next].path.to_vec(), secondary));
        }
        next += 1;
    }
    found
}

/// The report of the reasons `NoType` of the root, at the spot of a member: one for each path.
fn push_no_type(program: &Program, spot: Spot, d: usize, root: usize, out: &mut Vec<Report>) {
    let found = no_type_paths(program, d, root);
    let mut k = 0;
    while k < found.len() {
        out.push(report(
            spot,
            Reason::NoType(found[k].0.to_vec()),
            found[k].1,
        ));
        k += 1;
    }
}

/// The member is `given` of its own label with no fallback, of the type of an instance.
fn is_open_instance(program: &Program, d: usize, mi: usize) -> bool {
    let mut open = false;
    let m = &program.definitions[d].members[mi];
    if let Node::Given(named, None) = &program.exprs.nodes[m.expr] {
        if *named == m.label {
            if let Ty::Elem(e) = &m.ty {
                open = inst_defs(e).is_some();
            }
        }
    }
    open
}

/// `Program.MemberFails` of the member at the index `mi` of the definition `d`, clause 1 but for the
/// typing: the declared type is well formed, no member is a row, a member that is a list of rows is
/// a `given` of the definition itself with the empty list as its fallback.
fn declared_reasons(program: &Program, spot: Spot, d: usize, mi: usize, out: &mut Vec<Report>) {
    let expr = program.definitions[d].members[mi].expr;
    let ty = &program.definitions[d].members[mi].ty;
    if !ty_wf(program, d, ty) {
        out.push(report(spot, Reason::DeclaredTypeNotWellFormed, false));
    }
    let bad_rows = match ty {
        Ty::Elem(Elem::Row(_)) => true,
        Ty::List(Elem::Row(r)) => !(*r == d && is_given_node(program, expr)),
        _ => false,
    };
    if bad_rows {
        out.push(report(spot, Reason::RowMemberType, false));
    }
    if !row_fallback_ok(program, ty, expr) {
        out.push(report(spot, Reason::RowFallbackNotEmpty, false));
    }
}

/// `Program.MemberFails` of the member at the index `mi` of the definition `d`, clause 1, the
/// typing of the expression with the declared type. The typer walks the tree of the expression, which
/// is as large as its evidence only where the evidence fits it (`Spot.RootFits`): elsewhere no
/// reason of the typing is found.
fn typed_reasons(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: Spot,
    d: usize,
    mi: usize,
    out: &mut Vec<Report>,
) {
    let expr = program.definitions[d].members[mi].expr;
    let label = program.definitions[d].members[mi].label;
    let ty = &program.definitions[d].members[mi].ty;
    if fits(
        program,
        annotations,
        expr,
        member_ann(annotations, d, label),
    ) {
        let scope = Scope {
            definition: d,
            binders: Vec::new(),
        };
        match least_type(program, &scope, expr) {
            Some(have) => {
                let typer = Typer::new(program, d);
                if !typer.check(program, &have, ty) {
                    let wf = ty_wf(program, d, ty);
                    out.push(report(spot, Reason::DeclaredTypeMismatch, !wf));
                }
            }
            None => {
                if !too_many_occurrences(program, shared) {
                    push_no_type(program, spot, d, expr, out);
                }
            }
        }
    }
}

/// `Program.MemberFails` of the member at the index `mi` of the definition `d`, clause 5: a `given`
/// is the whole expression of the member whose label it names.
fn given_reasons(
    program: &Program,
    annotations: &Annotations,
    spot: Spot,
    d: usize,
    mi: usize,
    out: &mut Vec<Report>,
) {
    let expr = program.definitions[d].members[mi].expr;
    let label = program.definitions[d].members[mi].label;
    let occ = occurrences(
        program,
        annotations,
        0,
        expr,
        member_ann(annotations, d, label),
    );
    let mut whole = true;
    let mut i = 0;
    while whole && i < occ.len() {
        if is_given_node(program, occ[i].expr) {
            whole = occ[i].expr == expr;
        }
        i += 1;
    }
    if !whole {
        out.push(report(spot, Reason::GivenNotWhole, false));
    }
    let mismatch = match &program.exprs.nodes[expr] {
        Node::Given(named, _) => *named != label,
        _ => false,
    };
    if mismatch {
        out.push(report(spot, Reason::GivenLabelMismatch, false));
    }
}

/// `Program.MemberFails` of the member at the index `mi` of the definition `d`, clause 6: an
/// instance with no fallback is bound by every application, and no request makes one.
fn instance_reasons(
    program: &Program,
    shared: &Shared,
    spot: Spot,
    d: usize,
    mi: usize,
    out: &mut Vec<Report>,
) {
    let label = program.definitions[d].members[mi].label;
    let open_instance = is_open_instance(program, d, mi);
    if open_instance && !all_applications_bind(&shared.facts, d, label) {
        out.push(report(spot, Reason::InstanceNotBound, false));
    }
    if open_instance && shared.facts.request_makes(program, d) {
        out.push(report(spot, Reason::RequestMakesInstance, false));
    }
}

/// `Program.MemberFails` of the member at the index `mi` of the definition `d`, clause 7: the
/// member it is about is a member of the definition, and a `given` is about itself.
fn about_reasons(program: &Program, spot: Spot, d: usize, mi: usize, out: &mut Vec<Report>) {
    let expr = program.definitions[d].members[mi].expr;
    let about = program.definitions[d].members[mi].about;
    let label = program.definitions[d].members[mi].label;
    if find_member(&program.definitions[d], about).is_none() {
        out.push(report(spot, Reason::AboutMissing, false));
    }
    if is_given_node(program, expr) && about != label {
        out.push(report(spot, Reason::GivenAboutOther, false));
    }
}

/// `Spot.Fails .typing (.member d l)`: the first member with the label, if there is one.
fn member_reasons(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: Spot,
    d: usize,
    l: usize,
    out: &mut Vec<Report>,
) {
    if d < program.definitions.len() {
        if let Some(mi) = find_member(&program.definitions[d], l) {
            declared_reasons(program, spot, d, mi, out);
            typed_reasons(program, annotations, shared, spot, d, mi, out);
            given_reasons(program, annotations, spot, d, mi, out);
            instance_reasons(program, shared, spot, d, mi, out);
            about_reasons(program, spot, d, mi, out);
        }
    }
}

/// The rows of the tables of the measure `m` of the definition `d` that have the name `u`, as the
/// index of the table and of the row, in order.
pub(super) fn matching_rows(
    program: &Program,
    d: usize,
    m: usize,
    u: usize,
) -> Vec<(usize, usize)> {
    let mut rows = Vec::new();
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        if program.definitions[d].tables[t].measure == m {
            let mut r = 0;
            while r < program.definitions[d].tables[t].rows.len() {
                if program.definitions[d].tables[t].rows[r].name == u {
                    rows.push((t, r));
                }
                r += 1;
            }
        }
        t += 1;
    }
    rows
}

/// `Spot.RootFits` of the size of the unit `u` of the measure `m` of the definition `d`: the evidence
/// fits the size of every row with that measure and name.
pub(super) fn rows_fit(
    program: &Program,
    annotations: &Annotations,
    d: usize,
    m: usize,
    u: usize,
    rows: &[(usize, usize)],
) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < rows.len() {
        let size = program.definitions[d].tables[rows[k].0].rows[rows[k].1].size;
        ok = ok && fits(program, annotations, size, size_ann(annotations, d, m, u));
        k += 1;
    }
    ok
}

/// Some row has a size that has a type, and not the type of the sizes of the measure or one below it.
fn size_mismatch(program: &Program, d: usize, want: &Ty, rows: &[(usize, usize)]) -> bool {
    let typer = Typer::new(program, d);
    let scope = Scope {
        definition: d,
        binders: Vec::new(),
    };
    let mut found = false;
    let mut k = 0;
    while k < rows.len() {
        let size = program.definitions[d].tables[rows[k].0].rows[rows[k].1].size;
        if let Some(have) = least_type(program, &scope, size) {
            if !typer.check(program, &have, want) {
                found = true;
            }
        }
        k += 1;
    }
    found
}

/// The reasons `SizeNoType` of every row, each once, from `start` in `out`, with the flag of some row.
fn size_no_type(
    program: &Program,
    shared: &Shared,
    spot: Spot,
    d: usize,
    rows: &[(usize, usize)],
    start: usize,
    out: &mut Vec<Report>,
) {
    let scope = Scope {
        definition: d,
        binders: Vec::new(),
    };
    let mut k = 0;
    while k < rows.len() {
        let size = program.definitions[d].tables[rows[k].0].rows[rows[k].1].size;
        if least_type(program, &scope, size).is_none() && !too_many_occurrences(program, shared) {
            let found = no_type_paths(program, d, size);
            let mut j = 0;
            while j < found.len() {
                add_path(out, start, spot, found[j].0.to_vec(), found[j].1);
                j += 1;
            }
        }
        k += 1;
    }
}

/// Appends the report of the reason `SizeNoType` of the path to `out`, unless `out` from `start` has
/// one of that path: then its flag is the or of both (`Spot.Secondary` asks for some row of the spot).
fn add_path(out: &mut Vec<Report>, start: usize, spot: Spot, path: Vec<usize>, secondary: bool) {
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
        out.push(report(spot, Reason::SizeNoType(path), secondary));
    }
}

/// Some row has a size that is a number that is not greater than zero.
fn size_not_positive(program: &Program, d: usize, rows: &[(usize, usize)]) -> bool {
    let mut found = false;
    let mut k = 0;
    while k < rows.len() {
        let size = program.definitions[d].tables[rows[k].0].rows[rows[k].1].size;
        if !literal_positive(program, size) {
            found = true;
        }
        k += 1;
    }
    found
}

/// Some row has a size that reads a `given`.
fn size_reads_given(
    program: &Program,
    annotations: &Annotations,
    d: usize,
    rows: &[(usize, usize)],
) -> bool {
    let mut found = false;
    let mut k = 0;
    while k < rows.len() {
        if !reads_no_given(program, annotations, d, rows[k].0, rows[k].1) {
            found = true;
        }
        k += 1;
    }
    found
}

/// Some row has a size that is not a combination of the units of the factors `fs`.
fn size_not_combination(
    program: &Program,
    d: usize,
    fs: &[(usize, i64)],
    rows: &[(usize, usize)],
) -> bool {
    let mut found = false;
    let mut k = 0;
    while k < rows.len() {
        let size = program.definitions[d].tables[rows[k].0].rows[rows[k].1].size;
        if !factor_size(program, fs, size) {
            found = true;
        }
        k += 1;
    }
    found
}

/// Some row of a unit of a derived measure has a size that is not a combination of the units of the
/// factors.
fn size_not_factor_form(program: &Program, d: usize, m: usize, rows: &[(usize, usize)]) -> bool {
    let mut found = false;
    if m < program.measures.len() {
        if let MeasureDecl::Derived(fs) = &program.measures[m] {
            found = size_not_combination(program, d, fs, rows);
        }
    }
    found
}

/// `Spot.Fails .typing (.size d m u)`: the reasons of every row of every table of the measure with
/// the name, each once.
fn size_spot_reasons(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: Spot,
    place: (usize, usize, usize),
    out: &mut Vec<Report>,
) {
    let (d, m, u) = place;
    if d < program.definitions.len() {
        let rows = matching_rows(program, d, m, u);
        let start = out.len();
        if rows_fit(program, annotations, d, m, u, &rows) {
            match size_ty(program, m) {
                Some(want) => {
                    if size_mismatch(program, d, &want, &rows) {
                        let wf = ty_wf(program, d, &want);
                        out.push(report(spot, Reason::SizeTypeMismatch, !wf));
                    }
                }
                None => {
                    panic!("BUG: the dimension of a measure has an exponent that no i64 holds")
                }
            }
            size_no_type(program, shared, spot, d, &rows, start, out);
        }
        if size_not_positive(program, d, &rows) {
            out.push(report(spot, Reason::SizeNotPositive, false));
        }
        if size_reads_given(program, annotations, d, &rows) {
            out.push(report(spot, Reason::SizeReadsGiven, false));
        }
        if size_not_factor_form(program, d, m, &rows) {
            out.push(report(spot, Reason::SizeNotFactorForm, false));
        }
    }
}

/// Every reason of the kind `Typing` that holds at the spot, with its secondary flag, appended to
/// `out`.
pub(super) fn reasons(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: Spot,
    mut out: Vec<Report>,
) -> Vec<Report> {
    match spot {
        Spot::Program => program_reasons(program, &mut out),
        Spot::Measure(i) => measure_reasons(program, i, &mut out),
        Spot::Definition(d) => definition_reasons(program, d, &mut out),
        Spot::Member(d, l) => member_reasons(program, annotations, shared, spot, d, l, &mut out),
        Spot::Size(d, m, u) => {
            size_spot_reasons(program, annotations, shared, spot, (d, m, u), &mut out)
        }
    }
    out
}
