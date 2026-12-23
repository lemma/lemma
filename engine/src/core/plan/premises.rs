//! The premises of kind `typing` of `Spot.Holds` that need the typing: `Program.MemberOk`,
//! `Program.SizeOk`, and what they read of the applications of a program (`Program.OpenTo`,
//! `Program.RequestRows`, `Program.RequestMakes`).

use crate::eval::storage::{reserve, Stop, Storage};
use crate::eval::table::KeyTable;
use crate::ir::annotations::Annotations;
use crate::ir::program::{Factor, MeasureDecl, Node, Program};
use crate::ir::syntax::{same_ty, Elem, Meas, Op, Ty};
use crate::math::rationals;
use crate::plan::measures::{declaration, try_dim};
use crate::plan::occurrences::{
    all_occurrences, applications, arguments_of, labels_of_arguments, occurrences, root_annotation,
    Application, Direct, Occurrence,
};
use crate::plan::reports::ReportBuffer;
use crate::plan::scope::sealed;
use crate::plan::types::{contains, is_instance, ty_wf};
use crate::plan::typing::{typed_with, Scope};
use crate::plan::{ann_rank, member_ann, size_ann};

/// `P.root < P.definitions.length` (`Spot.Holds .typing .program`).
pub fn program_root_ok(program: &Program) -> bool {
    program.root < program.definitions.len()
}

/// What the premises read of the applications of a program: the applications, whether each
/// definition is sealed (`Program.Sealed`), the labels each binds, and which members are open to
/// the request: `open[d][m]` holds when the member `m` of the
/// definition `d` is a `given` and `Program.OpenTo` holds of its label in `d`.
pub struct Facts {
    pub applications: Vec<Application>,
    pub sealed: Vec<bool>,
    pub acyclic: bool,
    labels: Vec<Vec<usize>>,
    open: Vec<Vec<bool>>,
}

/// Whether the expression of a node is a `given`.
pub(super) fn is_given_node(program: &Program, e: usize) -> bool {
    matches!(program.exprs.nodes[e], Node::Given(_, _))
}

/// Whether the member `m` of the definition `d` is a `given`.
fn is_given_member(program: &Program, d: usize, m: usize) -> bool {
    is_given_node(program, program.definitions[d].members[m].expr)
}

/// The definition `d` that a type is `list (inst {d})` or `list (row d)` of.
fn rows_of(t: &Ty) -> Option<usize> {
    let mut out = None;
    if let Ty::List(e) = t {
        match e {
            Elem::Inst(s) => {
                if s.len() == 1 {
                    out = Some(s[0]);
                }
            }
            Elem::Row(d) => out = Some(*d),
            _ => {}
        }
    }
    out
}

/// The member `label` of the definition `d` is open by `root` or `applied`: the definition is the
/// root, or an application of it does not bind the label.
fn open_directly(
    program: &Program,
    apps: &[Application],
    labels: &[Vec<usize>],
    d: usize,
    label: usize,
) -> bool {
    let mut open = d == program.root;
    let mut k = 0;
    while !open && k < apps.len() {
        open = apps[k].applied == d && !contains(&labels[k], label);
        k += 1;
    }
    open
}

/// `row`: open every member with a `given` of the definition `target`, if it is one. Whether
/// something was opened.
fn open_target(program: &Program, open: &mut [Vec<bool>], target: usize) -> bool {
    let mut changed = false;
    if target < program.definitions.len() {
        let mut t = 0;
        while t < program.definitions[target].members.len() {
            if is_given_member(program, target, t) && !open[target][t] {
                open[target][t] = true;
                changed = true;
            }
            t += 1;
        }
    }
    changed
}

/// One pass of `row` over every open member whose type is a list of rows. Whether something was
/// opened.
fn open_pass(program: &Program, open: &mut [Vec<bool>]) -> bool {
    let mut changed = false;
    let mut d = 0;
    while d < program.definitions.len() {
        let mut m = 0;
        while m < program.definitions[d].members.len() {
            if open[d][m] {
                if let Some(target) = rows_of(&program.definitions[d].members[m].ty) {
                    if open_target(program, open, target) {
                        changed = true;
                    }
                }
            }
            m += 1;
        }
        d += 1;
    }
    changed
}

/// A fresh table or row. An empty row never requests storage.
pub(crate) trait TableBuffer<T> {
    fn fresh(&mut self, count: usize) -> Result<Vec<T>, Stop>;
}

impl<T> TableBuffer<T> for Direct {
    fn fresh(&mut self, _: usize) -> Result<Vec<T>, Stop> {
        Ok(Vec::new())
    }
}

impl<T, M: Storage> TableBuffer<T> for M {
    fn fresh(&mut self, count: usize) -> Result<Vec<T>, Stop> {
        let mut row = Vec::new();
        reserve(self, &mut row, count)?;
        Ok(row)
    }
}

fn label_table<M: TableBuffer<Vec<usize>> + TableBuffer<usize>>(
    program: &Program,
    apps: &[Application],
    host: &mut M,
) -> Result<Vec<Vec<usize>>, Stop> {
    let labels = host.fresh(apps.len())?;
    label_rows(program, apps, labels, host)
}

fn label_rows<M: TableBuffer<usize>>(
    program: &Program,
    apps: &[Application],
    mut labels: Vec<Vec<usize>>,
    host: &mut M,
) -> Result<Vec<Vec<usize>>, Stop> {
    let mut a = 0;
    while a < apps.len() {
        let args = arguments_of(program, &apps[a]);
        let row = host.fresh(args.len())?;
        labels.push(labels_of_arguments(args, row));
        a += 1;
    }
    Ok(labels)
}

fn open_table<M: TableBuffer<Vec<bool>> + TableBuffer<bool>>(
    program: &Program,
    apps: &[Application],
    labels: &[Vec<usize>],
    host: &mut M,
) -> Result<Vec<Vec<bool>>, Stop> {
    let open = host.fresh(program.definitions.len())?;
    open_rows(program, apps, labels, open, host)
}

fn open_rows<M: TableBuffer<bool>>(
    program: &Program,
    apps: &[Application],
    labels: &[Vec<usize>],
    mut open: Vec<Vec<bool>>,
    host: &mut M,
) -> Result<Vec<Vec<bool>>, Stop> {
    let mut d = 0;
    while d < program.definitions.len() {
        let mut flags = host.fresh(program.definitions[d].members.len())?;
        let mut m = 0;
        while m < program.definitions[d].members.len() {
            let label = program.definitions[d].members[m].label;
            flags.push(
                is_given_member(program, d, m) && open_directly(program, apps, labels, d, label),
            );
            m += 1;
        }
        open.push(flags);
        d += 1;
    }
    Ok(open)
}

impl Facts {
    /// `Program.applications`, `Program.Sealed` of every definition (`sealed`) and `Program.OpenTo`,
    /// the latter as the least fixed point of its three constructors over the members with a
    /// `given`, the only members it is asked of.
    pub fn new(program: &Program, annotations: &Annotations) -> Facts {
        Self::from_applications(program, applications(program, annotations))
    }

    pub(super) fn from_applications(program: &Program, apps: Vec<Application>) -> Facts {
        match Self::build(program, apps, &mut Direct) {
            Ok(facts) => facts,
            Err(_) => panic!("BUG: direct table construction cannot refuse storage"),
        }
    }

    pub(super) fn build<
        M: TableBuffer<Vec<usize>> + TableBuffer<usize> + TableBuffer<Vec<bool>> + TableBuffer<bool>,
    >(
        program: &Program,
        apps: Vec<Application>,
        host: &mut M,
    ) -> Result<Facts, Stop> {
        let labels = label_table(program, &apps, host)?;
        let open = open_table(program, &apps, &labels, host)?;
        let (sealed, acyclic) = sealed(program, &apps, host)?;
        Ok(Self::from_tables(
            program, apps, labels, open, sealed, acyclic,
        ))
    }

    fn from_tables(
        program: &Program,
        apps: Vec<Application>,
        labels: Vec<Vec<usize>>,
        mut open: Vec<Vec<bool>>,
        sealed: Vec<bool>,
        acyclic: bool,
    ) -> Facts {
        let mut changed = true;
        while changed {
            changed = open_pass(program, &mut open);
        }
        Facts {
            applications: apps,
            sealed,
            acyclic,
            labels,
            open,
        }
    }

    /// The labels that the application `a` of `applications` binds.
    pub fn labels_of(&self, a: usize) -> &[usize] {
        &self.labels[a]
    }

    /// `Program.OpenTo A d l` for a member with a `given` of a definition.
    pub fn is_open(&self, program: &Program, d: usize, label: usize) -> bool {
        let mut open = false;
        if d < self.open.len() {
            let mut m = 0;
            while !open && m < self.open[d].len() {
                open = self.open[d][m] && program.definitions[d].members[m].label == label;
                m += 1;
            }
        }
        open
    }

    /// `Program.RequestRows A d`: a member with a `given` that is open to the request is a list of
    /// instances (or rows) of `d`.
    pub fn request_rows(&self, program: &Program, d: usize) -> bool {
        let mut found = false;
        let mut e = 0;
        while !found && e < self.open.len() {
            let mut m = 0;
            while !found && m < self.open[e].len() {
                if self.open[e][m] {
                    found = match rows_of(&program.definitions[e].members[m].ty) {
                        Some(x) => x == d,
                        None => false,
                    };
                }
                m += 1;
            }
            e += 1;
        }
        found
    }

    /// `Program.RequestMakes A d`: `d` is the root, or a request gives rows of it.
    pub fn request_makes(&self, program: &Program, d: usize) -> bool {
        d == program.root || self.request_rows(program, d)
    }
}

/// A member whose type is a list of rows has a fallback that is the empty list, if it has one
/// (the second part of clause 1 of `Program.MemberOk`).
pub(super) fn row_fallback_ok(program: &Program, ty: &Ty, expr: usize) -> bool {
    let mut ok = true;
    if let Ty::List(Elem::Row(_)) = ty {
        if let Node::Given(_, Some(fb)) = &program.exprs.nodes[expr] {
            ok = matches!(&program.exprs.nodes[*fb], Node::List(es, _) if es.is_empty());
        }
    }
    ok
}

/// Clause 1 of `Program.MemberOk` but for the typing: the type is well formed, no member is a
/// row, and a member that is a list of rows is a `given` of the definition itself.
fn declared_type_ok(program: &Program, d: usize, ty: &Ty, expr: usize) -> bool {
    let mut ok = ty_wf(program, d, ty) && !matches!(ty, Ty::Elem(Elem::Row(_)));
    if let Ty::List(Elem::Row(r)) = ty {
        ok = ok && *r == d && is_given_node(program, expr);
    }
    ok && row_fallback_ok(program, ty, expr)
}

/// Clause 5: a `given` is the whole expression of the member whose label it names.
fn given_placement_ok(program: &Program, annotations: &Annotations, d: usize, mi: usize) -> bool {
    let label = program.definitions[d].members[mi].label;
    let expr = program.definitions[d].members[mi].expr;
    let occ = occurrences(
        program,
        annotations,
        expr,
        member_ann(annotations, d, label),
    );
    let mut ok = true;
    let mut i = 0;
    while ok && i < occ.len() {
        if is_given_node(program, occ[i].expr) {
            ok = occ[i].expr == expr;
        }
        i += 1;
    }
    if let Node::Given(l, _) = &program.exprs.nodes[expr] {
        ok = ok && *l == label;
    }
    ok
}

/// Every application of the definition `d` binds the label.
pub(super) fn all_applications_bind(facts: &Facts, d: usize, label: usize) -> bool {
    let mut ok = true;
    let mut a = 0;
    while ok && a < facts.applications.len() {
        if facts.applications[a].applied == d {
            ok = contains(facts.labels_of(a), label);
        }
        a += 1;
    }
    ok
}

/// Clause 6: an instance with no fallback is bound by every application, and no request makes one.
fn instance_given_ok(program: &Program, facts: &Facts, d: usize, mi: usize) -> bool {
    let label = program.definitions[d].members[mi].label;
    let expr = program.definitions[d].members[mi].expr;
    let mut ok = true;
    if let Node::Given(l, None) = &program.exprs.nodes[expr] {
        if *l == label {
            if let Ty::Elem(e) = &program.definitions[d].members[mi].ty {
                if is_instance(e) {
                    ok = all_applications_bind(facts, d, label) && !facts.request_makes(program, d);
                }
            }
        }
    }
    ok
}

fn row_rank(annotations: &Annotations, roots: Option<&KeyTable>, d: usize, label: usize) -> usize {
    let a = match roots {
        Some(table) => root_annotation(annotations, table, d, label),
        None => member_ann(annotations, d, label),
    };
    ann_rank(annotations, a)
}

/// Equal-rank jumps must have one direction. An inherited argument
/// shortens the owner path, so no projection at that rank may go down.
fn descends_at(
    program: &Program,
    annotations: &Annotations,
    roots: Option<&KeyTable>,
    entries: &[Occurrence],
    rank: usize,
) -> bool {
    let mut found = false;
    let mut j = 0;
    while !found && j < entries.len() {
        let o = entries[j];
        if ann_rank(annotations, o.ann) == rank {
            if let Node::Project(_, label, defs, _) = &program.exprs.nodes[o.expr] {
                let mut k = 0;
                while !found && k < defs.len() {
                    found = row_rank(annotations, roots, defs[k], *label) == rank;
                    k += 1;
                }
            }
        }
        j += 1;
    }
    found
}

pub(super) fn row_arguments_ok(
    index: Option<&KeyTable>,
    roots: Option<&KeyTable>,
    program: &Program,
    annotations: &Annotations,
    entries: &[Occurrence],
    d: usize,
    mi: usize,
) -> bool {
    let list = &program.definitions[d].members[mi];
    let args = &list.row_arguments;
    if args.is_empty() {
        return true;
    }
    if !is_given_node(program, list.expr) {
        return false;
    }
    let row = match rows_of(&list.ty) {
        Some(r) => r,
        None => return false,
    };
    if row >= program.definitions.len() {
        return false;
    }
    let recursive = d == row && matches!(&list.ty, Ty::List(Elem::Row(_)));
    let mut i = 0;
    loop {
        if i >= args.len() {
            return true;
        }
        let (target, source) = args[i];
        if list.binds_before(target, i) || contains(&program.definitions[row].key, target) {
            return false;
        }
        let child = match declaration(index, program, row, target) {
            Some(m) => &program.definitions[row].members[m],
            None => return false,
        };
        let owner = match declaration(index, program, d, source) {
            Some(m) => &program.definitions[d].members[m],
            None => return false,
        };
        if !is_given_node(program, child.expr) || !same_ty(&owner.ty, &child.ty) {
            return false;
        }
        match &child.ty {
            Ty::Elem(e) | Ty::List(e) => {
                if is_instance(e) {
                    return false;
                }
            }
            Ty::Keyed(_, _) => return false,
        }
        let parent_rank = row_rank(annotations, roots, d, source);
        let child_rank = row_rank(annotations, roots, row, target);
        if parent_rank > child_rank
            || (parent_rank == child_rank
                && (!recursive || descends_at(program, annotations, roots, entries, parent_rank)))
        {
            return false;
        }
        i += 1;
    }
}

/// `Program.MemberOk A d m` for the member at the index `mi` of the definition `d`, with the
/// facts of the program.
pub fn member_ok_with(
    index: Option<&KeyTable>,
    program: &Program,
    annotations: &Annotations,
    facts: &Facts,
    d: usize,
    mi: usize,
) -> bool {
    let expr = program.definitions[d].members[mi].expr;
    let about = program.definitions[d].members[mi].about;
    let label = program.definitions[d].members[mi].label;
    let mut ok = declared_type_ok(program, d, &program.definitions[d].members[mi].ty, expr);
    if ok {
        let scope = Scope {
            definition: d,
            binders: Vec::new(),
        };
        ok = typed_with(
            index,
            program,
            &scope,
            expr,
            &program.definitions[d].members[mi].ty,
        );
    }
    if ok && !program.definitions[d].members[mi].row_arguments.is_empty() {
        let occs = all_occurrences(program, annotations);
        ok = row_arguments_ok(
            index,
            None,
            program,
            annotations,
            &occs[d].walk.entries,
            d,
            mi,
        );
    }
    ok = ok && given_placement_ok(program, annotations, d, mi);
    ok = ok && instance_given_ok(program, facts, d, mi);
    // 7. the member it is about is a member of the definition, and a `given` is about itself
    ok = ok && declaration(index, program, d, about).is_some();
    if is_given_node(program, expr) {
        ok = ok && about == label;
    }
    ok
}

/// `Program.MemberOk A d m` for the member at the index `mi` of the definition `d`.
pub fn member_ok(program: &Program, annotations: &Annotations, d: usize, mi: usize) -> bool {
    let facts = Facts::new(program, annotations);
    member_ok_with(None, program, annotations, &facts, d, mi)
}

/// `Program.sizeTy`: the type of the size of a unit of a measure: an amount of its dimension for
/// a derived measure, and a number otherwise. A derived measure whose dimension has an exponent
/// that an `i64` does not hold has a type that no expression of the Rust has: none.
pub fn size_ty(program: &Program, m: usize) -> Option<Ty> {
    match try_size_ty(&mut Direct, program, m) {
        Ok(value) => value,
        Err(_) => panic!("BUG: direct size type construction cannot refuse storage"),
    }
}

pub(super) fn try_size_ty<M: ReportBuffer>(
    host: &mut M,
    program: &Program,
    m: usize,
) -> Result<Option<Ty>, Stop> {
    let mut out = Some(Ty::Elem(Elem::Number));
    if m < program.measures.len() && matches!(program.measures[m], MeasureDecl::Derived(_)) {
        out = None;
        if let Some(d) = try_dim(host, program, m)? {
            out = Some(Ty::Elem(Elem::Measure(Meas::Dimension(d))));
        }
    }
    Ok(out)
}

/// Compare multiplicities in a unit and a declaration of equal length.
fn same_count(unit: &[Factor], declared: &[(usize, i64)], measure: usize, exponent: i64) -> bool {
    let mut actual = 0usize;
    let mut expected = 0usize;
    let mut j = 0;
    while j < unit.len() {
        if unit[j].measure == measure && unit[j].exponent == exponent {
            actual += 1;
        }
        if declared[j].0 == measure && declared[j].1 == exponent {
            expected += 1;
        }
        j += 1;
    }
    actual == expected
}

/// Equal lengths and equal multiplicities for every pair in the unit suffice
/// even if a declaration repeats a factor.
fn permutation(unit: &[Factor], declared: &[(usize, i64)]) -> bool {
    let mut ok = unit.len() == declared.len();
    let mut i = 0;
    while ok && i < unit.len() {
        ok = same_count(unit, declared, unit[i].measure, unit[i].exponent);
        i += 1;
    }
    ok
}

/// The second operand of an expression that is a product of two.
fn product_second(program: &Program, e: usize) -> Option<usize> {
    let mut out = None;
    if let Node::Prim(Op::Mul, es) = &program.exprs.nodes[e] {
        if es.len() == 2 {
            out = Some(es[1]);
        }
    }
    out
}

/// `Program.FactorSize fs e`: the unit `unit fs'` of factors that are those of `fs` in some order,
/// or a number times it.
pub(super) fn factor_size(program: &Program, fs: &[(usize, i64)], e: usize) -> bool {
    let index = match product_second(program, e) {
        Some(second) => second,
        None => e,
    };
    match &program.exprs.nodes[index] {
        Node::Unit(unit) => permutation(unit, fs),
        _ => false,
    }
}

/// The size is a number literal that is greater than zero, if it is a literal.
pub(super) fn literal_positive(program: &Program, e: usize) -> bool {
    let mut ok = true;
    if let Node::Number(q) = &program.exprs.nodes[e] {
        ok = !rationals::is_zero(q) && !rationals::is_negative(q);
    }
    ok
}

/// The size reads no `given`.
pub(super) fn reads_no_given(
    program: &Program,
    annotations: &Annotations,
    d: usize,
    t: usize,
    row: usize,
) -> bool {
    let measure = program.definitions[d].tables[t].measure;
    let name = program.definitions[d].tables[t].rows[row].name;
    let size = program.definitions[d].tables[t].rows[row].size;
    let occ = occurrences(
        program,
        annotations,
        size,
        size_ann(annotations, d, measure, name),
    );
    no_given(program, &occ)
}

pub(super) fn no_given(program: &Program, occ: &[crate::plan::occurrences::Occurrence]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < occ.len() {
        ok = !is_given_node(program, occ[i].expr);
        i += 1;
    }
    ok
}

/// The size has the type of the sizes of its measure.
fn size_typed(index: Option<&KeyTable>, program: &Program, d: usize, t: usize, row: usize) -> bool {
    let size = program.definitions[d].tables[t].rows[row].size;
    match size_ty(program, program.definitions[d].tables[t].measure) {
        Some(ty) => {
            let scope = Scope {
                definition: d,
                binders: Vec::new(),
            };
            typed_with(index, program, &scope, size, &ty)
        }
        None => false,
    }
}

/// `Program.SizeOk A d t r` for the row `row` of the table `table` of the definition `d`.
pub fn size_ok(
    program: &Program,
    annotations: &Annotations,
    d: usize,
    table: usize,
    row: usize,
) -> bool {
    size_ok_with(None, program, annotations, d, table, row)
}

pub(super) fn size_ok_with(
    index: Option<&KeyTable>,
    program: &Program,
    annotations: &Annotations,
    d: usize,
    table: usize,
    row: usize,
) -> bool {
    let size = program.definitions[d].tables[table].rows[row].size;
    let mut ok = size_typed(index, program, d, table, row);
    ok = ok && literal_positive(program, size);
    ok = ok && reads_no_given(program, annotations, d, table, row);
    let measure = program.definitions[d].tables[table].measure;
    if measure < program.measures.len() {
        if let MeasureDecl::Derived(fs) = &program.measures[measure] {
            ok = ok && factor_size(program, fs, size);
        }
    }
    ok
}

#[cfg(test)]
mod tests;
