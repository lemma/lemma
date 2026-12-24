//! `plan` (`Functions.plan` of `engine/verification/lean/Specification/Ir/Theorems.lean`):
//! the premises of a program and its evidence, decided, and the reports of the premises that fail.
//!
//! The evidence is an input: `Annotations` holds trees by node id, and a member or a unit that no
//! root names has the annotation `Ann.node 0 0 []` (`AnnRef::Default`). A node has parts that
//! are earlier nodes of the table; a part that is not is a bug of whoever built the table.

pub mod admission;
mod input_lists;
pub use input_lists::{missing_list_fallback, try_missing_list_fallback};
pub mod measures;
pub mod occurrences;
pub mod premises;
pub mod ranking;
pub(crate) mod ranking_reasons;
pub mod reasons;
pub mod reports;
pub mod room;
pub mod scope;
pub(crate) mod scope_reasons;
pub mod types;
pub mod typing;
pub(crate) mod typing_reasons;

use crate::eval::context::{declaration_count, index_declarations, index_members};
use crate::eval::storage::{reserve, Stop, Storage};
use crate::eval::table::KeyTable;
use crate::ir::annotations::Annotations;
use crate::ir::program::Program;
use crate::plan::measures::{shape_ok, try_measure_ok};
use crate::plan::occurrences::{
    all_occurrences, application_count, applications_of, collect, root_annotation, Application,
    CheckedWalk, Direct,
};
use crate::plan::premises::{member_ok_with, program_root_ok, size_ok_with, Facts};
use crate::plan::ranking::ranked;
use crate::plan::reasons::{ranking_reasons, scope_reasons, typing_reasons};
use crate::plan::reports::{Rejection, Report, ReportBuffer, Spot};
use crate::plan::scope::scope_ok;

/// An annotation (`Ann`): a node of the table, or the one that the evidence gives no tree for,
/// which has rank and layer zero and no parts.
#[derive(Clone, Copy)]
pub enum AnnRef {
    Default,
    Node(usize),
}

/// `Ann.rank`.
pub fn ann_rank(ann: &Annotations, a: AnnRef) -> usize {
    match a {
        AnnRef::Default => 0,
        AnnRef::Node(i) => ann.nodes[i].rank,
    }
}

/// `Ann.layer`.
pub fn ann_layer(ann: &Annotations, a: AnnRef) -> usize {
    match a {
        AnnRef::Default => 0,
        AnnRef::Node(i) => ann.nodes[i].layer,
    }
}

/// The number of `Ann.parts`.
pub fn ann_parts_len(ann: &Annotations, a: AnnRef) -> usize {
    match a {
        AnnRef::Default => 0,
        AnnRef::Node(i) => ann.nodes[i].parts.len(),
    }
}

/// The `i`th of `Ann.parts`, which the annotation must have.
pub fn ann_part(ann: &Annotations, a: AnnRef, i: usize) -> AnnRef {
    match a {
        AnnRef::Default => panic!("BUG: the default annotation has no parts"),
        AnnRef::Node(n) => {
            let p = ann.nodes[n].parts[i];
            if p >= n {
                panic!("BUG: a part of an annotation is not an earlier node");
            }
            AnnRef::Node(p)
        }
    }
}

/// The annotation of the expression of the member `label` of the definition `d`
/// (`Annotations.member`): the first tree the evidence names for it.
pub fn member_ann(ann: &Annotations, d: usize, label: usize) -> AnnRef {
    let mut i = 0;
    while i < ann.members.len() {
        if ann.members[i].definition == d && ann.members[i].label == label {
            return AnnRef::Node(ann.members[i].root);
        }
        i += 1;
    }
    AnnRef::Default
}

/// The annotation of the size of the unit `u` of the table of the measure `m` of the definition `d`
/// (`Annotations.size`).
pub fn size_ann(ann: &Annotations, d: usize, m: usize, u: usize) -> AnnRef {
    let mut i = 0;
    while i < ann.sizes.len() {
        let s = &ann.sizes[i];
        if s.definition == d && s.measure == m && s.unit == u {
            return AnnRef::Node(s.root);
        }
        i += 1;
    }
    AnnRef::Default
}

/// The rank of the unit `u` of the table of the measure `m` of the definition `d`
/// (`Annotations.unitRank`): zero when the evidence names none.
pub fn unit_rank(ann: &Annotations, d: usize, m: usize, u: usize) -> usize {
    let mut i = 0;
    while i < ann.unit_ranks.len() {
        let r = &ann.unit_ranks[i];
        if r.definition == d && r.measure == m && r.unit == u {
            return r.rank;
        }
        i += 1;
    }
    0
}

/// What the checks of the spots share: the occurrences of every definition, and the facts of the
/// applications and the request.
struct Shared {
    occs: Vec<CheckedWalk>,
    facts: Facts,
    members: KeyTable,
    roots: KeyTable,
}

impl Shared {
    fn new(program: &Program, annotations: &Annotations) -> Shared {
        let occs = all_occurrences(program, annotations);
        let members = index_declarations(program, KeyTable::sized(declaration_count(program)));
        let roots = index_members(annotations, KeyTable::sized(annotations.members.len()));
        Self::from_occurrences(program, occs, Vec::new(), members, roots)
    }

    fn from_occurrences(
        program: &Program,
        occs: Vec<CheckedWalk>,
        storage: Vec<Application>,
        members: KeyTable,
        roots: KeyTable,
    ) -> Shared {
        let apps = applications_of(program, &occs, storage);
        Shared {
            occs,
            facts: Facts::from_applications(program, apps),
            members,
            roots,
        }
    }
}

/// `Spot.Holds` of the program spot, for a kind.
fn holds_program(program: &Program, shared: &Shared, kind: Rejection) -> bool {
    match kind {
        Rejection::Scope => shared.facts.acyclic,
        Rejection::Typing => program_root_ok(program),
        Rejection::Ranking => true,
    }
}

/// `Spot.Holds` of the expression of a member of a definition, for a kind. A label that the
/// definition has no member for has nothing to fail.
fn holds_member<M: ReportBuffer>(
    host: &mut M,
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    d: usize,
    label: usize,
    kind: Rejection,
) -> Result<bool, Stop> {
    let mi = match shared.members.get((d, label, 0)) {
        Some(i) => i,
        None => return Ok(true),
    };
    let expr = program.definitions[d].members[mi].expr;
    let a = root_annotation(annotations, &shared.roots, d, label);
    Ok(match kind {
        Rejection::Scope => {
            let occs = shared.occs[d].walk.at(mi);
            scope_ok(
                host,
                &shared.members,
                program,
                annotations,
                &shared.facts.sealed,
                (d, expr),
                occs,
            )?
        }
        Rejection::Ranking => ranked(
            host,
            &shared.members,
            &shared.roots,
            program,
            annotations,
            (d, expr, a),
        )?,
        Rejection::Typing => member_ok_with(
            Some(&shared.members),
            program,
            annotations,
            &shared.facts,
            d,
            mi,
        ),
    })
}

/// `Spot.Holds` of the size of the unit `u` of the table of the measure `m` of the definition `d`,
/// for a kind, at the row `r` of the table `t`.
fn holds_row<M: ReportBuffer>(
    host: &mut M,
    shared: &Shared,
    program: &Program,
    annotations: &Annotations,
    row: (usize, usize, usize, usize, usize),
    kind: Rejection,
) -> Result<bool, Stop> {
    let (d, m, u, t, r) = row;
    let a = size_ann(annotations, d, m, u);
    let size = program.definitions[d].tables[t].rows[r].size;
    Ok(match kind {
        Rejection::Scope => {
            let occs = shared.occs[d].walk.row(&program.definitions[d], t, r);
            scope_ok(
                host,
                &shared.members,
                program,
                annotations,
                &shared.facts.sealed,
                (d, size),
                occs,
            )?
        }
        Rejection::Ranking => {
            ranked(
                host,
                &shared.members,
                &shared.roots,
                program,
                annotations,
                (d, size, a),
            )? && ann_rank(annotations, a) < unit_rank(annotations, d, m, u)
        }
        Rejection::Typing => size_ok_with(Some(&shared.members), program, annotations, d, t, r),
    })
}

/// The rows of the table `t` of the definition `d` that are of the measure `m` and the name `u`
/// hold for a kind.
fn holds_table<M: ReportBuffer>(
    host: &mut M,
    shared: &Shared,
    program: &Program,
    annotations: &Annotations,
    spot: (usize, usize, usize, usize),
    kind: Rejection,
) -> Result<bool, Stop> {
    let (d, m, u, t) = spot;
    if program.definitions[d].tables[t].measure != m {
        return Ok(true);
    }
    let mut r = 0;
    let mut valid = true;
    while valid && r < program.definitions[d].tables[t].rows.len() {
        if program.definitions[d].tables[t].rows[r].name == u {
            valid = holds_row(host, shared, program, annotations, (d, m, u, t, r), kind)?;
        }
        r += 1;
    }
    Ok(valid)
}

/// `Spot.Holds` of the size of the unit `u` of the table of the measure `m` of the definition `d`,
/// for a kind: it holds for every row of every table of that measure with that name.
fn holds_size<M: ReportBuffer>(
    host: &mut M,
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: (usize, usize, usize),
    kind: Rejection,
) -> Result<bool, Stop> {
    let (d, m, u) = spot;
    let mut t = 0;
    let mut valid = true;
    while valid && t < program.definitions[d].tables.len() {
        valid = holds_table(host, shared, program, annotations, (d, m, u, t), kind)?;
        t += 1;
    }
    Ok(valid)
}

/// `Spot.Holds` at a spot, for a kind (`Reports.lean`). A pair of a spot and a kind that the
/// Lean does not list holds.
fn holds<M: ReportBuffer>(
    host: &mut M,
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: Spot,
    kind: Rejection,
) -> Result<bool, Stop> {
    Ok(match spot {
        Spot::Program => holds_program(program, shared, kind),
        Spot::Measure(i) => match kind {
            Rejection::Typing => try_measure_ok(host, program, i)?,
            _ => true,
        },
        Spot::Definition(d) => match kind {
            Rejection::Scope => shared.occs[d].distinct,
            Rejection::Typing => shape_ok(&shared.members, program, d),
            _ => true,
        },
        Spot::Member(d, l) => holds_member(host, program, annotations, shared, d, l, kind)?,
        Spot::Size(d, m, u) => holds_size(host, program, annotations, shared, (d, m, u), kind)?,
    })
}

/// Whether the member at an index of a definition is the first with its label: the one that a spot
/// is of.
fn is_first_member(
    members: &crate::eval::table::KeyTable,
    d: usize,
    label: usize,
    m: usize,
) -> bool {
    match members.get((d, label, 0)) {
        Some(first) => first == m,
        None => false,
    }
}

/// Only sizes written for this definition can duplicate this unit.
fn seen_size(out: &[Spot], first: usize, measure: usize, name: usize) -> bool {
    let mut k = first;
    while k < out.len() {
        if let Spot::Size(_, m, u) = &out[k] {
            if *m == measure && *u == name {
                return true;
            }
        }
        k += 1;
    }
    false
}

/// The spots of the members of a definition, by label.
fn member_spots(
    program: &Program,
    members: &crate::eval::table::KeyTable,
    d: usize,
    out: &mut Vec<Spot>,
) {
    let mut m = 0;
    while m < program.definitions[d].members.len() {
        let label = program.definitions[d].members[m].label;
        if is_first_member(members, d, label, m) {
            out.push(Spot::Member(d, label));
        }
        m += 1;
    }
}

/// The spots of the sizes of a definition, by measure and unit name: a spot is of every row with
/// them.
fn size_spots(program: &Program, d: usize, out: &mut Vec<Spot>) {
    let first = out.len();
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        let mut r = 0;
        while r < program.definitions[d].tables[t].rows.len() {
            let measure = program.definitions[d].tables[t].measure;
            let name = program.definitions[d].tables[t].rows[r].name;
            if !seen_size(out, first, measure, name) {
                out.push(Spot::Size(d, measure, name));
            }
            r += 1;
        }
        t += 1;
    }
}

/// The spots of a program, each once: the program, the measures, and for each definition its
/// spot, its members and its sizes.
fn spots(
    program: &Program,
    members: &crate::eval::table::KeyTable,
    mut out: Vec<Spot>,
) -> Vec<Spot> {
    out.push(Spot::Program);
    let mut i = 0;
    while i < program.measures.len() {
        out.push(Spot::Measure(i));
        i += 1;
    }
    let mut d = 0;
    while d < program.definitions.len() {
        out.push(Spot::Definition(d));
        member_spots(program, members, d, &mut out);
        size_spots(program, d, &mut out);
        d += 1;
    }
    out
}

/// `Reports`: every reason of every kind that holds at every spot of the program, each with its
/// secondary flag. Each kind lists its own reasons (`reasons.rs`).
pub fn reports(program: &Program, annotations: &Annotations) -> Vec<Report> {
    let shared = Shared::new(program, annotations);
    let all = spots(program, &shared.members, Vec::new());
    match reports_into(program, annotations, shared, all, &mut Direct) {
        Ok(found) => found,
        Err(_) => unreachable!("BUG: direct report writes cannot be refused"),
    }
}

fn reports_into<M: ReportBuffer>(
    program: &Program,
    annotations: &Annotations,
    shared: Shared,
    all: Vec<Spot>,
    host: &mut M,
) -> Result<Vec<Report>, Stop> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < all.len() {
        out = scope_reasons(program, annotations, &shared, all[i], out, host)?;
        out = typing_reasons(program, annotations, &shared, all[i], out, host)?;
        out = ranking_reasons(program, annotations, &shared, all[i], out, host)?;
        i += 1;
    }
    Ok(out)
}

/// `Functions.plan`: `Ok(())` exactly when the program is planned (`Structural P A`), and otherwise
/// the reports, which are not empty (`ReportsComplete`: a program is planned exactly when it has
/// no report). It stops when the machine has no room for the program (`room`).
pub fn plan(program: &Program, annotations: &Annotations) -> Result<Result<(), Vec<Report>>, Stop> {
    room::room(program, annotations)?;
    Ok(verdict(program, annotations))
}

/// Space for all report locations, including repeated member and size declarations.
/// The program item check bounds the sum before this pass starts.
fn spot_capacity(program: &Program) -> Result<usize, Stop> {
    let mut total = 1 + program.measures.len() + program.definitions.len();
    let mut d = 0;
    while d < program.definitions.len() {
        let definition = &program.definitions[d];
        total += room::count_rows(definition.members.len(), &definition.tables)?;
        d += 1;
    }
    Ok(total)
}

/// Check planner storage in the order it is used.
pub fn try_plan<M: Storage>(
    program: &Program,
    annotations: &Annotations,
    host: &mut M,
) -> Result<Result<(), Vec<Report>>, Stop> {
    let index = room::try_index(program, annotations, host)?;
    let mut occs = Vec::new();
    reserve(host, &mut occs, program.definitions.len())?;
    let occs = collect(program, annotations, &index, occs, host)?;
    let mut apps = Vec::new();
    reserve(host, &mut apps, application_count(program, &occs))?;
    let apps = applications_of(program, &occs, apps);
    let facts = Facts::build(program, apps, host)?;
    let mut buffer = Vec::new();
    reserve(host, &mut buffer, spot_capacity(program)?)?;
    let members = crate::eval::context::try_declarations(program, host)?;
    let all = spots(program, &members, buffer);
    let shared = Shared {
        occs,
        facts,
        members,
        roots: index,
    };
    Ok(finish(reports_into(
        program,
        annotations,
        shared,
        all,
        host,
    )?))
}

/// `plan` on a machine that has room for the program.
fn verdict(program: &Program, annotations: &Annotations) -> Result<(), Vec<Report>> {
    finish(reports(program, annotations))
}

fn finish(found: Vec<Report>) -> Result<(), Vec<Report>> {
    if found.is_empty() {
        Ok(())
    } else {
        Err(found)
    }
}

#[cfg(test)]
mod tests;
