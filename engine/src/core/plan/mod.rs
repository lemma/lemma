//! `plan` (`Functions.plan` of `engine/verification/lean/Specification/Ir/Theorems.lean`):
//! the premises of a program and its evidence, decided, and the reports of the premises that fail.
//!
//! The evidence is an input: `Annotations` holds trees by node id, and a member or a unit that no
//! root names has the annotation `Ann.node 0 0 []` (`AnnRef::Default`). A node has parts that
//! are earlier nodes of the table; a part that is not is a bug of whoever built the table.

mod input_lists;
pub use input_lists::missing_list_fallback;
pub mod measures;
pub mod occurrences;
pub mod premises;
pub mod ranking;
mod ranking_reasons;
pub mod reasons;
pub mod reports;
pub mod scope;
mod scope_reasons;
pub mod types;
pub mod typing;
mod typing_reasons;

use crate::ir::annotations::Annotations;
use crate::ir::program::Program;
use crate::plan::measures::{find_member, measure_ok, shape_ok};
use crate::plan::occurrences::{definition_occurrences, occurrences, Occurrence};
use crate::plan::premises::{member_ok_with, program_root_ok, size_ok, Facts};
use crate::plan::ranking::ranked;
use crate::plan::reasons::{ranking_reasons, scope_reasons, typing_reasons};
use crate::plan::reports::{Rejection, Report, Spot};
use crate::plan::scope::{acyclic, names_distinct, scope_ok};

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
    occs: Vec<Vec<Occurrence>>,
    facts: Facts,
}

impl Shared {
    fn new(program: &Program, annotations: &Annotations) -> Shared {
        let mut occs = Vec::new();
        let mut d = 0;
        while d < program.definitions.len() {
            occs.push(definition_occurrences(program, annotations, d));
            d += 1;
        }
        Shared {
            occs,
            facts: Facts::new(program, annotations),
        }
    }
}

/// `Spot.Holds` of the program spot, for a kind.
fn holds_program(program: &Program, shared: &Shared, kind: Rejection) -> bool {
    match kind {
        Rejection::Scope => acyclic(program, &shared.facts.applications),
        Rejection::Typing => program_root_ok(program),
        Rejection::Ranking => true,
    }
}

/// `Spot.Holds` of the expression of a member of a definition, for a kind. A label that the
/// definition has no member for has nothing to fail.
fn holds_member(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    d: usize,
    label: usize,
    kind: Rejection,
) -> bool {
    let mi = match find_member(&program.definitions[d], label) {
        Some(i) => i,
        None => return true,
    };
    let expr = program.definitions[d].members[mi].expr;
    let a = member_ann(annotations, d, label);
    match kind {
        Rejection::Scope => {
            let occs = occurrences(program, annotations, expr, a);
            scope_ok(
                program,
                annotations,
                &shared.facts.sealed,
                d,
                expr,
                a,
                &occs,
            )
        }
        Rejection::Ranking => ranked(program, annotations, d, expr, a),
        Rejection::Typing => member_ok_with(program, annotations, &shared.facts, d, mi),
    }
}

/// `Spot.Holds` of the size of the unit `u` of the table of the measure `m` of the definition `d`,
/// for a kind, at the row `r` of the table `t`.
fn holds_row(
    program: &Program,
    annotations: &Annotations,
    sealed: &[bool],
    row: (usize, usize, usize, usize, usize),
    kind: Rejection,
) -> bool {
    let (d, m, u, t, r) = row;
    let a = size_ann(annotations, d, m, u);
    let size = program.definitions[d].tables[t].rows[r].size;
    match kind {
        Rejection::Scope => {
            let occs = occurrences(program, annotations, size, a);
            scope_ok(program, annotations, sealed, d, size, a, &occs)
        }
        Rejection::Ranking => {
            ranked(program, annotations, d, size, a)
                && ann_rank(annotations, a) < unit_rank(annotations, d, m, u)
        }
        Rejection::Typing => size_ok(program, annotations, d, t, r),
    }
}

/// The rows of the table `t` of the definition `d` that are of the measure `m` and the name `u`
/// hold for a kind.
fn holds_table(
    program: &Program,
    annotations: &Annotations,
    sealed: &[bool],
    spot: (usize, usize, usize, usize),
    kind: Rejection,
) -> bool {
    let (d, m, u, t) = spot;
    if program.definitions[d].tables[t].measure != m {
        return true;
    }
    let mut r = 0;
    while r < program.definitions[d].tables[t].rows.len() {
        if program.definitions[d].tables[t].rows[r].name == u
            && !holds_row(program, annotations, sealed, (d, m, u, t, r), kind)
        {
            return false;
        }
        r += 1;
    }
    true
}

/// `Spot.Holds` of the size of the unit `u` of the table of the measure `m` of the definition `d`,
/// for a kind: it holds for every row of every table of that measure with that name.
fn holds_size(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: (usize, usize, usize),
    kind: Rejection,
) -> bool {
    let (d, m, u) = spot;
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        if !holds_table(
            program,
            annotations,
            &shared.facts.sealed,
            (d, m, u, t),
            kind,
        ) {
            return false;
        }
        t += 1;
    }
    true
}

/// `Spot.Holds` at a spot, for a kind (`Reports.lean`). A pair of a spot and a kind that the
/// Lean does not list holds.
fn holds(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: Spot,
    kind: Rejection,
) -> bool {
    match spot {
        Spot::Program => holds_program(program, shared, kind),
        Spot::Measure(i) => match kind {
            Rejection::Typing => measure_ok(program, i),
            _ => true,
        },
        Spot::Definition(d) => match kind {
            Rejection::Scope => names_distinct(program, &shared.occs[d]),
            Rejection::Typing => shape_ok(program, d),
            _ => true,
        },
        Spot::Member(d, l) => holds_member(program, annotations, shared, d, l, kind),
        Spot::Size(d, m, u) => holds_size(program, annotations, shared, (d, m, u), kind),
    }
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

/// Whether a measure and a unit name are among those seen.
fn seen_size(seen: &[(usize, usize)], measure: usize, name: usize) -> bool {
    let mut k = 0;
    while k < seen.len() {
        if seen[k].0 == measure && seen[k].1 == name {
            return true;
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
    let mut seen: Vec<(usize, usize)> = Vec::new();
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        let mut r = 0;
        while r < program.definitions[d].tables[t].rows.len() {
            let measure = program.definitions[d].tables[t].measure;
            let name = program.definitions[d].tables[t].rows[r].name;
            if !seen_size(&seen, measure, name) {
                seen.push((measure, name));
                out.push(Spot::Size(d, measure, name));
            }
            r += 1;
        }
        t += 1;
    }
}

/// The spots of a program, each once: the program, the measures, and for each definition its
/// spot, its members and its sizes.
fn spots(program: &Program) -> Vec<Spot> {
    let mut out = Vec::new();
    out.push(Spot::Program);
    let mut i = 0;
    while i < program.measures.len() {
        out.push(Spot::Measure(i));
        i += 1;
    }
    let members = crate::eval::context::member_table(program);
    let mut d = 0;
    while d < program.definitions.len() {
        out.push(Spot::Definition(d));
        member_spots(program, &members, d, &mut out);
        size_spots(program, d, &mut out);
        d += 1;
    }
    out
}

/// `Reports`: every reason of every kind that holds at every spot of the program, each with its
/// secondary flag. Each kind lists its own reasons (`reasons.rs`).
pub fn reports(program: &Program, annotations: &Annotations) -> Vec<Report> {
    let shared = Shared::new(program, annotations);
    let all = spots(program);
    let mut out = Vec::new();
    let mut i = 0;
    while i < all.len() {
        out = scope_reasons(program, annotations, &shared, all[i], out);
        out = typing_reasons(program, annotations, &shared, all[i], out);
        out = ranking_reasons(program, annotations, all[i], out);
        i += 1;
    }
    out
}

/// `Functions.plan`: `Ok(())` exactly when the program is planned (`Structural P A`), and otherwise
/// the reports, which are not empty (`ReportsComplete`: a program is planned exactly when it has
/// no report).
pub fn plan(program: &Program, annotations: &Annotations) -> Result<(), Vec<Report>> {
    let found = reports(program, annotations);
    if found.is_empty() {
        Ok(())
    } else {
        Err(found)
    }
}

#[cfg(test)]
mod tests;
