//! `plan` (`Functions.plan` of `engine/verification/lean/Specification/Ir/Theorems.lean`):
//! the premises of a program and its evidence, decided, and the reports of the premises that fail.
//!
//! The evidence is an input: `Annotations` holds trees by node id, and a member or a unit that no
//! root names has the annotation `Ann.node 0 0 0 0 []` (`AnnRef::Default`). A node has parts that
//! are earlier nodes of the table; a part that is not is a bug of whoever built the table.

pub mod bound;
mod input_lists;
pub use input_lists::missing_list_fallback;
pub mod lengths;
mod lengths_reasons;
pub mod measures;
pub mod occurrences;
pub mod premises;
pub mod ranking;
mod ranking_reasons;
pub mod reasons;
pub mod reports;
pub mod room;
pub mod scope;
mod scope_reasons;
mod size_reasons;
mod steps_reasons;
pub mod types;
pub mod typing;
mod typing_reasons;

use crate::ir::annotations::Annotations;
use crate::ir::program::Program;
use crate::plan::bound::{program_bound, steps_hold, too_large};
use crate::plan::lengths::{frames_of_all, Lengths};
use crate::plan::measures::{find_member, measure_ok, shape_ok};
use crate::plan::occurrences::{definition_occurrences, occurrences, Occurrence};
use crate::plan::premises::{member_ok_with, program_root_ok, size_ok, Facts};
use crate::plan::ranking::ranked;
use crate::plan::reasons::{
    lengths_reasons, ranking_reasons, scope_reasons, size_reasons, steps_reasons, typing_reasons,
};
use crate::plan::reports::{Limits, Rejection, Report, Spot};
use crate::plan::room::{query_room, unit_span_failures, ROOM_CAP};
use crate::plan::scope::{acyclic, fits, names_distinct, scope_ok};

/// An annotation (`Ann`): a node of the table, or the one that the evidence gives no tree for,
/// which has rank, layer, length and total zero and no parts.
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

/// `Ann.length`.
pub fn ann_length(ann: &Annotations, a: AnnRef) -> usize {
    match a {
        AnnRef::Default => 0,
        AnnRef::Node(i) => ann.nodes[i].length,
    }
}

/// `Ann.total`.
pub fn ann_total(ann: &Annotations, a: AnnRef) -> usize {
    match a {
        AnnRef::Default => 0,
        AnnRef::Node(i) => ann.nodes[i].total,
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

/// What the checks of the spots share: the occurrences of every definition with no frames, the
/// facts of the applications and the request, and the frames of every definition.
struct Shared {
    occs: Vec<Vec<Occurrence>>,
    facts: Facts,
    frames: Vec<u128>,
}

impl Shared {
    fn new(program: &Program, annotations: &Annotations, limits: &Limits) -> Shared {
        let n = program.definitions.len();
        let mut occs = Vec::new();
        let mut request_rows = Vec::new();
        let facts = Facts::new(program, annotations);
        let mut d = 0;
        while d < n {
            occs.push(definition_occurrences(program, annotations, d, 0));
            request_rows.push(facts.request_rows(program, d));
            d += 1;
        }
        let frames = frames_of_all(program, &occs, &request_rows, limits.rows);
        Shared {
            occs,
            facts,
            frames,
        }
    }
}

/// `Spot.Holds` of the program spot, for a kind.
fn holds_program(
    program: &Program,
    annotations: &Annotations,
    limits: &Limits,
    shared: &Shared,
    kind: Rejection,
) -> bool {
    match kind {
        Rejection::Scope => acyclic(program, &shared.facts.applications),
        Rejection::Typing => program_root_ok(program),
        Rejection::Size => !too_large(program, annotations, &shared.occs),
        Rejection::Steps => {
            steps_hold(program_bound(program, &shared.occs, &shared.frames), limits)
                && (!ranked_program(program, annotations)
                    || query_room(
                        program,
                        annotations,
                        &shared.occs,
                        &shared.frames,
                        limits.rows,
                    ) <= ROOM_CAP)
                && unit_span_failures(program, annotations).is_empty()
        }
        Rejection::Ranking | Rejection::Lengths => true,
    }
}

/// `RankedProgram`: the evidence is a ranking of every root of every definition, the expression of
/// each member with the evidence of its label and the size of each unit, and every unit has a
/// higher rank than its size. A root whose evidence has not its shape is not ranked (`Ranked` asks
/// the shape at every node), and `ranked` runs only on one that has it.
pub(crate) fn ranked_program(program: &Program, annotations: &Annotations) -> bool {
    let mut ok = true;
    let mut d = 0;
    while ok && d < program.definitions.len() {
        let mut i = 0;
        while ok && i < program.definitions[d].members.len() {
            let expr = program.definitions[d].members[i].expr;
            let a = member_ann(annotations, d, program.definitions[d].members[i].label);
            ok = fits(program, annotations, expr, a) && ranked(program, annotations, d, expr, a);
            i += 1;
        }
        let mut t = 0;
        while ok && t < program.definitions[d].tables.len() {
            let m = program.definitions[d].tables[t].measure;
            let mut r = 0;
            while ok && r < program.definitions[d].tables[t].rows.len() {
                let u = program.definitions[d].tables[t].rows[r].name;
                let size = program.definitions[d].tables[t].rows[r].size;
                let a = size_ann(annotations, d, m, u);
                ok = fits(program, annotations, size, a)
                    && ranked(program, annotations, d, size, a)
                    && ann_rank(annotations, a) < unit_rank(annotations, d, m, u);
                r += 1;
            }
            t += 1;
        }
        d += 1;
    }
    ok
}

/// `Spot.Holds` of the expression of a member of a definition, for a kind. A label that the
/// definition has no member for has nothing to fail.
fn holds_member(
    program: &Program,
    annotations: &Annotations,
    limits: &Limits,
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
    let lengths = Lengths {
        program,
        annotations,
        apps: &shared.facts.applications,
        rows: limits.rows,
    };
    match kind {
        Rejection::Scope => {
            let occs = occurrences(program, annotations, 0, expr, a);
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
        Rejection::Lengths => lengths.long(d, shared.frames[d], expr, a) && lengths.total_ok(d, mi),
        Rejection::Size | Rejection::Steps => true,
    }
}

/// `Spot.Holds` of the size of the unit `u` of the table of the measure `m` of the definition `d`,
/// for a kind, at the row `r` of the table `t`.
fn holds_row(
    program: &Program,
    annotations: &Annotations,
    sealed: &[bool],
    lengths: Lengths,
    frames: u128,
    row: (usize, usize, usize, usize, usize),
    kind: Rejection,
) -> bool {
    let (d, m, u, t, r) = row;
    let a = size_ann(annotations, d, m, u);
    let size = program.definitions[d].tables[t].rows[r].size;
    match kind {
        Rejection::Scope => {
            let occs = occurrences(program, annotations, 0, size, a);
            scope_ok(program, annotations, sealed, d, size, a, &occs)
        }
        Rejection::Ranking => {
            ranked(program, annotations, d, size, a)
                && ann_rank(annotations, a) < unit_rank(annotations, d, m, u)
        }
        Rejection::Typing => size_ok(program, annotations, d, t, r),
        Rejection::Lengths => lengths.long(d, frames, size, a),
        Rejection::Size | Rejection::Steps => true,
    }
}

/// The rows of the table `t` of the definition `d` that are of the measure `m` and the name `u`
/// hold for a kind.
fn holds_table(
    program: &Program,
    annotations: &Annotations,
    sealed: &[bool],
    lengths: Lengths,
    frames: u128,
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
            && !holds_row(
                program,
                annotations,
                sealed,
                lengths,
                frames,
                (d, m, u, t, r),
                kind,
            )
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
    limits: &Limits,
    shared: &Shared,
    spot: (usize, usize, usize),
    kind: Rejection,
) -> bool {
    let (d, m, u) = spot;
    let lengths = Lengths {
        program,
        annotations,
        apps: &shared.facts.applications,
        rows: limits.rows,
    };
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        if !holds_table(
            program,
            annotations,
            &shared.facts.sealed,
            lengths,
            shared.frames[d],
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
    limits: &Limits,
    shared: &Shared,
    spot: Spot,
    kind: Rejection,
) -> bool {
    match spot {
        Spot::Program => holds_program(program, annotations, limits, shared, kind),
        Spot::Measure(i) => match kind {
            Rejection::Typing => measure_ok(program, i),
            _ => true,
        },
        Spot::Definition(d) => match kind {
            Rejection::Scope => names_distinct(program, &shared.occs[d]),
            Rejection::Typing => shape_ok(program, d),
            _ => true,
        },
        Spot::Member(d, l) => holds_member(program, annotations, limits, shared, d, l, kind),
        Spot::Size(d, m, u) => holds_size(program, annotations, limits, shared, (d, m, u), kind),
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
pub fn reports(program: &Program, annotations: &Annotations, limits: &Limits) -> Vec<Report> {
    let shared = Shared::new(program, annotations, limits);
    let all = spots(program);
    let (expressions, scopes) = bound::counts(program, &shared.occs);
    let crowded = lengths_reasons::is_crowded(expressions, scopes);
    let mut out = Vec::new();
    let mut i = 0;
    while i < all.len() {
        out = scope_reasons(program, annotations, limits, &shared, all[i], out);
        out = typing_reasons(program, annotations, &shared, all[i], out);
        out = ranking_reasons(program, annotations, crowded, all[i], out);
        out = lengths_reasons(program, annotations, limits, &shared, crowded, all[i], out);
        out = size_reasons(program, annotations, &shared, all[i], out);
        out = steps_reasons(program, annotations, limits, &shared, all[i], out);
        i += 1;
    }
    out
}

/// `Program.bound A rows` (saturated at `CAP`): the bound of a program with its evidence when a
/// request makes at most `rows` rows.
pub fn bound_of(program: &Program, annotations: &Annotations, rows: usize) -> u128 {
    let shared = Shared::new(program, annotations, &Limits { steps: 0, rows });
    program_bound(program, &shared.occs, &shared.frames)
}

/// Maximum vector charge for a planned program and one expanded input.
/// The heap starts at the request paths, before the root frames are interned.
/// Use isolated mode only for fresh query heaps with the measured request
/// cost and only returned must keys re-interned in the response.
pub fn query_room_for(
    program: &Program,
    annotations: &Annotations,
    rows: usize,
    initial_cells: u64,
    request_cost: u64,
    isolated: bool,
) -> u128 {
    let shared = Shared::new(program, annotations, &Limits { steps: 0, rows });
    room::query_room_with(
        program,
        annotations,
        &shared.occs,
        &shared.frames,
        rows,
        Some((initial_cells, request_cost)),
        isolated,
    )
}

/// `Room.rd` of a `given` of the member `l` of `d` with `rows` rows, as the planner counts it (tests).
#[cfg(test)]
pub(crate) fn given_reads_of(
    program: &Program,
    annotations: &Annotations,
    rows: usize,
    d: usize,
    l: usize,
) -> u128 {
    let shared = Shared::new(program, annotations, &Limits { steps: 0, rows });
    room::given_reads(
        program,
        annotations,
        &shared.occs,
        &shared.frames,
        rows,
        d,
        l,
    )
}

/// `1 + Occ.rrOne` of every occurrence of the program with its expression, with `rows` rows, as the
/// planner counts it (tests).
#[cfg(test)]
pub(crate) fn run_factors_of(
    program: &Program,
    annotations: &Annotations,
    rows: usize,
) -> Vec<(usize, u128)> {
    let shared = Shared::new(program, annotations, &Limits { steps: 0, rows });
    room::run_factors(program, annotations, &shared.occs, &shared.frames, rows)
}

/// `v` of the concrete count of every occurrence of the program with its expression, with `rows`
/// rows, as the planner counts it (tests).
#[cfg(test)]
pub(crate) fn concrete_values_of(
    program: &Program,
    annotations: &Annotations,
    rows: usize,
) -> Vec<(usize, u128)> {
    let shared = Shared::new(program, annotations, &Limits { steps: 0, rows });
    room::concrete_values(program, annotations, &shared.occs, &shared.frames, rows)
}

/// `fa` of the count of every member, with `rows` rows, as the planner counts it (tests).
#[cfg(test)]
pub(crate) fn member_families_of(
    program: &Program,
    annotations: &Annotations,
    rows: usize,
) -> Vec<Vec<(usize, u128)>> {
    let shared = Shared::new(program, annotations, &Limits { steps: 0, rows });
    room::member_families(program, annotations, &shared.occs, &shared.frames, rows)
}

/// What `Program.queryRoom A rows` counts of the keys and the ids (tests): `room::RoomSeen`.
#[cfg(test)]
pub(crate) fn room_seen_of(
    program: &Program,
    annotations: &Annotations,
    rows: usize,
) -> room::RoomSeen {
    let shared = Shared::new(program, annotations, &Limits { steps: 0, rows });
    query_room(program, annotations, &shared.occs, &shared.frames, rows);
    room::last_room_seen()
}

/// `Functions.plan`: `Ok(())` exactly when the program is planned (`Planned P A L`), and otherwise
/// the reports, which are not empty (`ReportsComplete`: a program is planned exactly when it has
/// no report).
pub fn plan(
    program: &Program,
    annotations: &Annotations,
    limits: &Limits,
) -> Result<(), Vec<Report>> {
    let found = reports(program, annotations, limits);
    if found.is_empty() {
        Ok(())
    } else {
        Err(found)
    }
}

#[cfg(test)]
mod tests;
