//! The reasons of every kind (`Reports.lean`, `Spot.Fails`, `Spot.Secondary`): for one spot, every
//! cause of the kind that holds there, each with its secondary flag, as a `Report`. A function
//! appends to `out` and returns it (a `Vec` cannot be moved out of by index, so the reports are
//! built where the reason is found).

use crate::ir::annotations::Annotations;
use crate::ir::program::Program;
use crate::plan::lengths_reasons::lengths_reports;
use crate::plan::reports::{Limits, Rejection, Report, Spot};
use crate::plan::scope_reasons::scope_failures;
use crate::plan::size_reasons::size_reports;
use crate::plan::steps_reasons::{room_reports, steps_reports};
use crate::plan::typing_reasons::reasons as typing_reasons_at;
use crate::plan::{holds, Shared};

/// Every cause of the kind `Scope` that holds at the spot, with its secondary flag, appended to `out`.
pub(super) fn scope_reasons(
    program: &Program,
    annotations: &Annotations,
    limits: &Limits,
    shared: &Shared,
    spot: Spot,
    out: Vec<Report>,
) -> Vec<Report> {
    if holds(program, annotations, limits, shared, spot, Rejection::Scope) {
        return out;
    }
    scope_failures(program, annotations, shared, spot, out)
}

/// Every cause of the kind `Typing` that holds at the spot, with its secondary flag, appended to `out`.
pub(super) fn typing_reasons(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: Spot,
    out: Vec<Report>,
) -> Vec<Report> {
    typing_reasons_at(program, annotations, shared, spot, out)
}

/// Every cause of the kind `Ranking` that holds at the spot, with its secondary flag, appended to `out`.
pub(super) fn ranking_reasons(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: Spot,
    out: Vec<Report>,
) -> Vec<Report> {
    match spot {
        Spot::Member(d, l) => crate::plan::ranking_reasons::member_reasons(
            program,
            annotations,
            &shared.occs,
            d,
            l,
            out,
        ),
        Spot::Size(d, m, u) => crate::plan::ranking_reasons::size_reasons_of(
            program,
            annotations,
            &shared.occs,
            (d, m, u),
            out,
        ),
        _ => out,
    }
}

/// Every cause of the kind `Lengths` that holds at the spot, with its secondary flag, appended to `out`.
pub(super) fn lengths_reasons(
    program: &Program,
    annotations: &Annotations,
    limits: &Limits,
    shared: &Shared,
    spot: Spot,
    out: Vec<Report>,
) -> Vec<Report> {
    lengths_reports(program, annotations, limits, shared, spot, out)
}

/// Every cause of the kind `Size` that holds at the spot, with its secondary flag, appended to `out`.
pub(super) fn size_reasons(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: Spot,
    out: Vec<Report>,
) -> Vec<Report> {
    size_reports(program, annotations, shared, spot, out)
}

/// Every cause of the kind `Steps` that holds at the spot, with its secondary flag, appended to `out`.
pub(super) fn steps_reasons(
    program: &Program,
    annotations: &Annotations,
    limits: &Limits,
    shared: &Shared,
    spot: Spot,
    out: Vec<Report>,
) -> Vec<Report> {
    let out = steps_reports(program, limits, shared, spot, out);
    room_reports(program, annotations, limits, shared, spot, out)
}
