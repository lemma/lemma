//! The reasons of every kind (`Reports.lean`, `Spot.Fails`, `Spot.Secondary`): for one spot, every
//! cause of the kind that holds there, each with its secondary flag, as a `Report`. A function
//! appends to `out` and returns it (a `Vec` cannot be moved out of by index, so the reports are
//! built where the reason is found).

use crate::eval::storage::Stop;
use crate::ir::annotations::Annotations;
use crate::ir::program::Program;
use crate::plan::reports::{Rejection, Report, ReportBuffer, Spot};
use crate::plan::scope_reasons::scope_failures;
use crate::plan::typing_reasons::reasons as typing_reasons_at;
use crate::plan::{holds, Shared};

/// Every cause of the kind `Scope` that holds at the spot, with its secondary flag, appended to `out`.
pub(super) fn scope_reasons<M: ReportBuffer>(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: Spot,
    out: Vec<Report>,
    host: &mut M,
) -> Result<Vec<Report>, Stop> {
    if holds(host, program, annotations, shared, spot, Rejection::Scope)? {
        return Ok(out);
    }
    scope_failures(program, annotations, shared, spot, (host, out))
}

/// Every cause of the kind `Typing` that holds at the spot, with its secondary flag, appended to `out`.
pub(super) fn typing_reasons<M: ReportBuffer>(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: Spot,
    out: Vec<Report>,
    host: &mut M,
) -> Result<Vec<Report>, Stop> {
    typing_reasons_at(program, annotations, shared, spot, out, host)
}

/// Every cause of the kind `Ranking` that holds at the spot, with its secondary flag, appended to `out`.
pub(super) fn ranking_reasons<M: ReportBuffer>(
    program: &Program,
    annotations: &Annotations,
    shared: &Shared,
    spot: Spot,
    out: Vec<Report>,
    host: &mut M,
) -> Result<Vec<Report>, Stop> {
    match spot {
        Spot::Member(d, l) => crate::plan::ranking_reasons::member_reasons(
            shared,
            program,
            annotations,
            d,
            l,
            out,
            host,
        ),
        Spot::Size(d, m, u) => crate::plan::ranking_reasons::size_reasons_of(
            shared,
            program,
            annotations,
            (d, m, u),
            (host, out),
        ),
        _ => Ok(out),
    }
}
