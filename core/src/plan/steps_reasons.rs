//! The reasons of the kind `Steps` (`Reports.lean`: `Spot.Fails .steps .program`; no reason of the
//! kind is secondary), at the spot of the program: the bound is above the limit of steps, and it is
//! above `longest`.

use crate::ir::program::Program;
use crate::plan::bound::{program_bound, LONGEST};
use crate::plan::reports::{Limits, Reason, Rejection, Report, Spot};
use crate::plan::Shared;

/// The reports of `out` and one of the kind `Steps` with this reason.
fn steps_report(out: Vec<Report>, reason: Reason) -> Vec<Report> {
    let mut out = out;
    out.push(Report {
        spot: Spot::Program,
        rejection: Rejection::Steps,
        reason,
        secondary: false,
    });
    out
}

/// Every cause of the kind `Steps` that holds at the spot, appended to `out`: there are causes at the
/// spot of the program only. `bound` is `Program.bound`, saturated.
pub(super) fn steps_reports(
    program: &Program,
    limits: &Limits,
    shared: &Shared,
    spot: Spot,
    out: Vec<Report>,
) -> Vec<Report> {
    match spot {
        Spot::Program => {
            let bound = program_bound(program, &shared.occs, &shared.frames);
            let mut out = out;
            if bound > limits.steps as u128 {
                out = steps_report(out, Reason::BoundAboveSteps);
            }
            if bound > LONGEST as u128 {
                out = steps_report(out, Reason::BoundAboveLongest);
            }
            out
        }
        _ => out,
    }
}
