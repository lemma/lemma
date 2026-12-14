//! The reasons of the kind `Steps` (`Reports.lean`: `Spot.Fails .steps .program`; no reason of the
//! kind is secondary), at the spot of the program: the bound is above the limit of steps, it is
//! above `longest` (`steps_reports`), the room of the query is above `ROOM_CAP`, and a member's unit
//! vectors meet an integer of more than `ROOM_LIMBS` limbs (`room_reports`).

use crate::ir::annotations::Annotations;
use crate::ir::program::Program;
use crate::plan::bound::{program_bound, LONGEST};
use crate::plan::reports::{Limits, Reason, Rejection, Report, Spot};
use crate::plan::room::{query_room, unit_span_failures, ROOM_CAP};
use crate::plan::{ranked_program, Shared};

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

/// The causes of the bound of the kind `Steps` that hold at the spot, appended to `out`: there are
/// causes at the spot of the program only. `bound` is `Program.bound`, saturated.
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

/// The causes of the room of the kind `Steps` that hold at the spot, appended to `out`: there are
/// causes at the spot of the program only. The room is `Program.queryRoom`, saturated, counted
/// only for evidence that is a ranking (`RankedProgram`); a member is reported once, by its label,
/// as `Program.HnfRoom` reads the first member with it.
pub(super) fn room_reports(
    program: &Program,
    annotations: &Annotations,
    limits: &Limits,
    shared: &Shared,
    spot: Spot,
    out: Vec<Report>,
) -> Vec<Report> {
    match spot {
        Spot::Program => {
            let mut out = out;
            if ranked_program(program, annotations)
                && query_room(
                    program,
                    annotations,
                    &shared.occs,
                    &shared.frames,
                    limits.rows,
                ) > ROOM_CAP
            {
                out = steps_report(out, Reason::RoomAboveLimit);
            }
            let failures = unit_span_failures(program, annotations);
            let mut i = 0;
            while i < failures.len() {
                out = steps_report(out, Reason::UnitSpanTooLarge(failures[i].0, failures[i].1));
                i += 1;
            }
            out
        }
        _ => out,
    }
}
