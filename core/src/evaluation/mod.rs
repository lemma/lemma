//! Evaluation (`CORE.md` 7 and 10): from a plan and a request to an answer.

pub(crate) mod analyses;
pub mod answer;
pub mod change_points;
pub(crate) mod choices;
pub(crate) mod dates;
pub(crate) mod elements;
pub(crate) mod folds;
pub(crate) mod frames;
pub(crate) mod indices;
pub mod intake;
pub(crate) mod key_sets;
pub(crate) mod keys;
pub(crate) mod lists;
pub(crate) mod machine;
pub(crate) mod measures;
pub(crate) mod orders;
pub(crate) mod outcomes;
pub(crate) mod parameters;
pub(crate) mod primitives;
pub(crate) mod quantities;
pub mod request;
pub(crate) mod rules;
pub(crate) mod sorting;
pub(crate) mod steps;
pub(crate) mod table;
pub mod values;
pub(crate) mod walks;

use crate::evaluation::answer::Answer;
use crate::evaluation::frames::root_table;
use crate::evaluation::intake::Accepted;
use crate::evaluation::machine::evaluate;
use crate::evaluation::request::Request;
use crate::evaluation::table::Table;
use crate::evaluation::values::Place;
use crate::planning::Plan;
use crate::vectors::pushed;

/// An answer in the making.
struct Answering {
    table: Table,
    outlets: Vec<usize>,
}

fn answer_outlet(plan: &Plan, request: &Request, i: usize, answering: Answering) -> Answering {
    let place = Place {
        frame: 2,
        term: plan.program.definitions[plan.program.root].outlets[i].body,
    };
    let evaluated = evaluate(plan, request, answering.table, place);
    Answering {
        table: evaluated.table,
        outlets: pushed(answering.outlets, evaluated.entry),
    }
}

fn answer_outlets(plan: &Plan, request: &Request, table: Table) -> Answering {
    let mut answering = Answering {
        table,
        outlets: Vec::new(),
    };
    let mut i = 0;
    while i < plan.program.definitions[plan.program.root].outlets.len() {
        answering = answer_outlet(plan, request, i, answering);
        i += 1;
    }
    answering
}

/// The answer for the root places (7.1).
pub fn eval(accepted: &Accepted) -> Answer {
    let answering = answer_outlets(accepted.plan, &accepted.request, root_table(accepted.plan));
    Answer {
        frames: answering.table.frames,
        entries: answering.table.entries,
        outlets: answering.outlets,
    }
}
