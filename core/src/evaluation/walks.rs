//! Walks over operands (`CORE.md` 7.4, 7.5): strict operators and junctions.

use crate::evaluation::analyses::{is_boolean, is_veto};
use crate::evaluation::table::{find, Table};
use crate::evaluation::values::{Outcome, Place};
use crate::ir::program::Predicate;
use crate::math::vectors::pushed;
use crate::planning::layout::Layout;

/// What a walk is for.
#[derive(Clone, Copy)]
pub enum Mode {
    Strict,
    /// `or` with `true` absorbing, `and` with `false`.
    Junction(bool),
    /// The predicates of a refinement (7.8), of a value that a request gives or of another: `false` is
    /// a veto of another.
    Checks(bool),
}

/// The operands of a walk.
#[derive(Clone, Copy)]
pub enum Operands<'a> {
    Nothing,
    /// Terms in a frame.
    Terms(usize, &'a [usize]),
    /// The conditions of predicates in a frame.
    Conditions(usize, &'a [Predicate]),
    /// A term in a number of frames, from the first.
    Frames(usize, usize, usize),
}

fn operand_count(operands: Operands) -> usize {
    match operands {
        Operands::Nothing => 0,
        Operands::Terms(_, terms) => terms.len(),
        Operands::Conditions(_, predicates) => predicates.len(),
        Operands::Frames(_, count, _) => count,
    }
}

fn operand_place(operands: Operands, i: usize) -> Place {
    match operands {
        Operands::Nothing => panic!("BUG: there is no operand"),
        Operands::Terms(frame, terms) => Place {
            frame,
            term: terms[i],
        },
        Operands::Conditions(frame, predicates) => Place {
            frame,
            term: predicates[i].condition,
        },
        Operands::Frames(first, _, term) => Place {
            frame: first + i,
            term,
        },
    }
}

/// The operands read so far.
pub struct Walk {
    pub reads: Vec<usize>,
    /// The last operand read settles the walk.
    pub stopped: bool,
}

pub fn no_operands() -> Walk {
    Walk {
        reads: Vec::new(),
        stopped: false,
    }
}

/// 7.4, 7.5, 7.8: no operand after this one is read.
fn stops(mode: Mode, outcome: &Outcome) -> bool {
    match mode {
        Mode::Strict => is_veto(outcome),
        Mode::Junction(absorbing) => is_boolean(outcome, absorbing),
        Mode::Checks(provided) => is_veto(outcome) || (!provided && is_boolean(outcome, false)),
    }
}

fn add_operand(table: &Table, mode: Mode, entry: usize, walk: Walk) -> Walk {
    Walk {
        reads: pushed(walk.reads, entry),
        stopped: stops(mode, &table.entries[entry].outcome),
    }
}

/// The walk, and the place it reads next when that has no entry.
pub struct Walked {
    pub walk: Walk,
    pub need: Option<Place>,
}

fn walk_operand(layout: &Layout, table: &Table, mode: Mode, place: Place, walk: Walk) -> Walked {
    match find(layout, table, place) {
        None => Walked {
            walk,
            need: Some(place),
        },
        Some(entry) => Walked {
            walk: add_operand(table, mode, entry, walk),
            need: None,
        },
    }
}

fn has_operand(operands: Operands, walk: &Walk) -> bool {
    walk.reads.len() < operand_count(operands) && !walk.stopped
}

/// Reads the operands, up to the first that settles the walk.
pub fn walk_operands(
    layout: &Layout,
    table: &Table,
    mode: Mode,
    operands: Operands,
    walk: Walk,
) -> Walked {
    let mut walked = Walked { walk, need: None };
    while walked.need.is_none() && has_operand(operands, &walked.walk) {
        let place = operand_place(operands, walked.walk.reads.len());
        walked = walk_operand(layout, table, mode, place, walked.walk);
    }
    walked
}
