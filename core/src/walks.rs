//! Walks over operands (`CORE.md` 7.4, 7.5): strict operators and junctions.

use crate::analyses::{is_boolean, is_definitive, is_hard, is_settled};
use crate::answers::{Analysis, Place, Read};
use crate::planning::Layout;
use crate::tables::{find, with_read, Table};

/// What a walk is for.
#[derive(Clone, Copy)]
pub enum Mode {
    Strict,
    /// `or` with `true` absorbing, `and` with `false`.
    Junction(bool),
    /// The predicates of a refinement (7.8), where `false` is a veto.
    Checks,
}

/// The operands read so far.
pub struct Walk {
    pub reads: Vec<Read>,
    /// Evaluation demands the next operand.
    pub demanded: bool,
    /// The last operand read settles the walk.
    pub stopped: bool,
}

pub fn no_operands() -> Walk {
    Walk {
        reads: Vec::new(),
        demanded: true,
        stopped: false,
    }
}

/// 10.1: no operand after this one is demanded.
fn ends_demand(mode: Mode, a: &Analysis) -> bool {
    match mode {
        Mode::Strict => is_hard(a),
        Mode::Junction(absorbing) => is_boolean(&a.outcome, absorbing),
        Mode::Checks => is_hard(a) || is_boolean(&a.outcome, false),
    }
}

/// 10.2: no operand after this one is read.
fn stops(mode: Mode, a: &Analysis) -> bool {
    match mode {
        Mode::Strict => is_definitive(a),
        Mode::Junction(absorbing) => is_settled(a) && is_boolean(&a.outcome, absorbing),
        Mode::Checks => is_settled(a) && (is_hard(a) || is_boolean(&a.outcome, false)),
    }
}

fn add_operand(table: &Table, mode: Mode, entry: usize, walk: Walk) -> Walk {
    let a = &table.entries[entry].analysis;
    let ended = ends_demand(mode, a);
    let stopped = stops(mode, a);
    Walk {
        reads: with_read(walk.reads, entry, walk.demanded),
        demanded: walk.demanded && !ended,
        stopped,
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

fn has_operand(terms: &[usize], walk: &Walk) -> bool {
    walk.reads.len() < terms.len() && !walk.stopped
}

/// Reads the operands, up to the first that settles the walk.
pub fn walk_operands(
    layout: &Layout,
    table: &Table,
    mode: Mode,
    frame: usize,
    terms: &[usize],
    walk: Walk,
) -> Walked {
    let mut walked = Walked { walk, need: None };
    while walked.need.is_none() && has_operand(terms, &walked.walk) {
        let place = Place {
            frame,
            term: terms[walked.walk.reads.len()],
        };
        walked = walk_operand(layout, table, mode, place, walked.walk);
    }
    walked
}
