//! Choices (`CORE.md` 7.6).

use crate::evaluation::outcomes::veto;
use crate::evaluation::table::{find, Table};
use crate::evaluation::values::{Item, Message, Outcome, Place, Value};
use crate::ir::program::Branch;
use crate::math::vectors::pushed;
use crate::planning::layout::Layout;

/// The branches of a choice so far (7.6).
pub struct Choosing {
    /// The number of branches read, from the last.
    pub branches: usize,
    pub reads: Vec<usize>,
    /// What the choice ends in, once it has.
    pub end: Option<Outcome>,
}

pub fn no_branches() -> Choosing {
    Choosing {
        branches: 0,
        reads: Vec::new(),
        end: None,
    }
}

/// The branches of a choice.
#[derive(Clone, Copy)]
pub enum Branches<'a> {
    /// Branches in a frame, the first of them last, and a default.
    Terms(usize, usize, &'a [Branch]),
    /// A condition and a body in a number of frames, from the first (7.10, `find`).
    Frames(usize, usize, usize, usize),
}

/// The places of a branch.
#[derive(Clone, Copy)]
struct Arm {
    condition: Place,
    body: Place,
}

fn branch_count(branches: Branches) -> usize {
    match branches {
        Branches::Terms(_, _, branches) => branches.len(),
        Branches::Frames(_, count, _, _) => count,
    }
}

fn arm(frame: usize, condition: usize, body: usize) -> Arm {
    Arm {
        condition: Place {
            frame,
            term: condition,
        },
        body: Place { frame, term: body },
    }
}

fn branch_arm(frame: usize, branch: Branch) -> Arm {
    arm(frame, branch.condition, branch.body)
}

/// The branch at a position.
fn branch_at(branches: Branches, j: usize) -> Arm {
    match branches {
        Branches::Terms(frame, _, branches) => branch_arm(frame, branches[branches.len() - 1 - j]),
        Branches::Frames(first, _, condition, body) => arm(first + j, condition, body),
    }
}

/// The branches read, and the place read next when it has no entry.
pub struct Scanning {
    pub choosing: Choosing,
    pub need: Option<Place>,
}

fn scanned(choosing: Choosing) -> Scanning {
    Scanning {
        choosing,
        need: None,
    }
}

/// A branch whose condition is true.
fn choose_body(
    layout: &Layout,
    table: &Table,
    condition: usize,
    body: Place,
    choosing: Choosing,
) -> Scanning {
    match find(layout, table, body) {
        None => Scanning {
            choosing,
            need: Some(body),
        },
        Some(entry) => scanned(Choosing {
            branches: choosing.branches + 1,
            reads: pushed(pushed(choosing.reads, condition), entry),
            end: Some(table.entries[entry].outcome.clone()),
        }),
    }
}

/// A branch whose condition is not true: the choice goes on, or ends in what the condition has.
fn choose_past(condition: usize, end: Option<Outcome>, choosing: Choosing) -> Scanning {
    scanned(Choosing {
        branches: choosing.branches + 1,
        reads: pushed(choosing.reads, condition),
        end,
    })
}

/// A branch whose condition has an entry.
fn choose_by(
    layout: &Layout,
    table: &Table,
    condition: usize,
    body: Place,
    choosing: Choosing,
) -> Scanning {
    match &table.entries[condition].outcome {
        Outcome::Value(Value::Item(Item::Boolean(true))) => {
            choose_body(layout, table, condition, body, choosing)
        }
        Outcome::Value(_) => choose_past(condition, None, choosing),
        Outcome::Veto(message) => choose_past(condition, Some(veto(*message)), choosing),
        Outcome::Waits(needs) => {
            choose_past(condition, Some(Outcome::Waits(needs.clone())), choosing)
        }
    }
}

fn choose_branch(
    layout: &Layout,
    table: &Table,
    condition: Place,
    body: Place,
    choosing: Choosing,
) -> Scanning {
    match find(layout, table, condition) {
        None => Scanning {
            choosing,
            need: Some(condition),
        },
        Some(entry) => choose_by(layout, table, entry, body, choosing),
    }
}

/// The default, which is read after the first branch as a last branch is.
fn choose_default(layout: &Layout, table: &Table, default: Place, choosing: Choosing) -> Scanning {
    match find(layout, table, default) {
        None => Scanning {
            choosing,
            need: Some(default),
        },
        Some(entry) => scanned(Choosing {
            branches: choosing.branches,
            reads: pushed(choosing.reads, entry),
            end: Some(table.entries[entry].outcome.clone()),
        }),
    }
}

/// No branch is chosen, and there is no default.
fn choose_none(choosing: Choosing) -> Scanning {
    scanned(Choosing {
        branches: choosing.branches,
        reads: choosing.reads,
        end: Some(veto(Message::NoMatch)),
    })
}

fn choose_last(layout: &Layout, table: &Table, branches: Branches, choosing: Choosing) -> Scanning {
    match branches {
        Branches::Terms(frame, default, _) => {
            let place = Place {
                frame,
                term: default,
            };
            choose_default(layout, table, place, choosing)
        }
        Branches::Frames(_, _, _, _) => choose_none(choosing),
    }
}

fn choose_next(layout: &Layout, table: &Table, branches: Branches, choosing: Choosing) -> Scanning {
    if choosing.branches < branch_count(branches) {
        let b = branch_at(branches, choosing.branches);
        choose_branch(layout, table, b.condition, b.body, choosing)
    } else {
        choose_last(layout, table, branches, choosing)
    }
}

pub fn read_branches(
    layout: &Layout,
    table: &Table,
    branches: Branches,
    choosing: Choosing,
) -> Scanning {
    let mut scanning = scanned(choosing);
    while scanning.need.is_none() && scanning.choosing.end.is_none() {
        scanning = choose_next(layout, table, branches, scanning.choosing);
    }
    scanning
}
