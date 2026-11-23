//! Choices (`CORE.md` 7.6).

use crate::analyses::{branch, fixed, is_boolean, is_settled, is_untrue};
use crate::answers::{Analysis, Outcome, Place, Read, Value};
use crate::planning::Layout;
use crate::programs::Branch;
use crate::tables::{find, with_read, Table};

/// A branch whose condition is not settled: the entries of the condition and the body.
#[derive(Clone, Copy)]
pub struct Unsettled {
    pub condition: usize,
    pub body: usize,
}

/// The branches of a choice so far (7.6).
pub struct Choosing {
    /// The number of branches read, from the last.
    pub branches: usize,
    pub unsettled: Vec<Unsettled>,
    pub reads: Vec<Read>,
    /// Evaluation gets to the next branch.
    pub demanded: bool,
    /// What the scan ends in, once it has.
    pub end: Option<Analysis>,
}

pub fn no_branches() -> Choosing {
    Choosing {
        branches: 0,
        unsettled: Vec::new(),
        reads: Vec::new(),
        demanded: true,
        end: None,
    }
}

/// The branch at a position, counted from the last.
fn branch_at(branches: &[Branch], j: usize) -> Branch {
    branches[branches.len() - 1 - j]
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

/// A branch whose condition is settled and true.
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
        Some(entry) => {
            let reads = with_read(choosing.reads, condition, choosing.demanded);
            scanned(Choosing {
                branches: choosing.branches + 1,
                unsettled: choosing.unsettled,
                reads: with_read(reads, entry, choosing.demanded),
                demanded: choosing.demanded,
                end: Some(table.entries[entry].analysis.clone()),
            })
        }
    }
}

/// A branch whose condition is settled, and not true.
fn choose_past(condition: usize, end: Option<Analysis>, choosing: Choosing) -> Scanning {
    scanned(Choosing {
        branches: choosing.branches + 1,
        unsettled: choosing.unsettled,
        reads: with_read(choosing.reads, condition, choosing.demanded),
        demanded: choosing.demanded,
        end,
    })
}

fn with_unsettled(mut all: Vec<Unsettled>, condition: usize, body: usize) -> Vec<Unsettled> {
    all.push(Unsettled { condition, body });
    all
}

/// A branch whose condition is not settled.
fn choose_unsettled(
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
        Some(entry) => {
            let outcome = &table.entries[condition].analysis.outcome;
            let yes = is_boolean(outcome, true);
            let no = is_untrue(outcome);
            let reads = with_read(choosing.reads, condition, choosing.demanded);
            scanned(Choosing {
                branches: choosing.branches + 1,
                unsettled: with_unsettled(choosing.unsettled, condition, entry),
                reads: with_read(reads, entry, choosing.demanded && yes),
                demanded: choosing.demanded && no,
                end: None,
            })
        }
    }
}

fn choose_settled(
    layout: &Layout,
    table: &Table,
    condition: usize,
    body: Place,
    choosing: Choosing,
) -> Scanning {
    match &table.entries[condition].analysis.outcome {
        Outcome::Value(Value::Boolean(true)) => {
            choose_body(layout, table, condition, body, choosing)
        }
        Outcome::Value(_) => choose_past(condition, None, choosing),
        Outcome::Veto(reason) => choose_past(condition, Some(fixed(reason.clone())), choosing),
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
        Some(entry) => {
            if is_settled(&table.entries[entry].analysis) {
                choose_settled(layout, table, entry, body, choosing)
            } else {
                choose_unsettled(layout, table, entry, body, choosing)
            }
        }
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
            unsettled: choosing.unsettled,
            reads: with_read(choosing.reads, entry, choosing.demanded),
            demanded: choosing.demanded,
            end: Some(table.entries[entry].analysis.clone()),
        }),
    }
}

fn choose_next(
    layout: &Layout,
    table: &Table,
    frame: usize,
    default: usize,
    branches: &[Branch],
    choosing: Choosing,
) -> Scanning {
    if choosing.branches < branches.len() {
        let b = branch_at(branches, choosing.branches);
        let condition = Place {
            frame,
            term: b.condition,
        };
        let body = Place {
            frame,
            term: b.body,
        };
        choose_branch(layout, table, condition, body, choosing)
    } else {
        let place = Place {
            frame,
            term: default,
        };
        choose_default(layout, table, place, choosing)
    }
}

pub fn read_branches(
    layout: &Layout,
    table: &Table,
    frame: usize,
    default: usize,
    branches: &[Branch],
    choosing: Choosing,
) -> Scanning {
    let mut scanning = scanned(choosing);
    while scanning.need.is_none() && scanning.choosing.end.is_none() {
        scanning = choose_next(layout, table, frame, default, branches, scanning.choosing);
    }
    scanning
}

/// 10.2: the branches that are not settled, from the innermost out.
pub fn fold_branches(table: &Table, unsettled: &[Unsettled], end: Analysis) -> Analysis {
    let mut result = end;
    let mut j = unsettled.len();
    while j > 0 {
        j -= 1;
        let u = unsettled[j];
        result = branch(
            &table.entries[u.condition].analysis,
            &table.entries[u.body].analysis,
            &result,
        );
    }
    result
}
