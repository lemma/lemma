//! Sets of keys that are waited for, as ascending lists (`CORE.md` 3.2).

use crate::evaluation::sorting::after_two;
use crate::evaluation::values::{Lack, Need, Place};
use crate::math::vectors::pushed;

/// The order of two keys: by frame, then by term.
fn place_before(a: Place, b: Place) -> bool {
    if a.frame < b.frame {
        true
    } else if a.frame == b.frame {
        a.term < b.term
    } else {
        false
    }
}

fn is_missing(lack: Lack) -> bool {
    matches!(lack, Lack::Missing)
}

fn is_refused(lack: Lack) -> bool {
    matches!(lack, Lack::Refused(_))
}

/// Refusals by their messages, after the others.
fn refused_before(message: usize, lack: Lack) -> bool {
    match lack {
        Lack::Refused(other) => message < other,
        _ => false,
    }
}

/// The order of what is wrong with a key.
fn lack_before(a: Lack, b: Lack) -> bool {
    match a {
        Lack::Missing => !is_missing(b),
        Lack::Shape => is_refused(b),
        Lack::Refused(message) => refused_before(message, b),
    }
}

/// By key, then by what is wrong there.
fn before(a: Need, b: Need) -> bool {
    if place_before(a.place, b.place) {
        true
    } else if place_before(b.place, a.place) {
        false
    } else {
        lack_before(a.lack, b.lack)
    }
}

/// Which of two lists gives the next element of their union.
#[derive(Clone, Copy)]
enum From {
    Left,
    Right,
    Both,
}

fn next(a: &[Need], b: &[Need], i: usize, j: usize) -> From {
    if i == a.len() {
        From::Right
    } else if j == b.len() || before(a[i], b[j]) {
        From::Left
    } else if before(b[j], a[i]) {
        From::Right
    } else {
        From::Both
    }
}

/// The set of one element.
pub fn one(need: Need) -> Vec<Need> {
    pushed(Vec::new(), need)
}

fn more(a: &[Need], b: &[Need], i: usize, j: usize) -> bool {
    i < a.len() || j < b.len()
}

/// The union of two ascending lists, ascending.
fn union(a: &[Need], b: &[Need]) -> Vec<Need> {
    let mut all = Vec::new();
    let mut i = 0;
    let mut j = 0;
    while more(a, b, i, j) {
        match next(a, b, i, j) {
            From::Left => {
                all.push(a[i]);
                i += 1;
            }
            From::Right => {
                all.push(b[j]);
                j += 1;
            }
            From::Both => {
                all.push(a[i]);
                i += 1;
                j += 1;
            }
        }
    }
    all
}

// Unions of many sets

/// The first need of a list is after the last of a run.
fn continues(run: &[Need], needs: &[Need]) -> bool {
    run.is_empty() || needs.is_empty() || before(run[run.len() - 1], needs[0])
}

fn continues_last(runs: &[Vec<Need>], needs: &[Need]) -> bool {
    !runs.is_empty() && continues(&runs[runs.len() - 1], needs)
}

fn extend_last(mut runs: Vec<Vec<Need>>, needs: &[Need]) -> Vec<Vec<Need>> {
    let last = runs.len() - 1;
    let mut i = 0;
    while i < needs.len() {
        runs[last].push(needs[i]);
        i += 1;
    }
    runs
}

/// Ascending runs with one more set, which extends the last of them when all of it is after that.
pub fn with_set(runs: Vec<Vec<Need>>, needs: &[Need]) -> Vec<Vec<Need>> {
    if continues_last(&runs, needs) {
        extend_last(runs, needs)
    } else {
        extend_last(pushed(runs, Vec::new()), needs)
    }
}

/// The union of a run and the next, or the last run when there is none.
fn merge_run(runs: &[Vec<Need>], i: usize) -> Vec<Need> {
    if runs.len() - i == 1 {
        union(&runs[i], &[])
    } else {
        union(&runs[i], &runs[i + 1])
    }
}

/// The runs, every two of them merged.
fn merge_runs(runs: &[Vec<Need>]) -> Vec<Vec<Need>> {
    let mut merged = Vec::new();
    let mut i = 0;
    while i < runs.len() {
        merged = pushed(merged, merge_run(runs, i));
        i = after_two(runs.len(), i);
    }
    merged
}

/// The set of all that ascending runs have.
pub fn set_of(runs: Vec<Vec<Need>>) -> Vec<Need> {
    let mut all = runs;
    while all.len() > 1 {
        all = merge_runs(&all);
    }
    if all.len() == 1 {
        union(&all[0], &[])
    } else {
        Vec::new()
    }
}
