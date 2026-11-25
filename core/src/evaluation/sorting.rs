//! Sorting (`CORE.md` 7.10).

use crate::evaluation::keys::precedes;
use crate::evaluation::orders::compare_items;
use crate::evaluation::values::{KeyEntry, Value};
use crate::math::orders::Order;
use crate::math::vectors::pushed;

/// The order of two keys, when they have one.
pub fn order(a: &Value, b: &Value) -> Option<Order> {
    match (a, b) {
        (Value::Item(a), Value::Item(b)) => compare_items(a, b),
        _ => panic!("BUG: the keys of a sort have no order"),
    }
}

/// The first key comes before the second, and they are not equal.
fn comes_first(descending: bool, a: &Value, b: &Value) -> bool {
    match order(a, b) {
        Some(Order::Less) => !descending,
        Some(Order::Greater) => descending,
        _ => false,
    }
}

/// What is sorted: keys, which descend or ascend, or the entries of an index.
#[derive(Clone, Copy)]
pub enum Sorting<'a> {
    Values(bool, &'a [Value]),
    Entries(&'a [KeyEntry]),
}

fn count(sorting: Sorting) -> usize {
    match sorting {
        Sorting::Values(_, keys) => keys.len(),
        Sorting::Entries(entries) => entries.len(),
    }
}

/// The first of two positions comes before the second, and they are not equal.
fn is_first(sorting: Sorting, i: usize, j: usize) -> bool {
    match sorting {
        Sorting::Values(descending, keys) => comes_first(descending, &keys[i], &keys[j]),
        Sorting::Entries(entries) => precedes(entries, i, j),
    }
}

/// Which of two sorted lists of indices gives the next.
fn takes_left(sorting: Sorting, left: &[usize], right: &[usize], i: usize, j: usize) -> bool {
    if i == left.len() {
        false
    } else if j == right.len() {
        true
    } else {
        !is_first(sorting, right[j], left[i])
    }
}

/// How far two sorted lists of indices are merged.
struct Merging {
    indices: Vec<usize>,
    left: usize,
    right: usize,
}

fn merge_next(sorting: Sorting, left: &[usize], right: &[usize], merging: Merging) -> Merging {
    if takes_left(sorting, left, right, merging.left, merging.right) {
        Merging {
            indices: pushed(merging.indices, left[merging.left]),
            left: merging.left + 1,
            right: merging.right,
        }
    } else {
        Merging {
            indices: pushed(merging.indices, right[merging.right]),
            left: merging.left,
            right: merging.right + 1,
        }
    }
}

/// Two sorted lists of indices as one, with those of the first before those with an equal key.
fn merge(sorting: Sorting, left: &[usize], right: &[usize]) -> Vec<usize> {
    let mut merging = Merging {
        indices: Vec::new(),
        left: 0,
        right: 0,
    };
    while merging.left < left.len() || merging.right < right.len() {
        merging = merge_next(sorting, left, right, merging);
    }
    merging.indices
}

/// Every index by itself.
fn single_runs(count: usize) -> Vec<Vec<usize>> {
    let mut runs = Vec::new();
    let mut i = 0;
    while i < count {
        runs = pushed(runs, pushed(Vec::new(), i));
        i += 1;
    }
    runs
}

/// The merge of a run and the next, or the last run when there is none.
fn merge_run(sorting: Sorting, runs: &[Vec<usize>], i: usize) -> Vec<usize> {
    if runs.len() - i == 1 {
        merge(sorting, &runs[i], &[])
    } else {
        merge(sorting, &runs[i], &runs[i + 1])
    }
}

/// The runs, every two of them merged.
fn merge_runs(sorting: Sorting, runs: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut merged = Vec::new();
    let mut i = 0;
    while i < runs.len() {
        merged = pushed(merged, merge_run(sorting, runs, i));
        i = after_two(runs.len(), i);
    }
    merged
}

/// The next but one, up to a count.
pub fn after_two(count: usize, i: usize) -> usize {
    if count - i <= 2 {
        count
    } else {
        i + 2
    }
}

/// The indices of what is sorted, in order, those of equal keys ascending.
pub fn sort_indices(sorting: Sorting) -> Vec<usize> {
    let mut runs = single_runs(count(sorting));
    while runs.len() > 1 {
        runs = merge_runs(sorting, &runs);
    }
    if runs.len() == 1 {
        merge(sorting, &runs[0], &[])
    } else {
        Vec::new()
    }
}
