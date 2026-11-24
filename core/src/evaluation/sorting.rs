//! Sorting (`CORE.md` 7.10).

use crate::evaluation::keys::precedes;
use crate::evaluation::orders::compare_items;
use crate::evaluation::values::{KeyEntry, Value};
use crate::math::orders::Order;
use crate::vectors::pushed;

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

/// The sorted indices from one up to another.
fn sort_between(sorting: Sorting, low: usize, high: usize) -> Vec<usize> {
    if high - low == 1 {
        pushed(Vec::new(), low)
    } else {
        let middle = low + (high - low) / 2;
        let left = sort_between(sorting, low, middle);
        let right = sort_between(sorting, middle, high);
        merge(sorting, &left, &right)
    }
}

/// The indices of what is sorted, in order, those of equal keys ascending.
pub fn sort_indices(sorting: Sorting) -> Vec<usize> {
    if count(sorting) == 0 {
        Vec::new()
    } else {
        sort_between(sorting, 0, count(sorting))
    }
}
