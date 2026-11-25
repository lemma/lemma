//! Keys, their order and what they match (`CORE.md` 7.10).

use crate::evaluation::orders::{compare_items, end_item};
use crate::evaluation::values::{End, KeyEntry, KeyItem, Range};
use crate::math::calendar::Time;
use crate::math::loops::all;
use crate::math::orders::{compare_integers, compare_lengths, compare_words, then, Order};

// The order of keys

/// Times by their offsets, and then as times of day: an order in which equal times are equal.
fn compare_times(a: Time, b: Time) -> Order {
    then(
        compare_integers(a.offset, b.offset),
        compare_integers(a.micros, b.micros),
    )
}

/// `false` is before `true`.
fn compare_booleans(a: bool, b: bool) -> Order {
    if a == b {
        Order::Equal
    } else if b {
        Order::Less
    } else {
        Order::Greater
    }
}

/// The order of two texts up to a position, and at it.
fn compare_text_at(before: Order, a: &[u32], b: &[u32], i: usize) -> Order {
    then(before, compare_words(a[i], b[i]))
}

/// Texts by their code points.
fn compare_texts(a: &[u32], b: &[u32]) -> Order {
    let mut found = Order::Equal;
    let mut i = 0;
    while i < a.len() && i < b.len() {
        found = compare_text_at(found, a, b, i);
        i += 1;
    }
    then(found, compare_lengths(a.len(), b.len()))
}

/// The order of two ends of one kind, when they have one.
pub fn compare_ends(a: &End, b: &End) -> Option<Order> {
    compare_items(&end_item(a), &end_item(b))
}

/// The order of two ends of one kind that are keys themselves.
fn compare_keys_of(a: &End, b: &End) -> Option<Order> {
    match (a, b) {
        (End::Time(a), End::Time(b)) => Some(compare_times(*a, *b)),
        _ => compare_ends(a, b),
    }
}

fn boolean_part(a: bool, b: &KeyItem) -> Option<Order> {
    match b {
        KeyItem::Boolean(b) => Some(compare_booleans(a, *b)),
        _ => panic!("BUG: a boolean is compared with another key"),
    }
}

fn text_part(a: &[u32], b: &KeyItem) -> Option<Order> {
    match b {
        KeyItem::Text(b) => Some(compare_texts(a, b)),
        _ => panic!("BUG: a text is compared with another key"),
    }
}

fn end_part(a: &End, b: &KeyItem) -> Option<Order> {
    match b {
        KeyItem::End(b) => compare_keys_of(a, b),
        _ => panic!("BUG: an end is compared with another key"),
    }
}

/// A range, by where it starts, with another or with a value.
fn range_part(a: &Range, b: &KeyItem) -> Option<Order> {
    match b {
        KeyItem::End(b) => compare_ends(&a.lower, b),
        KeyItem::Range(b) => compare_ends(&a.lower, &b.lower),
        _ => panic!("BUG: a range is compared with another key"),
    }
}

/// The order of two parts of keys.
fn compare_parts(a: &KeyItem, b: &KeyItem) -> Option<Order> {
    match a {
        KeyItem::Boolean(a) => boolean_part(*a, b),
        KeyItem::Text(a) => text_part(a, b),
        KeyItem::End(a) => end_part(a, b),
        KeyItem::Range(a) => range_part(a, b),
    }
}

fn then_after(first: Order, second: Option<Order>) -> Option<Order> {
    if let Some(second) = second {
        return Some(then(first, second));
    }
    None
}

/// An order, and another one where that is equal, when there are both.
fn then_order(first: Option<Order>, second: Option<Order>) -> Option<Order> {
    match first {
        None => None,
        Some(first) => then_after(first, second),
    }
}

fn compare_at(before: Option<Order>, a: &[KeyItem], b: &[KeyItem], i: usize) -> Option<Order> {
    then_order(before, compare_parts(&a[i], &b[i]))
}

/// The order of two keys: that of the first parts that differ. None when some parts have none.
pub fn compare_keys(a: &[KeyItem], b: &[KeyItem]) -> Option<Order> {
    let mut found = Some(Order::Equal);
    let mut i = 0;
    while i < a.len() {
        found = compare_at(found, a, b, i);
        i += 1;
    }
    found
}

// Matches

pub fn is_same(order: Option<Order>) -> bool {
    matches!(order, Some(Order::Equal))
}

fn is_before(order: Option<Order>) -> bool {
    matches!(order, Some(Order::Less))
}

pub fn is_after(order: Option<Order>) -> bool {
    matches!(order, Some(Order::Greater))
}

fn is_in(range: &Range, value: &KeyItem) -> bool {
    match value {
        KeyItem::End(value) => {
            !is_after(compare_ends(&range.lower, value))
                && is_after(compare_ends(&range.upper, value))
        }
        _ => panic!("BUG: a range is compared with another key"),
    }
}

/// The part matches the value: it contains it when it is a range, and is equal to it otherwise.
fn part_matches(part: &KeyItem, value: &KeyItem) -> bool {
    match part {
        KeyItem::Range(range) => is_in(range, value),
        _ => is_same(compare_parts(part, value)),
    }
}

fn matches_at(key: &[KeyItem], values: &[KeyItem], i: usize) -> bool {
    part_matches(&key[i], &values[i])
}

pub fn key_matches(key: &[KeyItem], values: &[KeyItem]) -> bool {
    all(key.len(), |i| matches_at(key, values, i))
}

/// Whether two parts, the second of which does not start before the first, match some value.
fn parts_meet(a: &KeyItem, b: &KeyItem) -> bool {
    match (a, b) {
        (KeyItem::Range(a), KeyItem::Range(b)) => is_after(compare_ends(&a.upper, &b.lower)),
        _ => is_same(compare_parts(a, b)),
    }
}

fn meet_at(a: &[KeyItem], b: &[KeyItem], i: usize) -> bool {
    parts_meet(&a[i], &b[i])
}

/// Whether two keys, the second of which is not before the first, match some values.
pub fn keys_meet(a: &[KeyItem], b: &[KeyItem]) -> bool {
    all(a.len(), |i| meet_at(a, b, i))
}

/// The key of an entry is before that of another.
pub fn precedes(entries: &[KeyEntry], i: usize, j: usize) -> bool {
    is_before(compare_keys(&entries[i].key, &entries[j].key))
}
