//! Indices: the rows of a list by key (`CORE.md` 7.10).

use crate::evaluation::keys::{
    compare_ends, compare_keys, is_after, is_same, key_matches, keys_meet,
};
use crate::evaluation::outcomes::{boolean, veto};
use crate::evaluation::sorting::{sort_indices, Sorting};
use crate::evaluation::values::{
    End, Index, Item, KeyEntry, KeyItem, Message, Outcome, Range, Value,
};
use crate::math::loops::{all, any};
use crate::math::vectors::pushed;

// Entries

/// An end without its owner.
fn unowned(end: &End) -> End {
    match end {
        End::Measure(m) => End::Number(m.magnitude.clone()),
        _ => end.clone(),
    }
}

fn range_key(range: &Range) -> KeyItem {
    KeyItem::Range(Range {
        lower: unowned(&range.lower),
        upper: unowned(&range.upper),
    })
}

/// A value, that is the base of one, as a part of a key.
fn part_of(value: &Item) -> KeyItem {
    match value {
        Item::Boolean(b) => KeyItem::Boolean(*b),
        Item::Number(q) => KeyItem::End(End::Number(q.clone())),
        Item::Ratio(q) => KeyItem::End(End::Ratio(q.clone())),
        Item::Text(text) => KeyItem::Text(text.clone()),
        Item::Date(d) => KeyItem::End(End::Date(*d)),
        Item::Time(t) => KeyItem::End(End::Time(*t)),
        Item::Range(range) => range_key(range),
        Item::Instance(_) => panic!("BUG: an instance is no key"),
        Item::Measure(_) => panic!("BUG: a measure is no base"),
        Item::Index(_) => panic!("BUG: an index is no key"),
    }
}

fn part_at(values: &[Value], i: usize) -> KeyItem {
    match &values[i] {
        Value::Item(item) => part_of(item),
        Value::List(_) => panic!("BUG: a list is no key"),
    }
}

/// The values after the first as a key.
fn key_of(values: &[Value]) -> Vec<KeyItem> {
    let mut key = Vec::new();
    let mut i = 1;
    while i < values.len() {
        key = pushed(key, part_at(values, i));
        i += 1;
    }
    key
}

/// The range contains no value.
fn is_empty_part(part: &KeyItem) -> bool {
    match part {
        KeyItem::Range(range) => is_same(compare_ends(&range.lower, &range.upper)),
        _ => false,
    }
}

fn empty_at(key: &[KeyItem], i: usize) -> bool {
    is_empty_part(&key[i])
}

/// Some range of the key contains no value, so the key would match nothing.
fn matches_nothing(key: &[KeyItem]) -> bool {
    any(key.len(), |i| empty_at(key, i))
}

fn index_item(entries: Vec<KeyEntry>, order: Vec<usize>) -> Outcome {
    Outcome::Value(Value::Item(Item::Index(Index { entries, order })))
}

fn entry_of(row: usize, key: Vec<KeyItem>) -> Outcome {
    if matches_nothing(&key) {
        veto(Message::EmptyKey)
    } else {
        index_item(
            pushed(Vec::new(), KeyEntry { row, key }),
            pushed(Vec::new(), 0),
        )
    }
}

/// `entry`: the index of one instance, by the values after it.
pub fn entry(values: &[Value]) -> Outcome {
    match &values[0] {
        Value::Item(Item::Instance(row)) => entry_of(*row, key_of(values)),
        _ => panic!("BUG: an entry is of no instance"),
    }
}

// Indices

fn append_entry(entries: Vec<KeyEntry>, more: &[KeyEntry], i: usize) -> Vec<KeyEntry> {
    pushed(entries, more[i].clone())
}

fn append_entries(entries: Vec<KeyEntry>, more: &[KeyEntry]) -> Vec<KeyEntry> {
    let mut all = entries;
    let mut i = 0;
    while i < more.len() {
        all = append_entry(all, more, i);
        i += 1;
    }
    all
}

fn append_index(entries: Vec<KeyEntry>, values: &[Value], i: usize) -> Vec<KeyEntry> {
    match &values[i] {
        Value::Item(Item::Index(index)) => append_entries(entries, &index.entries),
        _ => panic!("BUG: an entry is no index"),
    }
}

/// The entries of indices.
fn entries_of(values: &[Value]) -> Vec<KeyEntry> {
    let mut all = Vec::new();
    let mut i = 0;
    while i < values.len() {
        all = append_index(all, values, i);
        i += 1;
    }
    all
}

fn has_order(entries: &[KeyEntry], i: usize) -> bool {
    compare_keys(&entries[0].key, &entries[i].key).is_some()
}

/// Every key has an order with the first, and so with every other.
fn have_order(entries: &[KeyEntry]) -> bool {
    all(entries.len(), |i| has_order(entries, i))
}

/// Two entries next to each other in the order have keys that match some values.
fn conflicts_at(entries: &[KeyEntry], order: &[usize], i: usize) -> bool {
    keys_meet(&entries[order[i]].key, &entries[order[i + 1]].key)
}

/// Some two entries have keys that match some values.
fn has_conflict(entries: &[KeyEntry], order: &[usize]) -> bool {
    let mut any = false;
    let mut i = 0;
    while i + 1 < order.len() && !any {
        any = conflicts_at(entries, order, i);
        i += 1;
    }
    any
}

fn index_of(entries: Vec<KeyEntry>, order: Vec<usize>) -> Outcome {
    if has_conflict(&entries, &order) {
        veto(Message::DuplicateKey)
    } else {
        index_item(entries, order)
    }
}

fn ordered_index(entries: Vec<KeyEntry>) -> Outcome {
    if have_order(&entries) {
        let order = sort_indices(Sorting::Entries(&entries));
        index_of(entries, order)
    } else {
        veto(Message::NoOrdering)
    }
}

/// `index`: the entries of indices.
pub fn index(values: &[Value]) -> Outcome {
    ordered_index(entries_of(values))
}

fn unique_entries(entries: &[KeyEntry]) -> Outcome {
    if have_order(entries) {
        boolean(!has_conflict(
            entries,
            &sort_indices(Sorting::Entries(entries)),
        ))
    } else {
        veto(Message::NoOrdering)
    }
}

/// `unique`: no two entries of indices have keys that match some values.
pub fn unique(values: &[Value]) -> Outcome {
    unique_entries(&entries_of(values))
}

// Lookups

/// Where the entries are that are not after some values: from `low` on up to `high`.
struct Search {
    low: usize,
    high: usize,
}

fn search_next(index: &Index, values: &[KeyItem], search: Search) -> Search {
    let middle = search.low + (search.high - search.low) / 2;
    if is_after(compare_keys(
        &index.entries[index.order[middle]].key,
        values,
    )) {
        Search {
            low: search.low,
            high: middle,
        }
    } else {
        Search {
            low: middle + 1,
            high: search.high,
        }
    }
}

/// The number of entries that are not after the values.
fn search(index: &Index, values: &[KeyItem]) -> usize {
    let mut search = Search {
        low: 0,
        high: index.order.len(),
    };
    while search.low < search.high {
        search = search_next(index, values, search);
    }
    search.low
}

fn found(entry: &KeyEntry, values: &[KeyItem]) -> Outcome {
    if key_matches(&entry.key, values) {
        Outcome::Value(Value::Item(Item::Instance(entry.row)))
    } else {
        veto(Message::NoMatch)
    }
}

/// The last entry that is not after the values.
fn find_last(index: &Index, values: &[KeyItem], count: usize) -> Outcome {
    if count == 0 {
        veto(Message::NoMatch)
    } else {
        found(&index.entries[index.order[count - 1]], values)
    }
}

fn find_entry(index: &Index, values: &[KeyItem]) -> Outcome {
    if index.entries.is_empty() {
        veto(Message::NoMatch)
    } else if compare_keys(&index.entries[0].key, values).is_none() {
        veto(Message::NoOrdering)
    } else {
        find_last(index, values, search(index, values))
    }
}

/// `lookup`: the instance in an index whose key matches the values after it.
pub fn lookup(values: &[Value]) -> Outcome {
    match &values[0] {
        Value::Item(Item::Index(index)) => find_entry(index, &key_of(values)),
        _ => panic!("BUG: a lookup is in no index"),
    }
}
