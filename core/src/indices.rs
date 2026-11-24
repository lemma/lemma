//! Indices: the rows of a list by key (`CORE.md` 7.10).

use crate::answers::{End, Index, Item, KeyEntry, KeyItem, Message, Outcome, Range, Value};
use crate::calendar::Time;
use crate::lists::{sort_indices, Sorting};
use crate::naturals::Order;
use crate::primitives::{boolean, compare_items, end_item, veto};

// The order of keys

fn compare_numbers(a: i64, b: i64) -> Order {
    if a < b {
        Order::Less
    } else if a == b {
        Order::Equal
    } else {
        Order::Greater
    }
}

/// An order, and another one where that is equal.
fn then(first: Order, second: Order) -> Order {
    match first {
        Order::Less => Order::Less,
        Order::Equal => second,
        Order::Greater => Order::Greater,
    }
}

/// Times by their offsets, and then as times of day: an order in which equal times are equal.
fn compare_times(a: Time, b: Time) -> Order {
    then(
        compare_numbers(a.offset, b.offset),
        compare_numbers(a.micros, b.micros),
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

fn compare_points(a: u32, b: u32) -> Order {
    if a < b {
        Order::Less
    } else if a == b {
        Order::Equal
    } else {
        Order::Greater
    }
}

fn compare_lengths(a: usize, b: usize) -> Order {
    if a < b {
        Order::Less
    } else if a == b {
        Order::Equal
    } else {
        Order::Greater
    }
}

/// The order of two texts up to a position, and at it.
fn compare_text_at(before: Order, a: &[u32], b: &[u32], i: usize) -> Order {
    then(before, compare_points(a[i], b[i]))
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
fn compare_ends(a: &End, b: &End) -> Option<Order> {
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
fn compare_keys(a: &[KeyItem], b: &[KeyItem]) -> Option<Order> {
    let mut found = Some(Order::Equal);
    let mut i = 0;
    while i < a.len() {
        found = compare_at(found, a, b, i);
        i += 1;
    }
    found
}

// Matches

fn is_same(order: Option<Order>) -> bool {
    matches!(order, Some(Order::Equal))
}

fn is_before(order: Option<Order>) -> bool {
    matches!(order, Some(Order::Less))
}

fn is_after(order: Option<Order>) -> bool {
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

fn key_matches(key: &[KeyItem], values: &[KeyItem]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < key.len() && all {
        all = matches_at(key, values, i);
        i += 1;
    }
    all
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
fn keys_meet(a: &[KeyItem], b: &[KeyItem]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < a.len() && all {
        all = meet_at(a, b, i);
        i += 1;
    }
    all
}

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

fn with_part(mut key: Vec<KeyItem>, part: KeyItem) -> Vec<KeyItem> {
    key.push(part);
    key
}

/// The values after the first as a key.
fn key_of(values: &[Value]) -> Vec<KeyItem> {
    let mut key = Vec::new();
    let mut i = 1;
    while i < values.len() {
        key = with_part(key, part_at(values, i));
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

/// Some range of the key contains no value, so it matches nothing.
fn matches_nothing(key: &[KeyItem]) -> bool {
    let mut any = false;
    let mut i = 0;
    while i < key.len() && !any {
        any = empty_at(key, i);
        i += 1;
    }
    any
}

fn with_entry(mut entries: Vec<KeyEntry>, entry: KeyEntry) -> Vec<KeyEntry> {
    entries.push(entry);
    entries
}

fn with_position(mut order: Vec<usize>, i: usize) -> Vec<usize> {
    order.push(i);
    order
}

fn index_item(entries: Vec<KeyEntry>, order: Vec<usize>) -> Outcome {
    Outcome::Value(Value::Item(Item::Index(Index { entries, order })))
}

fn entry_of(row: usize, key: Vec<KeyItem>) -> Outcome {
    if matches_nothing(&key) {
        index_item(Vec::new(), Vec::new())
    } else {
        index_item(
            with_entry(Vec::new(), KeyEntry { row, key }),
            with_position(Vec::new(), 0),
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
    with_entry(entries, more[i].clone())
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
    let mut all = true;
    let mut i = 0;
    while i < entries.len() && all {
        all = has_order(entries, i);
        i += 1;
    }
    all
}

/// The key of an entry is before that of another.
pub fn precedes(entries: &[KeyEntry], i: usize, j: usize) -> bool {
    is_before(compare_keys(&entries[i].key, &entries[j].key))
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
