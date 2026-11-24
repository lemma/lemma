//! Lists (`CORE.md` 7.10).

use crate::answers::{Element, Item, KeyEntry, Message, Outcome, Place, Value};
use crate::indices::precedes;
use crate::naturals::{limb_count, lowest_limb, Order};
use crate::primitives::{amount, apply, compare_items, veto};
use crate::programs::{Amount, Operator};
use crate::rationals::{self, Rational};

fn with_element(mut elements: Vec<Element>, element: Element) -> Vec<Element> {
    elements.push(element);
    elements
}

fn append_element(elements: Vec<Element>, more: &[Element], i: usize) -> Vec<Element> {
    with_element(elements, more[i].clone())
}

/// The elements, and then the first `count` of others.
fn append_first(elements: Vec<Element>, more: &[Element], count: usize) -> Vec<Element> {
    let mut all = elements;
    let mut i = 0;
    while i < count {
        all = append_element(all, more, i);
        i += 1;
    }
    all
}

pub fn copied(elements: &[Element]) -> Vec<Element> {
    append_first(Vec::new(), elements, elements.len())
}

/// `++`.
pub fn append(a: &[Element], b: &[Element]) -> Vec<Element> {
    append_first(append_first(Vec::new(), a, a.len()), b, b.len())
}

/// The least of a whole number of at least zero and another number.
fn least(a: &Rational, b: usize) -> usize {
    if limb_count(&a.numerator) > 1 {
        b
    } else {
        smaller(lowest_limb(&a.numerator) as usize, b)
    }
}

fn smaller(a: usize, b: usize) -> usize {
    if a < b {
        a
    } else {
        b
    }
}

/// `top`.
pub fn top(elements: &[Element], count: &Rational) -> Outcome {
    if rationals::is_negative(count) || !rationals::is_integer(count) {
        veto(Message::CountNotWhole)
    } else {
        Outcome::Value(Value::List(append_first(
            Vec::new(),
            elements,
            least(count, elements.len()),
        )))
    }
}

fn place_element(elements: Vec<Element>, frame: usize, terms: &[usize], i: usize) -> Vec<Element> {
    with_element(
        elements,
        Element::Place(Place {
            frame,
            term: terms[i],
        }),
    )
}

/// The elements of a list literal.
pub fn literal(frame: usize, terms: &[usize]) -> Vec<Element> {
    let mut all = Vec::new();
    let mut i = 0;
    while i < terms.len() {
        all = place_element(all, frame, terms, i);
        i += 1;
    }
    all
}

/// The elements of a `map`: a term in a number of frames, from the first.
pub fn mapped(first: usize, count: usize, term: usize) -> Vec<Element> {
    let mut all = Vec::new();
    let mut j = 0;
    while j < count {
        all = with_element(
            all,
            Element::Place(Place {
                frame: first + j,
                term,
            }),
        );
        j += 1;
    }
    all
}

/// The elements for rows: every other frame is the instance frame of one.
pub fn row_elements(first: usize, count: usize) -> Vec<Element> {
    let mut all = Vec::new();
    let mut j = 0;
    while j < count {
        all = with_element(all, Element::Ready(Item::Instance(first + 2 * j + 1)));
        j += 1;
    }
    all
}

fn is_true(value: &Value) -> bool {
    match value {
        Value::Item(Item::Boolean(b)) => *b,
        _ => false,
    }
}

fn keep(elements: Vec<Element>, all: &[Element], conditions: &[Value], i: usize) -> Vec<Element> {
    if is_true(&conditions[i]) {
        append_element(elements, all, i)
    } else {
        elements
    }
}

/// `filter`: the elements whose condition is true.
pub fn kept(elements: &[Element], conditions: &[Value]) -> Vec<Element> {
    let mut all = Vec::new();
    let mut i = 0;
    while i < conditions.len() {
        all = keep(all, elements, conditions, i);
        i += 1;
    }
    all
}

// `sort`

/// The order of two keys, when they have one.
fn order(a: &Value, b: &Value) -> Option<Order> {
    match (a, b) {
        (Value::Item(a), Value::Item(b)) => compare_items(a, b),
        _ => panic!("BUG: the keys of a sort have no order"),
    }
}

fn has_order(keys: &[Value], i: usize) -> bool {
    order(&keys[0], &keys[i]).is_some()
}

/// Every key has an order with the first, and so with every other.
fn have_order(keys: &[Value]) -> bool {
    let mut all = true;
    let mut i = 0;
    while i < keys.len() && all {
        all = has_order(keys, i);
        i += 1;
    }
    all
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

fn with_index(mut indices: Vec<usize>, i: usize) -> Vec<usize> {
    indices.push(i);
    indices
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
            indices: with_index(merging.indices, left[merging.left]),
            left: merging.left + 1,
            right: merging.right,
        }
    } else {
        Merging {
            indices: with_index(merging.indices, right[merging.right]),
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
        with_index(Vec::new(), low)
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

fn pick(elements: &[Element], indices: &[usize]) -> Vec<Element> {
    let mut all = Vec::new();
    let mut k = 0;
    while k < indices.len() {
        all = append_element(all, elements, indices[k]);
        k += 1;
    }
    all
}

/// `sort`: the elements by their keys.
pub fn sorted(descending: bool, elements: &[Element], keys: &[Value]) -> Outcome {
    if have_order(keys) {
        Outcome::Value(Value::List(pick(
            elements,
            &sort_indices(Sorting::Values(descending, keys)),
        )))
    } else {
        veto(Message::NoOrdering)
    }
}

// `sum` and `product`

fn fold_value(operator: Operator, total: Outcome, value: &Value) -> Outcome {
    match total {
        Outcome::Veto(reason) => Outcome::Veto(reason),
        Outcome::Value(total) => apply(operator, &[total, value.clone()]),
    }
}

fn fold_next(operator: Operator, total: Outcome, values: &[Value], i: usize) -> Outcome {
    fold_value(operator, total, &values[i])
}

fn fold(operator: Operator, first: Item, values: &[Value]) -> Outcome {
    let mut total = Outcome::Value(Value::Item(first));
    let mut i = 0;
    while i < values.len() {
        total = fold_next(operator, total, values, i);
        i += 1;
    }
    total
}

pub fn sum(kind: Amount, values: &[Value]) -> Outcome {
    fold(Operator::Add, amount(kind, rationals::zero()), values)
}

pub fn product(kind: Amount, values: &[Value]) -> Outcome {
    if values.is_empty() {
        veto(Message::ListEmpty)
    } else {
        fold(Operator::Multiply, amount(kind, rationals::one()), values)
    }
}
