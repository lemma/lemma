//! Lists (`CORE.md` 7.10).

use crate::answers::{Element, Item, Message, Outcome, Place, Value};
use crate::naturals::{limb_count, lowest_limb, Order};
use crate::primitives::{amount, apply, veto};
use crate::programs::{Amount, GivenItem, Operator};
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

/// 7.8: a request value that is no list.
pub fn given_item(g: &GivenItem) -> Item {
    match g {
        GivenItem::Boolean(b) => Item::Boolean(*b),
        GivenItem::Number(q) => Item::Number(q.clone()),
        GivenItem::Ratio(q) => Item::Ratio(q.clone()),
        GivenItem::Magnitude(_, _) => panic!("BUG: a magnitude is read without a scale"),
    }
}

fn add_given(elements: Vec<Element>, items: &[GivenItem], i: usize) -> Vec<Element> {
    with_element(elements, Element::Ready(given_item(&items[i])))
}

/// 7.8: a request value that is a list.
pub fn given_elements(items: &[GivenItem]) -> Vec<Element> {
    let mut all = Vec::new();
    let mut i = 0;
    while i < items.len() {
        all = add_given(all, items, i);
        i += 1;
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

fn order_items(a: &Item, b: &Item) -> Order {
    match (a, b) {
        (Item::Number(a), Item::Number(b)) => rationals::compare(a, b),
        (Item::Ratio(a), Item::Ratio(b)) => rationals::compare(a, b),
        (Item::Measure(a), Item::Measure(b)) => rationals::compare(&a.magnitude, &b.magnitude),
        _ => panic!("BUG: the keys of a sort have no order"),
    }
}

fn order(a: &Value, b: &Value) -> Order {
    match (a, b) {
        (Value::Item(a), Value::Item(b)) => order_items(a, b),
        _ => panic!("BUG: the keys of a sort have no order"),
    }
}

/// The first key comes before the second, and they are not equal.
fn comes_first(descending: bool, a: &Value, b: &Value) -> bool {
    match order(a, b) {
        Order::Less => !descending,
        Order::Equal => false,
        Order::Greater => descending,
    }
}

fn with_index(mut indices: Vec<usize>, i: usize) -> Vec<usize> {
    indices.push(i);
    indices
}

/// The indices so far, and whether the new one is among them.
struct Inserting {
    indices: Vec<usize>,
    inserted: bool,
}

fn insert_before(
    inserting: Inserting,
    descending: bool,
    keys: &[Value],
    i: usize,
    next: usize,
) -> Inserting {
    if !inserting.inserted && comes_first(descending, &keys[i], &keys[next]) {
        Inserting {
            indices: with_index(with_index(inserting.indices, i), next),
            inserted: true,
        }
    } else {
        Inserting {
            indices: with_index(inserting.indices, next),
            inserted: inserting.inserted,
        }
    }
}

fn insert_last(inserting: Inserting, i: usize) -> Vec<usize> {
    if inserting.inserted {
        inserting.indices
    } else {
        with_index(inserting.indices, i)
    }
}

/// The sorted indices with one more, after those with an equal key.
fn insert(descending: bool, keys: &[Value], sorted: &[usize], i: usize) -> Vec<usize> {
    let mut inserting = Inserting {
        indices: Vec::new(),
        inserted: false,
    };
    let mut k = 0;
    while k < sorted.len() {
        inserting = insert_before(inserting, descending, keys, i, sorted[k]);
        k += 1;
    }
    insert_last(inserting, i)
}

fn sort_indices(descending: bool, keys: &[Value]) -> Vec<usize> {
    let mut sorted = Vec::new();
    let mut i = 0;
    while i < keys.len() {
        sorted = insert(descending, keys, &sorted, i);
        i += 1;
    }
    sorted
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
pub fn sorted(descending: bool, elements: &[Element], keys: &[Value]) -> Vec<Element> {
    pick(elements, &sort_indices(descending, keys))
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
