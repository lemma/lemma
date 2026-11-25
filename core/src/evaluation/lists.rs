//! Lists (`CORE.md` 7.10).

use crate::evaluation::outcomes::veto;
use crate::evaluation::sorting::{order, sort_indices, Sorting};
use crate::evaluation::values::{Element, Item, Message, Outcome, Place, Value};
use crate::math::loops::all;
use crate::math::naturals::{limb_count, lowest_limb};
use crate::math::rationals;
use crate::math::rationals::Rational;
use crate::math::vectors::pushed;

fn append_element(elements: Vec<Element>, more: &[Element], i: usize) -> Vec<Element> {
    pushed(elements, more[i].clone())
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
        (lowest_limb(&a.numerator) as usize).min(b)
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
    pushed(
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
        all = pushed(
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
        all = pushed(all, Element::Ready(Item::Instance(first + 2 * j + 1)));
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

fn has_order(keys: &[Value], i: usize) -> bool {
    order(&keys[0], &keys[i]).is_some()
}

/// Every key has an order with the first, and so with every other.
fn have_order(keys: &[Value]) -> bool {
    all(keys.len(), |i| has_order(keys, i))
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
