//! Copies of the data that has no `Clone`: types, measures, lists of numbers. Each is a
//! field-by-field copy, so a copy is equal to its original by the `same_*` functions.

use crate::eval::outcome::Place;
use crate::ir::syntax::{Elem, KeyPart, Meas, Part, RangeOf, Ty};

/// A copy of a list of numbers.
pub fn copy_ids(a: &[usize]) -> Vec<usize> {
    let mut copy = Vec::new();
    let mut i = 0;
    while i < a.len() {
        copy.push(a[i]);
        i += 1;
    }
    copy
}

/// A copy of a dimension.
pub fn copy_dimension(d: &[(usize, i64)]) -> Vec<(usize, i64)> {
    let mut copy = Vec::new();
    let mut i = 0;
    while i < d.len() {
        copy.push(d[i]);
        i += 1;
    }
    copy
}

/// A copy of a measure.
pub fn copy_meas(m: &Meas) -> Meas {
    match m {
        Meas::Ratio => Meas::Ratio,
        Meas::Dimension(d) => Meas::Dimension(copy_dimension(d)),
    }
}

fn copy_range_of(r: &RangeOf) -> RangeOf {
    match r {
        RangeOf::Number => RangeOf::Number,
        RangeOf::Measure(m) => RangeOf::Measure(copy_meas(m)),
    }
}

fn copy_part(p: &Part) -> Part {
    match p {
        Part::Boolean => Part::Boolean,
        Part::Number => Part::Number,
        Part::Text => Part::Text,
        Part::Measure(m) => Part::Measure(copy_meas(m)),
    }
}

fn copy_key_part(p: &KeyPart) -> KeyPart {
    match p {
        KeyPart::Plain(x) => KeyPart::Plain(copy_part(x)),
        KeyPart::Range(x) => KeyPart::Range(copy_part(x)),
    }
}

/// A copy of an element type.
pub fn copy_elem(e: &Elem) -> Elem {
    match e {
        Elem::Boolean => Elem::Boolean,
        Elem::Number => Elem::Number,
        Elem::Text => Elem::Text,
        Elem::Measure(m) => Elem::Measure(copy_meas(m)),
        Elem::Range(r) => Elem::Range(copy_range_of(r)),
        Elem::Inst(ds) => Elem::Inst(copy_ids(ds)),
        Elem::Row(d) => Elem::Row(*d),
    }
}

/// A copy of a type.
pub fn copy_ty(t: &Ty) -> Ty {
    match t {
        Ty::Elem(e) => Ty::Elem(copy_elem(e)),
        Ty::List(e) => Ty::List(copy_elem(e)),
        Ty::Keyed(ds, parts) => {
            let mut copy = Vec::new();
            let mut i = 0;
            while i < parts.len() {
                copy.push(copy_key_part(&parts[i]));
                i += 1;
            }
            Ty::Keyed(copy_ids(ds), copy)
        }
    }
}

/// A copy of a list of numbers from a position on.
pub fn copy_tail(a: &[usize], from: usize) -> Vec<usize> {
    let mut copy = Vec::new();
    let mut i = from;
    while i < a.len() {
        copy.push(a[i]);
        i += 1;
    }
    copy
}

/// A copy of the code points of a text.
pub fn copy_words(a: &[u32]) -> Vec<u32> {
    let mut copy = Vec::new();
    let mut i = 0;
    while i < a.len() {
        copy.push(a[i]);
        i += 1;
    }
    copy
}

/// A list of one number.
pub fn one_id(a: usize) -> Vec<usize> {
    let mut v = Vec::with_capacity(1);
    let first = a;
    v.push(first);
    v
}

/// A list of two numbers.
pub fn two_ids(a: usize, b: usize) -> Vec<usize> {
    let mut v = Vec::with_capacity(2);
    let first = a;
    v.push(first);
    v.push(b);
    v
}

/// A list of one place.
#[inline]
pub fn one_place(p: Place) -> Vec<Place> {
    let mut v = Vec::with_capacity(1);
    let first = p;
    v.push(first);
    v
}

/// A list of two places.
#[inline]
pub fn two_places(p: Place, q: Place) -> Vec<Place> {
    let mut v = Vec::with_capacity(2);
    let first = p;
    v.push(first);
    v.push(q);
    v
}
