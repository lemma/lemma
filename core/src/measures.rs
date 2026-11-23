//! Measures (`CORE.md` 3.3, 7.8, 7.11).

use crate::answers::{Element, Item, Measure, Message, Outcome, Reason, Value};
use crate::dates::{placed_date, placed_time};
use crate::primitives::{apply, is_positive, range_of, veto};
use crate::programs::{Family, Given, GivenEnd, GivenItem, Operator, Quantity, Scale, Sizing};
use crate::rationals::{self, Exact, Rational};
use crate::types::find_declarer;

/// The scales that are read of the units of a family: those of the dynamic units, in an order.
#[derive(Clone, Copy)]
pub struct Scales<'a> {
    pub families: &'a [Family],
    pub family: usize,
    pub units: &'a [usize],
    pub values: &'a [Value],
}

fn is_dynamic(family: &Family, unit: usize) -> bool {
    matches!(&family.units[unit].scale, Scale::Dynamic(_))
}

fn is_at(units: &[usize], unit: usize, i: usize) -> bool {
    units[i] == unit
}

fn has_unit(units: &[usize], unit: usize) -> bool {
    let mut any = false;
    let mut i = 0;
    while i < units.len() && !any {
        any = is_at(units, unit, i);
        i += 1;
    }
    any
}

fn with_unit(mut units: Vec<usize>, unit: usize) -> Vec<usize> {
    units.push(unit);
    units
}

/// The dynamic units so far, with a unit.
fn add_unit(family: &Family, units: Vec<usize>, unit: usize) -> Vec<usize> {
    if is_dynamic(family, unit) && !has_unit(&units, unit) {
        with_unit(units, unit)
    } else {
        units
    }
}

/// The unit, when it is dynamic.
pub fn unit_alone(family: &Family, unit: usize) -> Vec<usize> {
    add_unit(family, Vec::new(), unit)
}

fn add_end_unit(family: &Family, units: Vec<usize>, end: &GivenEnd) -> Vec<usize> {
    match end {
        GivenEnd::Magnitude(_, unit) => add_unit(family, units, *unit),
        _ => units,
    }
}

fn add_item_unit(family: &Family, units: Vec<usize>, item: &GivenItem) -> Vec<usize> {
    match item {
        GivenItem::Magnitude(_, unit) => add_unit(family, units, *unit),
        GivenItem::Range(a, b) => add_end_unit(family, add_end_unit(family, units, a), b),
        _ => units,
    }
}

fn add_unit_at(family: &Family, units: Vec<usize>, items: &[GivenItem], i: usize) -> Vec<usize> {
    add_item_unit(family, units, &items[i])
}

fn list_units(family: &Family, items: &[GivenItem]) -> Vec<usize> {
    let mut all = Vec::new();
    let mut i = 0;
    while i < items.len() {
        all = add_unit_at(family, all, items, i);
        i += 1;
    }
    all
}

/// The dynamic units that a request value is in, each once, in the order they occur.
pub fn given_units(family: &Family, value: &Given) -> Vec<usize> {
    match value {
        Given::Item(item) => add_item_unit(family, Vec::new(), item),
        Given::List(items) => list_units(family, items),
        Given::Rows(_) => Vec::new(),
    }
}

/// The term by which a definition gives a dynamic unit its scale.
fn scale_term(family: &Family, definition: usize, unit: usize) -> usize {
    match &family.units[unit].scale {
        Scale::Literal(_) => panic!("BUG: a literal scale is no term"),
        Scale::Dynamic(declarers) => match find_declarer(declarers, definition) {
            None => panic!("BUG: an owner does not give a unit its scale"),
            Some(term) => term,
        },
    }
}

fn add_term(
    family: &Family,
    definition: usize,
    units: &[usize],
    terms: Vec<usize>,
    i: usize,
) -> Vec<usize> {
    with_unit(terms, scale_term(family, definition, units[i]))
}

/// The terms of the scales of dynamic units, for a definition.
pub fn scale_terms(family: &Family, definition: usize, units: &[usize]) -> Vec<usize> {
    let mut all = Vec::new();
    let mut i = 0;
    while i < units.len() {
        all = add_term(family, definition, units, all, i);
        i += 1;
    }
    all
}

fn value_at(units: &[usize], values: &[Value], unit: usize, i: usize) -> Option<Rational> {
    if units[i] == unit {
        Some(number_of(&values[i]))
    } else {
        None
    }
}

fn number_of(value: &Value) -> Rational {
    match value {
        Value::Item(Item::Number(q)) => q.clone(),
        _ => panic!("BUG: a scale is no number"),
    }
}

fn find_value(units: &[usize], values: &[Value], unit: usize) -> Option<Rational> {
    let mut found = None;
    let mut i = 0;
    while i < units.len() && found.is_none() {
        found = value_at(units, values, unit, i);
        i += 1;
    }
    found
}

fn unit_scale(family: &Family, scales: Scales, unit: usize) -> Rational {
    match &family.units[unit].scale {
        Scale::Literal(scale) => scale.clone(),
        Scale::Dynamic(_) => match find_value(scales.units, scales.values, unit) {
            None => panic!("BUG: the scale of a unit is not read"),
            Some(scale) => scale,
        },
    }
}

/// The scale of a unit (7.11).
fn scale_of(scales: Scales, unit: usize) -> Rational {
    unit_scale(&scales.families[scales.family], scales, unit)
}

/// A measure of a family and an owner.
#[derive(Clone, Copy)]
pub struct Sized {
    pub family: usize,
    pub owner: Option<usize>,
}

fn measure(sized: Sized, magnitude: Rational) -> Item {
    Item::Measure(Measure {
        magnitude,
        family: sized.family,
        owner: sized.owner,
    })
}

fn measured(sized: Sized, result: Exact) -> Outcome {
    match result {
        Exact::Value(q) => Outcome::Value(Value::Item(measure(sized, q))),
        Exact::TooLarge => veto(Message::BeyondExact),
    }
}

/// 7.11: a number in a unit, for an owner.
pub fn in_unit(scales: Scales, sized: Sized, number: &Rational, unit: usize) -> Outcome {
    let scale = scale_of(scales, unit);
    if is_positive(&scale) {
        measured(sized, rationals::multiply(number, &scale))
    } else {
        veto(Message::ScaleNotPositive)
    }
}

/// 7.11: a measure literal.
pub fn literal(scales: Scales, q: &Quantity, owner: Option<usize>) -> Outcome {
    let sized = Sized {
        family: q.family,
        owner,
    };
    in_unit(scales, sized, &q.number, q.unit)
}

fn magnitude(result: Exact) -> Outcome {
    match result {
        Exact::Value(q) => Outcome::Value(Value::Item(Item::Number(q))),
        Exact::TooLarge => veto(Message::BeyondExact),
    }
}

/// 7.11: the magnitude of a measure in a unit.
pub fn magnitude_in(scales: Scales, q: &Rational, unit: usize) -> Outcome {
    let scale = scale_of(scales, unit);
    if is_positive(&scale) {
        magnitude(rationals::divide(q, &scale))
    } else {
        veto(Message::ScaleNotPositive)
    }
}

/// How a request value is read (7.8): the family and the owner of measures, and the request's
/// offset.
#[derive(Clone, Copy)]
pub struct Reader {
    pub sized: Sized,
    pub offset: i64,
}

fn item(item: Item) -> Outcome {
    Outcome::Value(Value::Item(item))
}

fn given_end(scales: Scales, reader: Reader, end: &GivenEnd) -> Outcome {
    match end {
        GivenEnd::Number(q) => item(Item::Number(q.clone())),
        GivenEnd::Ratio(q) => item(Item::Ratio(q.clone())),
        GivenEnd::Date(d) => item(Item::Date(placed_date(*d, reader.offset))),
        GivenEnd::Time(t) => item(Item::Time(placed_time(*t, reader.offset))),
        GivenEnd::Magnitude(number, unit) => in_unit(scales, reader.sized, number, *unit),
    }
}

fn range_to(lower: Item, upper: Outcome) -> Outcome {
    match upper {
        Outcome::Veto(reason) => Outcome::Veto(reason),
        Outcome::Value(Value::Item(upper)) => range_of(&lower, &upper),
        Outcome::Value(Value::List(_)) => panic!("BUG: an end is a list"),
    }
}

/// The range of two ends, or the first veto.
fn given_range(lower: Outcome, upper: Outcome) -> Outcome {
    match lower {
        Outcome::Veto(reason) => Outcome::Veto(reason),
        Outcome::Value(Value::Item(lower)) => range_to(lower, upper),
        Outcome::Value(Value::List(_)) => panic!("BUG: an end is a list"),
    }
}

fn given_outcome(scales: Scales, reader: Reader, value: &GivenItem) -> Outcome {
    match value {
        GivenItem::Boolean(b) => item(Item::Boolean(*b)),
        GivenItem::Number(q) => item(Item::Number(q.clone())),
        GivenItem::Ratio(q) => item(Item::Ratio(q.clone())),
        GivenItem::Text(text) => item(Item::Text(text.clone())),
        GivenItem::Date(d) => item(Item::Date(placed_date(*d, reader.offset))),
        GivenItem::Time(t) => item(Item::Time(placed_time(*t, reader.offset))),
        GivenItem::Magnitude(number, unit) => in_unit(scales, reader.sized, number, *unit),
        GivenItem::Range(a, b) => {
            given_range(given_end(scales, reader, a), given_end(scales, reader, b))
        }
    }
}

/// The elements of a request list so far, or the first veto.
enum Reading {
    Elements(Vec<Element>),
    Veto(Reason),
}

fn with_element(mut elements: Vec<Element>, item: Item) -> Reading {
    elements.push(Element::Ready(item));
    Reading::Elements(elements)
}

fn add_outcome(elements: Vec<Element>, outcome: Outcome) -> Reading {
    match outcome {
        Outcome::Veto(reason) => Reading::Veto(reason),
        Outcome::Value(Value::Item(item)) => with_element(elements, item),
        Outcome::Value(Value::List(_)) => panic!("BUG: an element is a list"),
    }
}

fn add_given(
    scales: Scales,
    reader: Reader,
    items: &[GivenItem],
    reading: Reading,
    i: usize,
) -> Reading {
    match reading {
        Reading::Veto(reason) => Reading::Veto(reason),
        Reading::Elements(elements) => {
            add_outcome(elements, given_outcome(scales, reader, &items[i]))
        }
    }
}

fn read_list(scales: Scales, reader: Reader, items: &[GivenItem]) -> Reading {
    let mut reading = Reading::Elements(Vec::new());
    let mut i = 0;
    while i < items.len() {
        reading = add_given(scales, reader, items, reading, i);
        i += 1;
    }
    reading
}

fn given_list(scales: Scales, reader: Reader, items: &[GivenItem]) -> Outcome {
    match read_list(scales, reader, items) {
        Reading::Veto(reason) => Outcome::Veto(reason),
        Reading::Elements(elements) => Outcome::Value(Value::List(elements)),
    }
}

/// 7.8: a request value, but for rows.
pub fn given(scales: Scales, reader: Reader, value: &Given) -> Outcome {
    match value {
        Given::Item(item) => given_outcome(scales, reader, item),
        Given::List(items) => given_list(scales, reader, items),
        Given::Rows(_) => panic!("BUG: rows are read as instances"),
    }
}

// Primitives on measures (7.11)

fn base_item(item: &Item) -> Item {
    match item {
        Item::Measure(m) => Item::Number(m.magnitude.clone()),
        _ => item.clone(),
    }
}

/// The base of a value (3.1).
fn base(value: &Value) -> Value {
    match value {
        Value::Item(item) => Value::Item(base_item(item)),
        Value::List(_) => value.clone(),
    }
}

fn add_base(bases: Vec<Value>, values: &[Value], i: usize) -> Vec<Value> {
    with_value(bases, base(&values[i]))
}

fn with_value(mut values: Vec<Value>, value: Value) -> Vec<Value> {
    values.push(value);
    values
}

pub fn bases(values: &[Value]) -> Vec<Value> {
    let mut all = Vec::new();
    let mut i = 0;
    while i < values.len() {
        all = add_base(all, values, i);
        i += 1;
    }
    all
}

/// A primitive on the bases of values; `range` and `member` read them as they are (7.12).
pub fn apply_bases(operator: Operator, values: &[Value]) -> Outcome {
    match operator {
        Operator::Range => apply(operator, values),
        Operator::Member => apply(operator, values),
        _ => apply(operator, &bases(values)),
    }
}

fn owner_of(value: &Value) -> Option<usize> {
    match value {
        Value::Item(Item::Measure(m)) => m.owner,
        _ => None,
    }
}

fn family_of(value: &Value) -> usize {
    match value {
        Value::Item(Item::Measure(m)) => m.family,
        _ => panic!("BUG: a primitive keeps no measure"),
    }
}

/// The family and the owner of the result of a primitive (7.11), with the owner of a fresh one.
fn result_sized(sizing: Sizing, owner: Option<usize>, values: &[Value]) -> Sized {
    match sizing {
        Sizing::Keep(j) => Sized {
            family: family_of(&values[j]),
            owner: owner_of(&values[j]),
        },
        Sizing::Fresh(family, _) => Sized { family, owner },
    }
}

/// A number as a measure.
pub fn sized_outcome(sized: Sized, outcome: Outcome) -> Outcome {
    match outcome {
        Outcome::Value(Value::Item(Item::Number(q))) => {
            Outcome::Value(Value::Item(measure(sized, q)))
        }
        Outcome::Veto(reason) => Outcome::Veto(reason),
        _ => panic!("BUG: a primitive result is no number"),
    }
}

/// 7.11: a primitive whose result is a measure.
pub fn apply_sized(
    operator: Operator,
    sizing: Sizing,
    owner: Option<usize>,
    values: &[Value],
) -> Outcome {
    let sized = result_sized(sizing, owner, values);
    sized_outcome(sized, apply_bases(operator, values))
}
