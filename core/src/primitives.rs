//! The primitives (`CORE.md` 8).

use crate::answers::{Element, End, Item, Message, Outcome, Range, Reason, Value};
use crate::approximate::{self, Approximation};
use crate::dates;
use crate::indices;
use crate::lists::{append, top};
use crate::naturals::Order;
use crate::programs::{Amount, Operator};
use crate::rationals::{self, Exact, Rational};

pub fn amount(kind: Amount, q: Rational) -> Item {
    match kind {
        Amount::Number => Item::Number(q),
        Amount::Ratio => Item::Ratio(q),
    }
}

fn value(kind: Amount, q: Rational) -> Outcome {
    Outcome::Value(Value::Item(amount(kind, q)))
}

pub fn boolean(b: bool) -> Outcome {
    Outcome::Value(Value::Item(Item::Boolean(b)))
}

pub fn veto(message: Message) -> Outcome {
    Outcome::Veto(Reason::Computation(message))
}

/// A result of exact arithmetic (8.2).
fn exact(amount: Amount, result: Exact) -> Outcome {
    match result {
        Exact::Value(q) => value(amount, q),
        Exact::TooLarge => veto(Message::BeyondExact),
    }
}

fn divide(amount: Amount, a: &Rational, b: &Rational) -> Outcome {
    if rationals::is_zero(b) {
        veto(Message::DivisionByZero)
    } else {
        exact(amount, rationals::divide(a, b))
    }
}

fn modulo(amount: Amount, a: &Rational, b: &Rational) -> Outcome {
    if rationals::is_zero(b) {
        veto(Message::DivisionByZero)
    } else {
        exact(amount, rationals::modulo(a, b))
    }
}

pub fn is_positive(a: &Rational) -> bool {
    !rationals::is_negative(a) && !rationals::is_zero(a)
}

fn round(amount: Amount, a: &Rational, step: &Rational) -> Outcome {
    if is_positive(step) {
        exact(amount, rationals::round(a, step))
    } else {
        veto(Message::StepNotPositive)
    }
}

fn floor(amount: Amount, a: &Rational, step: &Rational) -> Outcome {
    if is_positive(step) {
        exact(amount, rationals::floor(a, step))
    } else {
        veto(Message::StepNotPositive)
    }
}

fn ceiling(amount: Amount, a: &Rational, step: &Rational) -> Outcome {
    if is_positive(step) {
        exact(amount, rationals::ceiling(a, step))
    } else {
        veto(Message::StepNotPositive)
    }
}

/// A result of an approximate function (8.3).
fn approximated(kind: Amount, result: Approximation) -> Outcome {
    match result {
        Approximation::Value(q) => value(kind, q),
        Approximation::TooLarge => veto(Message::BeyondExact),
        Approximation::OutsideDomain => veto(Message::OutsideDomain),
        Approximation::DivisionByZero => veto(Message::DivisionByZero),
        Approximation::NotDecided => veto(Message::NotDecided),
    }
}

pub fn is_less(order: Order) -> bool {
    match order {
        Order::Less => true,
        Order::Equal => false,
        Order::Greater => false,
    }
}

pub fn is_greater(order: Order) -> bool {
    match order {
        Order::Less => false,
        Order::Equal => false,
        Order::Greater => true,
    }
}

/// `lt`, `le`, `gt`, `ge` and `is` of an order (8.2).
pub fn holds(operator: Operator, order: Order) -> bool {
    let less = is_less(order);
    let greater = is_greater(order);
    match operator {
        Operator::Less => less,
        Operator::AtMost => !greater,
        Operator::Greater => greater,
        Operator::AtLeast => !less,
        Operator::Is => !less && !greater,
        _ => panic!("BUG: the operator is not of an order"),
    }
}

fn ordered(operator: Operator, a: &Rational, b: &Rational) -> Outcome {
    boolean(holds(operator, rationals::compare(a, b)))
}

/// The operators on two numbers of one amount (8.2).
fn arithmetic(operator: Operator, amount: Amount, a: &Rational, b: &Rational) -> Outcome {
    match operator {
        Operator::Add => exact(amount, rationals::add(a, b)),
        Operator::Subtract => exact(amount, rationals::subtract(a, b)),
        Operator::Multiply => exact(amount, rationals::multiply(a, b)),
        Operator::Divide => divide(amount, a, b),
        Operator::Modulo => modulo(amount, a, b),
        Operator::Round => round(amount, a, b),
        Operator::Floor => floor(amount, a, b),
        Operator::Ceiling => ceiling(amount, a, b),
        Operator::Power => approximated(amount, approximate::power(a, b)),
        _ => ordered(operator, a, b),
    }
}

/// The operators on a number and a ratio (8.2).
fn mixed(operator: Operator, amount: Amount, a: &Rational, b: &Rational) -> Outcome {
    match operator {
        Operator::Multiply => exact(Amount::Number, rationals::multiply(a, b)),
        Operator::Divide => divide(amount, a, b),
        Operator::Power => approximated(amount, approximate::power(a, b)),
        _ => panic!("BUG: no row takes a number and a ratio"),
    }
}

/// The operators on one number (8.2).
fn single(operator: Operator, amount: Amount, a: &Rational) -> Outcome {
    match operator {
        Operator::Absolute => value(amount, rationals::absolute(a)),
        Operator::Round => round(amount, a, &rationals::one()),
        Operator::Floor => floor(amount, a, &rationals::one()),
        Operator::Ceiling => ceiling(amount, a, &rationals::one()),
        Operator::ToNumber => value(Amount::Number, a.clone()),
        Operator::ToRatio => value(Amount::Ratio, a.clone()),
        Operator::Sqrt => approximated(amount, approximate::sqrt(a)),
        Operator::Sin => approximated(amount, approximate::sin(a)),
        Operator::Cos => approximated(amount, approximate::cos(a)),
        Operator::Tan => approximated(amount, approximate::tan(a)),
        Operator::Asin => approximated(amount, approximate::asin(a)),
        Operator::Acos => approximated(amount, approximate::acos(a)),
        Operator::Atan => approximated(amount, approximate::atan(a)),
        Operator::Log => approximated(amount, approximate::log(a)),
        Operator::Exp => approximated(amount, approximate::exp(a)),
        _ => panic!("BUG: no row takes one number"),
    }
}

/// The operators on two booleans (8.2).
fn booleans(operator: Operator, a: bool, b: bool) -> Outcome {
    match operator {
        Operator::Is => boolean(a == b),
        _ => panic!("BUG: no row takes two booleans"),
    }
}

fn unary(operator: Operator, a: &Item) -> Outcome {
    match a {
        Item::Boolean(b) => boolean(!*b),
        Item::Number(q) => single(operator, Amount::Number, q),
        Item::Ratio(q) => single(operator, Amount::Ratio, q),
        Item::Text(text) => dates::text_length(text),
        Item::Date(d) => dates::one_date(operator, *d),
        Item::Range(range) => one_range(operator, range),
        Item::Instance(_) => panic!("BUG: no row takes an instance"),
        Item::Measure(_) => panic!("BUG: no row takes a measure"),
        Item::Index(_) => panic!("BUG: no row takes an index"),
        Item::Time(_) => panic!("BUG: no row takes one time"),
    }
}

/// An end as a value.
pub fn end_item(end: &End) -> Item {
    match end {
        End::Number(q) => Item::Number(q.clone()),
        End::Ratio(q) => Item::Ratio(q.clone()),
        End::Date(d) => Item::Date(*d),
        End::Time(t) => Item::Time(*t),
        End::Measure(m) => Item::Measure(m.clone()),
    }
}

/// The operators on one range (7.12, 8.2).
fn one_range(operator: Operator, range: &Range) -> Outcome {
    match operator {
        Operator::Lower => Outcome::Value(Value::Item(end_item(&range.lower))),
        Operator::Upper => Outcome::Value(Value::Item(end_item(&range.upper))),
        _ => dates::one_range(operator, range),
    }
}

fn boolean_first(operator: Operator, a: bool, b: &Item) -> Outcome {
    match b {
        Item::Boolean(b) => booleans(operator, a, *b),
        _ => panic!("BUG: no row takes a boolean and another value"),
    }
}

fn number_first(operator: Operator, a: &Rational, b: &Item) -> Outcome {
    match b {
        Item::Number(b) => arithmetic(operator, Amount::Number, a, b),
        Item::Ratio(b) => mixed(operator, Amount::Number, a, b),
        _ => panic!("BUG: no row takes a number and another value"),
    }
}

fn ratio_first(operator: Operator, a: &Rational, b: &Item) -> Outcome {
    match b {
        Item::Ratio(b) => arithmetic(operator, Amount::Ratio, a, b),
        Item::Number(b) => mixed(operator, Amount::Ratio, a, b),
        _ => panic!("BUG: no row takes a ratio and another value"),
    }
}

/// The operators that take a first item and an item of another kind.
fn binary(operator: Operator, a: &Item, b: &Item) -> Outcome {
    match a {
        Item::Boolean(a) => boolean_first(operator, *a, b),
        Item::Number(a) => number_first(operator, a, b),
        Item::Ratio(a) => ratio_first(operator, a, b),
        Item::Text(a) => dates::text_first(operator, a, b),
        Item::Date(a) => dates::date_first(operator, *a, b),
        Item::Time(a) => dates::time_first(operator, *a, b),
        Item::Instance(_) => panic!("BUG: no row takes an instance"),
        Item::Measure(_) => panic!("BUG: no row takes a measure"),
        Item::Range(_) => panic!("BUG: no row takes a range first"),
        Item::Index(_) => panic!("BUG: no row takes an index"),
    }
}

// Ranges (7.12)

/// The order of the bases of two values, when they have one (8.1).
pub fn compare_items(a: &Item, b: &Item) -> Option<Order> {
    match (a, b) {
        (Item::Number(a), Item::Number(b)) => Some(rationals::compare(a, b)),
        (Item::Ratio(a), Item::Ratio(b)) => Some(rationals::compare(a, b)),
        (Item::Date(a), Item::Date(b)) => Some(dates::compare_dates(*a, *b)),
        (Item::Time(a), Item::Time(b)) => dates::compare_times(*a, *b),
        (Item::Measure(a), Item::Measure(b)) => {
            Some(rationals::compare(&a.magnitude, &b.magnitude))
        }
        _ => panic!("BUG: two values are of no ordered kind"),
    }
}

fn end_of(item: &Item) -> End {
    match item {
        Item::Number(q) => End::Number(q.clone()),
        Item::Ratio(q) => End::Ratio(q.clone()),
        Item::Date(d) => End::Date(*d),
        Item::Time(t) => End::Time(*t),
        Item::Measure(m) => End::Measure(m.clone()),
        _ => panic!("BUG: a value is no end of a range"),
    }
}

fn range(lower: &Item, upper: &Item) -> Outcome {
    Outcome::Value(Value::Item(Item::Range(Range {
        lower: end_of(lower),
        upper: end_of(upper),
    })))
}

/// `range`.
pub fn range_of(a: &Item, b: &Item) -> Outcome {
    match compare_items(a, b) {
        None => veto(Message::NoOrdering),
        Some(Order::Greater) => range(b, a),
        Some(Order::Less) => range(a, b),
        Some(Order::Equal) => range(a, b),
    }
}

/// The value is at or after the lower end, and before the upper end, when they have orders.
fn is_within(lower: Option<Order>, upper: Option<Order>) -> Outcome {
    match lower {
        None => veto(Message::NoOrdering),
        Some(lower) => match upper {
            None => veto(Message::NoOrdering),
            Some(upper) => boolean(!is_greater(lower) && is_greater(upper)),
        },
    }
}

/// `member`: the orders of the ends to the value.
fn member(a: &Item, range: &Range) -> Outcome {
    is_within(
        compare_items(&end_item(&range.lower), a),
        compare_items(&end_item(&range.upper), a),
    )
}

fn member_of(a: &Item, b: &Item) -> Outcome {
    match b {
        Item::Range(range) => member(a, range),
        _ => panic!("BUG: a value is member of no range"),
    }
}

/// The operators that read measures as they are, or their bases.
fn two_items(operator: Operator, a: &Item, b: &Item) -> Outcome {
    match operator {
        Operator::Range => range_of(a, b),
        Operator::Member => member_of(a, b),
        _ => binary(operator, a, b),
    }
}

/// A primitive applied to a list and to another value.
fn list_first(a: &[Element], b: &Value) -> Outcome {
    match b {
        Value::List(b) => Outcome::Value(Value::List(append(a, b))),
        Value::Item(b) => top_item(a, b),
    }
}

/// 7.10: `top`.
fn top_item(a: &[Element], b: &Item) -> Outcome {
    match b {
        Item::Number(count) => top(a, count),
        _ => panic!("BUG: no row takes a list and another item"),
    }
}

fn item_first(operator: Operator, a: &Item, b: &Value) -> Outcome {
    match b {
        Value::Item(b) => two_items(operator, a, b),
        Value::List(_) => panic!("BUG: no row takes an item and a list"),
    }
}

fn apply_one(operator: Operator, a: &Value) -> Outcome {
    match a {
        Value::Item(a) => unary(operator, a),
        Value::List(_) => panic!("BUG: no row takes one list"),
    }
}

fn apply_two(operator: Operator, a: &Value, b: &Value) -> Outcome {
    match a {
        Value::Item(a) => item_first(operator, a, b),
        Value::List(a) => list_first(a, b),
    }
}

/// A primitive applied to one value or two.
fn apply_few(operator: Operator, values: &[Value]) -> Outcome {
    if values.len() == 1 {
        apply_one(operator, &values[0])
    } else {
        apply_two(operator, &values[0], &values[1])
    }
}

/// 8: a primitive applied to values.
pub fn apply(operator: Operator, values: &[Value]) -> Outcome {
    match operator {
        Operator::Entry => indices::entry(values),
        Operator::Lookup => indices::lookup(values),
        _ => apply_few(operator, values),
    }
}
