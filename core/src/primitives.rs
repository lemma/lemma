//! The primitives (`CORE.md` 8).

use crate::answers::{Element, Item, Message, Outcome, Reason, Value};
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

fn boolean(b: bool) -> Outcome {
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

fn is_less(order: Order) -> bool {
    match order {
        Order::Less => true,
        Order::Equal => false,
        Order::Greater => false,
    }
}

fn is_greater(order: Order) -> bool {
    match order {
        Order::Less => false,
        Order::Equal => false,
        Order::Greater => true,
    }
}

/// `lt`, `le`, `gt`, `ge` and `is` of an order (8.2).
fn holds(operator: Operator, order: Order) -> bool {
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
        _ => ordered(operator, a, b),
    }
}

/// The operators on a number and a ratio (8.2).
fn mixed(operator: Operator, amount: Amount, a: &Rational, b: &Rational) -> Outcome {
    match operator {
        Operator::Multiply => exact(Amount::Number, rationals::multiply(a, b)),
        Operator::Divide => divide(amount, a, b),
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
        Item::Instance(_) => panic!("BUG: no row takes an instance"),
        Item::Measure(_) => panic!("BUG: no row takes a measure"),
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

fn binary(operator: Operator, a: &Item, b: &Item) -> Outcome {
    match a {
        Item::Boolean(a) => boolean_first(operator, *a, b),
        Item::Number(a) => number_first(operator, a, b),
        Item::Ratio(a) => ratio_first(operator, a, b),
        Item::Instance(_) => panic!("BUG: no row takes an instance"),
        Item::Measure(_) => panic!("BUG: no row takes a measure"),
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
        Value::Item(b) => binary(operator, a, b),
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

/// 8: a primitive applied to values.
pub fn apply(operator: Operator, values: &[Value]) -> Outcome {
    if values.len() == 1 {
        apply_one(operator, &values[0])
    } else {
        apply_two(operator, &values[0], &values[1])
    }
}
