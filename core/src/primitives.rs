//! The primitives (`CORE.md` 8).

use crate::answers::{Message, Outcome, Reason, Value};
use crate::naturals::Order;
use crate::programs::Operator;
use crate::rationals::{self, Exact, Rational};

/// The kind of a number.
#[derive(Clone, Copy)]
enum Amount {
    Number,
    Ratio,
}

fn value(amount: Amount, q: Rational) -> Outcome {
    match amount {
        Amount::Number => Outcome::Value(Value::Number(q)),
        Amount::Ratio => Outcome::Value(Value::Ratio(q)),
    }
}

fn boolean(b: bool) -> Outcome {
    Outcome::Value(Value::Boolean(b))
}

fn veto(message: Message) -> Outcome {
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

fn is_positive(a: &Rational) -> bool {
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

fn unary(operator: Operator, a: &Value) -> Outcome {
    match a {
        Value::Boolean(b) => boolean(!*b),
        Value::Number(q) => single(operator, Amount::Number, q),
        Value::Ratio(q) => single(operator, Amount::Ratio, q),
        Value::Instance(_) => panic!("BUG: no row takes an instance"),
    }
}

fn boolean_first(operator: Operator, a: bool, b: &Value) -> Outcome {
    match b {
        Value::Boolean(b) => booleans(operator, a, *b),
        _ => panic!("BUG: no row takes a boolean and another value"),
    }
}

fn number_first(operator: Operator, a: &Rational, b: &Value) -> Outcome {
    match b {
        Value::Number(b) => arithmetic(operator, Amount::Number, a, b),
        Value::Ratio(b) => mixed(operator, Amount::Number, a, b),
        _ => panic!("BUG: no row takes a number and another value"),
    }
}

fn ratio_first(operator: Operator, a: &Rational, b: &Value) -> Outcome {
    match b {
        Value::Ratio(b) => arithmetic(operator, Amount::Ratio, a, b),
        Value::Number(b) => mixed(operator, Amount::Ratio, a, b),
        _ => panic!("BUG: no row takes a ratio and another value"),
    }
}

fn binary(operator: Operator, a: &Value, b: &Value) -> Outcome {
    match a {
        Value::Boolean(a) => boolean_first(operator, *a, b),
        Value::Number(a) => number_first(operator, a, b),
        Value::Ratio(a) => ratio_first(operator, a, b),
        Value::Instance(_) => panic!("BUG: no row takes an instance"),
    }
}

/// 8: a primitive applied to values.
pub fn apply(operator: Operator, values: &[Value]) -> Outcome {
    if values.len() == 1 {
        unary(operator, &values[0])
    } else {
        binary(operator, &values[0], &values[1])
    }
}
