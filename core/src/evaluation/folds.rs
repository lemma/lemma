//! `sum` and `product` (`CORE.md` 7.10).

use crate::evaluation::outcomes::{amount, veto};
use crate::evaluation::primitives::apply;
use crate::evaluation::values::{Item, Message, Outcome, Value};
use crate::ir::program::{Amount, Operator};
use crate::math::rationals;

fn fold_value(operator: Operator, total: Outcome, value: &Value) -> Outcome {
    match total {
        Outcome::Value(total) => apply(operator, &[total, value.clone()]),
        Outcome::Veto(message) => Outcome::Veto(message),
        Outcome::Waits(_) => panic!("BUG: a total waits"),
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
