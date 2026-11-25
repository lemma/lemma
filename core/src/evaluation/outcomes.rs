//! Outcomes (`CORE.md` 3.2).

use crate::evaluation::key_sets::one;
use crate::evaluation::values::{Item, Lack, Message, Need, Outcome, Place, Value};
use crate::ir::program::Amount;
use crate::math::rationals::Rational;

pub fn amount(kind: Amount, q: Rational) -> Item {
    match kind {
        Amount::Number => Item::Number(q),
        Amount::Ratio => Item::Ratio(q),
    }
}

pub fn value(kind: Amount, q: Rational) -> Outcome {
    Outcome::Value(Value::Item(amount(kind, q)))
}

pub fn item_outcome(item: Item) -> Outcome {
    Outcome::Value(Value::Item(item))
}

pub fn boolean(b: bool) -> Outcome {
    Outcome::Value(Value::Item(Item::Boolean(b)))
}

pub fn veto(message: Message) -> Outcome {
    Outcome::Veto(message)
}

/// Waiting for one key.
pub fn waits(place: Place, lack: Lack) -> Outcome {
    Outcome::Waits(one(Need { place, lack }))
}
