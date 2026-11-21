//! Primitive operations (`CORE.md` section 8). Each is total and deterministic:
//! it returns a value or a computation veto. Arithmetic reuses the engine's exact
//! rational operations; date comparison reuses the engine's UTC conversion.

use std::cmp::Ordering;

use crate::computation::datetime::semantic_datetime_to_chrono;
use crate::computation::rational::{rational_operation, NumericOperation, RationalInteger};
use crate::planning::semantics::SemanticDateTime;

use super::term::Op;
use super::value::{Measure, Outcome, Value};

pub(super) fn rational(
    left: &RationalInteger,
    operation: NumericOperation,
    right: &RationalInteger,
) -> Result<RationalInteger, String> {
    rational_operation(left, operation, right).map_err(|failure| failure.to_string())
}

fn compare_rational(left: &RationalInteger, right: &RationalInteger) -> Result<Ordering, String> {
    left.try_cmp(right).map_err(|failure| failure.to_string())
}

fn compare_dates(left: &SemanticDateTime, right: &SemanticDateTime) -> Result<Ordering, String> {
    let left = semantic_datetime_to_chrono(left)?.naive_utc();
    let right = semantic_datetime_to_chrono(right)?.naive_utc();
    Ok(left.cmp(&right))
}

/// Ordering of two values of one ordered type. Typing guarantees the pairing.
pub(super) fn compare(left: &Value, right: &Value) -> Result<Ordering, String> {
    match (left, right) {
        (Value::Number(a), Value::Number(b)) | (Value::Ratio(a), Value::Ratio(b)) => {
            compare_rational(a, b)
        }
        (Value::Measure(a), Value::Measure(b)) => compare_rational(&a.base, &b.base),
        (Value::Date(a), Value::Date(b)) => compare_dates(a, b),
        _ => unreachable!("BUG: compare on {left:?} and {right:?}; typing rejects this"),
    }
}

pub(super) fn equal(left: &Value, right: &Value) -> Result<bool, String> {
    match (left, right) {
        (Value::Bool(a), Value::Bool(b)) => Ok(a == b),
        (Value::Text(a), Value::Text(b)) => Ok(a == b),
        _ => Ok(compare(left, right)? == Ordering::Equal),
    }
}

fn number(result: Result<RationalInteger, String>) -> Outcome {
    match result {
        Ok(value) => Outcome::Val(Value::Number(value)),
        Err(message) => Outcome::computation(message),
    }
}

fn ratio(result: Result<RationalInteger, String>) -> Outcome {
    match result {
        Ok(value) => Outcome::Val(Value::Ratio(value)),
        Err(message) => Outcome::computation(message),
    }
}

fn scaled(measure: &Measure, result: Result<RationalInteger, String>) -> Outcome {
    match result {
        Ok(base) => Outcome::Val(Value::Measure(Measure {
            base,
            ..measure.clone()
        })),
        Err(message) => Outcome::computation(message),
    }
}

fn boolean(result: Result<bool, String>) -> Outcome {
    match result {
        Ok(value) => Outcome::Val(Value::Bool(value)),
        Err(message) => Outcome::computation(message),
    }
}

fn numeric_operation(op: Op) -> NumericOperation {
    match op {
        Op::Add => NumericOperation::Add,
        Op::Sub => NumericOperation::Subtract,
        Op::Mul => NumericOperation::Multiply,
        Op::Div => NumericOperation::Divide,
        _ => unreachable!("BUG: {op:?} is not an arithmetic operation"),
    }
}

/// Applies a strict primitive to values. Addition and subtraction of measures
/// need the scale merge of the evaluator and are not handled here.
pub(super) fn apply(op: Op, values: &[Value]) -> Outcome {
    match op {
        Op::Not => match values {
            [Value::Bool(value)] => Outcome::Val(Value::Bool(!value)),
            _ => unreachable!("BUG: not on {values:?}; typing rejects this"),
        },
        Op::Gt | Op::Lt | Op::Ge | Op::Le => {
            let [left, right] = values else {
                unreachable!("BUG: comparison with {} operands", values.len());
            };
            boolean(compare(left, right).map(|ordering| match op {
                Op::Gt => ordering == Ordering::Greater,
                Op::Lt => ordering == Ordering::Less,
                Op::Ge => ordering != Ordering::Less,
                Op::Le => ordering != Ordering::Greater,
                _ => unreachable!("BUG: {op:?} is not an ordering comparison"),
            }))
        }
        Op::Is | Op::IsNot => {
            let [left, right] = values else {
                unreachable!("BUG: equality with {} operands", values.len());
            };
            boolean(equal(left, right).map(|same| if op == Op::Is { same } else { !same }))
        }
        Op::Add | Op::Sub | Op::Mul | Op::Div => {
            let [left, right] = values else {
                unreachable!("BUG: arithmetic with {} operands", values.len());
            };
            arithmetic(op, left, right)
        }
    }
}

fn arithmetic(op: Op, left: &Value, right: &Value) -> Outcome {
    let operation = numeric_operation(op);
    match (left, right) {
        (Value::Number(a), Value::Number(b)) => number(rational(a, operation, b)),
        (Value::Ratio(a), Value::Ratio(b)) => match op {
            Op::Add | Op::Sub | Op::Mul => ratio(rational(a, operation, b)),
            _ => unreachable!("BUG: ratio {op:?} ratio; typing rejects this"),
        },
        (Value::Number(a), Value::Ratio(b)) | (Value::Ratio(a), Value::Number(b))
            if op == Op::Mul =>
        {
            number(rational(a, operation, b))
        }
        (Value::Measure(m), Value::Number(q)) | (Value::Measure(m), Value::Ratio(q))
            if matches!(op, Op::Mul | Op::Div) =>
        {
            scaled(m, rational(&m.base, operation, q))
        }
        (Value::Number(q), Value::Measure(m)) | (Value::Ratio(q), Value::Measure(m))
            if op == Op::Mul =>
        {
            scaled(m, rational(q, operation, &m.base))
        }
        (Value::Measure(a), Value::Measure(b)) if op == Op::Div => {
            number(rational(&a.base, operation, &b.base))
        }
        _ => unreachable!("BUG: {left:?} {op:?} {right:?}; typing rejects this"),
    }
}
