//! Primitive operations (`CORE.md` section 8). Each is total and deterministic:
//! it returns a value or a computation veto. Arithmetic reuses the engine's exact
//! rational operations; date comparison reuses the engine's UTC conversion.

use std::cmp::Ordering;

use crate::approx;
use crate::date::Date;
use crate::rational::{
    rational_abs, rational_ceil, rational_floor, rational_operation,
    rational_operation_with_fallback, rational_round, NumericOperation, RationalInteger,
};

use super::term::{Dimension, MathFunction, Op, RoundingMode};
use super::value::{Measure, Outcome, Value};

pub(crate) fn rational(
    left: &RationalInteger,
    operation: NumericOperation,
    right: &RationalInteger,
) -> Result<RationalInteger, String> {
    rational_operation(left, operation, right).map_err(|failure| failure.to_string())
}

fn compare_rational(left: &RationalInteger, right: &RationalInteger) -> Result<Ordering, String> {
    left.try_cmp(right).map_err(|failure| failure.to_string())
}

fn compare_dates(left: &Date, right: &Date) -> Result<Ordering, String> {
    left.compare(right)
}

/// Ordering of two values of one ordered type. Typing guarantees the pairing.
pub(crate) fn compare(left: &Value, right: &Value) -> Result<Ordering, String> {
    match (left, right) {
        (Value::Number(a), Value::Number(b)) | (Value::Ratio(a), Value::Ratio(b)) => {
            compare_rational(a, b)
        }
        (Value::Measure(a), Value::Measure(b)) => compare_rational(&a.base, &b.base),
        (Value::Date(a), Value::Date(b)) => compare_dates(a, b),
        (Value::Time(a), Value::Time(b)) => a.compare(b),
        _ => unreachable!("BUG: compare on {left:?} and {right:?}; typing rejects this"),
    }
}

pub(crate) fn equal(left: &Value, right: &Value) -> Result<bool, String> {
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

fn dim(result: Result<RationalInteger, String>, dimension: &Dimension) -> Outcome {
    match result {
        Ok(base) => Outcome::Val(Value::Dim(base, dimension.clone())),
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
        Op::Pow => NumericOperation::Power,
        Op::Mod => NumericOperation::Modulo,
        _ => unreachable!("BUG: {op:?} is not an arithmetic operation"),
    }
}

/// Applies a strict primitive to values. Sums, products and powers of measures
/// need the owner of their result from the evaluator and are not handled here.
pub(crate) fn apply(op: Op, values: &[Value]) -> Outcome {
    match op {
        Op::Not => match values {
            [Value::Bool(value)] => Outcome::Val(Value::Bool(!value)),
            _ => unreachable!("BUG: not on {values:?}; typing rejects this"),
        },
        Op::Abs => match values {
            [Value::Number(value)] => number(rational_abs(value).map_err(|f| f.to_string())),
            [Value::Ratio(value)] => ratio(rational_abs(value).map_err(|f| f.to_string())),
            [Value::Measure(measure)] => scaled(
                measure,
                rational_abs(&measure.base).map_err(|f| f.to_string()),
            ),
            _ => unreachable!("BUG: abs on {values:?}; typing rejects this"),
        },
        Op::RangeOf => {
            let [low, high] = values else {
                unreachable!("BUG: a range has two ends");
            };
            match compare(low, high) {
                Ok(Ordering::Greater) => {
                    Outcome::Val(Value::Range(Box::new(high.clone()), Box::new(low.clone())))
                }
                Ok(_) => Outcome::Val(Value::Range(Box::new(low.clone()), Box::new(high.clone()))),
                Err(message) => Outcome::computation(message),
            }
        }
        Op::In => match values {
            // A date tested against a time range is `to_time(d) in r` (`CORE.md` 8).
            [Value::Date(date), range @ Value::Range(low, _)]
                if matches!(**low, Value::Time(_)) =>
            {
                apply(Op::In, &[Value::Time(date.to_time()), range.clone()])
            }
            [value, Value::Range(low, high)] => boolean(compare(low, value).and_then(|from_low| {
                Ok(from_low != Ordering::Greater && compare(value, high)? == Ordering::Less)
            })),
            _ => unreachable!("BUG: in on {values:?}; typing rejects this"),
        },
        Op::Lower | Op::Upper => match values {
            [Value::Range(low, high)] => Outcome::Val(if op == Op::Lower {
                (**low).clone()
            } else {
                (**high).clone()
            }),
            _ => unreachable!("BUG: lower or upper of {values:?}; typing rejects this"),
        },
        Op::ToNumber => match values {
            [Value::Number(value)] => Outcome::Val(Value::Number(value.clone())),
            [Value::Range(low, high)] => match (low.as_ref(), high.as_ref()) {
                (Value::Number(low), Value::Number(high)) => {
                    number(rational(high, NumericOperation::Subtract, low))
                }
                other => {
                    unreachable!("BUG: as number on a range of {other:?}; typing rejects this")
                }
            },
            _ => unreachable!("BUG: as number on {values:?}; typing rejects this"),
        },
        Op::ToRatio => match values {
            [Value::Number(value) | Value::Ratio(value)] => {
                Outcome::Val(Value::Ratio(value.clone()))
            }
            _ => unreachable!("BUG: as percent on {values:?}; typing rejects this"),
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
        Op::Math(function) => match values {
            [Value::Number(value)] => number(math(function, value).map_err(|f| f.to_string())),
            _ => unreachable!("BUG: {function:?} on {values:?}; typing rejects this"),
        },
        Op::Add | Op::Sub | Op::Mul | Op::Div | Op::Pow | Op::Mod => {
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
        // An irrational power is correctly rounded to 28 decimal places (`CORE.md` 8.1).
        (Value::Number(a), Value::Number(b) | Value::Ratio(b)) if op == Op::Pow => {
            number(rational_operation_with_fallback(a, operation, b).map_err(|f| f.to_string()))
        }
        (Value::Number(a), Value::Number(b)) => number(rational(a, operation, b)),
        // Kinds of arithmetic with ratios (`CORE.md` 4.2): in a product the operand that
        // is not a ratio, in a quotient the numerator, in a power the base.
        (Value::Ratio(a), Value::Number(b) | Value::Ratio(b)) if op == Op::Pow => {
            ratio(rational_operation_with_fallback(a, operation, b).map_err(|f| f.to_string()))
        }
        (Value::Ratio(a), Value::Ratio(b)) => match op {
            Op::Add | Op::Sub | Op::Mul | Op::Div => ratio(rational(a, operation, b)),
            _ => unreachable!("BUG: ratio {op:?} ratio; typing rejects this"),
        },
        (Value::Ratio(a), Value::Number(b)) if op == Op::Div => ratio(rational(a, operation, b)),
        (Value::Number(a), Value::Ratio(b)) | (Value::Ratio(a), Value::Number(b))
            if matches!(op, Op::Mul | Op::Div) =>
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
        // Scaling an intermediate keeps its dimension (`CORE.md` 4.2).
        (Value::Dim(base, dimension), Value::Number(q) | Value::Ratio(q))
            if matches!(op, Op::Mul | Op::Div) =>
        {
            dim(rational(base, operation, q), dimension)
        }
        (Value::Number(q) | Value::Ratio(q), Value::Dim(base, dimension)) if op == Op::Mul => {
            dim(rational(q, operation, base), dimension)
        }
        (Value::Measure(a), Value::Measure(b)) if op == Op::Div && a.family == b.family => {
            number(rational(&a.base, operation, &b.base))
        }
        _ => unreachable!("BUG: {left:?} {op:?} {right:?}; typing rejects this"),
    }
}

fn math(
    function: MathFunction,
    value: &RationalInteger,
) -> Result<RationalInteger, crate::rational::NumericFailure> {
    match function {
        MathFunction::Sqrt => approx::sqrt(value),
        MathFunction::Sin => approx::sin(value),
        MathFunction::Cos => approx::cos(value),
        MathFunction::Tan => approx::tan(value),
        MathFunction::Asin => approx::asin(value),
        MathFunction::Acos => approx::acos(value),
        MathFunction::Atan => approx::atan(value),
        MathFunction::Log => approx::log(value),
        MathFunction::Exp => approx::exp(value),
    }
}

fn round_rational(mode: RoundingMode, value: &RationalInteger) -> Result<RationalInteger, String> {
    match mode {
        RoundingMode::Round => rational_round(value),
        RoundingMode::Floor => rational_floor(value),
        RoundingMode::Ceil => rational_ceil(value),
    }
    .map_err(|failure| failure.to_string())
}

/// Rounding (`engine/src/computation/measure_math.rs`: `integer_rounding`,
/// `step_rounding`). With a step, the result is a whole multiple of the step and
/// takes the step's unit.
pub(crate) fn round(mode: RoundingMode, value: &Value, step: Option<&Value>) -> Outcome {
    match (value, step) {
        (Value::Number(magnitude), None) => number(round_rational(mode, magnitude)),
        (Value::Number(magnitude), Some(Value::Number(step))) => {
            number(round_to_step(mode, magnitude, step))
        }
        (Value::Ratio(magnitude), Some(Value::Ratio(step))) => {
            ratio(round_to_step(mode, magnitude, step))
        }
        // The result keeps the operand's owner (its origin, `CORE.md` 6.3) and takes
        // the step's unit; typing makes the step's scale the operand's.
        (Value::Measure(measure), Some(Value::Measure(step))) => scaled(
            &Measure {
                unit: step.unit,
                ..measure.clone()
            },
            round_to_step(mode, &measure.base, &step.base),
        ),
        _ => unreachable!("BUG: rounding {value:?} to {step:?}; typing rejects this"),
    }
}

fn round_to_step(
    mode: RoundingMode,
    magnitude: &RationalInteger,
    step: &RationalInteger,
) -> Result<RationalInteger, String> {
    let quotient = rational(magnitude, NumericOperation::Divide, step)?;
    let multiple = round_rational(mode, &quotient)?;
    rational(&multiple, NumericOperation::Multiply, step)
}
