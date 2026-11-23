//! The operator table (`CORE.md` 8.2).

use crate::programs::Operator;

/// A kind of base values.
#[derive(Clone, Copy)]
pub enum Kind {
    Boolean,
    Number,
    Ratio,
    Text,
    Date,
    Time,
}

fn index(kind: Kind) -> usize {
    match kind {
        Kind::Boolean => 0,
        Kind::Number => 1,
        Kind::Ratio => 2,
        Kind::Text => 3,
        Kind::Date => 4,
        Kind::Time => 5,
    }
}

pub fn same(a: Kind, b: Kind) -> bool {
    index(a) == index(b)
}

fn is_numeric(kind: Kind) -> bool {
    matches!(kind, Kind::Number | Kind::Ratio)
}

pub fn is_ordered(kind: Kind) -> bool {
    matches!(kind, Kind::Number | Kind::Ratio | Kind::Date | Kind::Time)
}

fn when(holds: bool, kind: Kind) -> Option<Kind> {
    if holds {
        Some(kind)
    } else {
        None
    }
}

/// The kind of a product: that of the factor that is not a ratio.
fn product(a: Kind, b: Kind) -> Kind {
    if same(a, Kind::Ratio) {
        b
    } else {
        a
    }
}

/// The row of an operator with one operand.
fn unary(operator: Operator, a: Kind) -> Option<Kind> {
    match operator {
        Operator::Absolute => when(is_numeric(a), a),
        Operator::Round => when(is_numeric(a), a),
        Operator::Floor => when(is_numeric(a), a),
        Operator::Ceiling => when(is_numeric(a), a),
        Operator::Not => when(same(a, Kind::Boolean), Kind::Boolean),
        Operator::ToNumber => when(same(a, Kind::Ratio), Kind::Number),
        Operator::ToRatio => when(same(a, Kind::Number), Kind::Ratio),
        Operator::Sqrt => when(same(a, Kind::Number), a),
        Operator::Sin => when(same(a, Kind::Number), a),
        Operator::Cos => when(same(a, Kind::Number), a),
        Operator::Tan => when(same(a, Kind::Number), a),
        Operator::Asin => when(same(a, Kind::Number), a),
        Operator::Acos => when(same(a, Kind::Number), a),
        Operator::Atan => when(same(a, Kind::Number), a),
        Operator::Log => when(same(a, Kind::Number), a),
        Operator::Exp => when(same(a, Kind::Number), a),
        Operator::TextLength => when(same(a, Kind::Text), Kind::Number),
        Operator::ToTime => when(same(a, Kind::Date), Kind::Time),
        _ => None,
    }
}

fn both_numeric(a: Kind, b: Kind) -> bool {
    is_numeric(a) && is_numeric(b)
}

/// The row of an operator with two operands.
fn binary(operator: Operator, a: Kind, b: Kind) -> Option<Kind> {
    let alike = same(a, b);
    match operator {
        Operator::Add => when(alike && is_numeric(a), a),
        Operator::Subtract => when(alike && is_numeric(a), a),
        Operator::Modulo => when(alike && is_numeric(a), a),
        Operator::Multiply => when(both_numeric(a, b), product(a, b)),
        Operator::Divide => when(both_numeric(a, b), a),
        Operator::Power => when(both_numeric(a, b), a),
        Operator::Round => when(alike && is_numeric(a), a),
        Operator::Floor => when(alike && is_numeric(a), a),
        Operator::Ceiling => when(alike && is_numeric(a), a),
        Operator::Less => when(alike && is_ordered(a), Kind::Boolean),
        Operator::AtMost => when(alike && is_ordered(a), Kind::Boolean),
        Operator::Greater => when(alike && is_ordered(a), Kind::Boolean),
        Operator::AtLeast => when(alike && is_ordered(a), Kind::Boolean),
        Operator::Is => when(alike, Kind::Boolean),
        _ => None,
    }
}

/// The row of an operator with these operand types.
pub fn row(operator: Operator, operands: &[Kind]) -> Option<Kind> {
    if operands.len() == 1 {
        unary(operator, operands[0])
    } else if operands.len() == 2 {
        binary(operator, operands[0], operands[1])
    } else {
        None
    }
}
