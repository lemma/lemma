//! The operator table (`CORE.md` 8.2).

use crate::programs::{Operator, Ty};

pub fn same(a: Ty, b: Ty) -> bool {
    match (a, b) {
        (Ty::Boolean, Ty::Boolean) => true,
        (Ty::Number, Ty::Number) => true,
        (Ty::Ratio, Ty::Ratio) => true,
        (Ty::Boolean, _) => false,
        (Ty::Number, _) => false,
        (Ty::Ratio, _) => false,
    }
}

fn is_numeric(ty: Ty) -> bool {
    match ty {
        Ty::Boolean => false,
        Ty::Number => true,
        Ty::Ratio => true,
    }
}

fn is_ordered(ty: Ty) -> bool {
    match ty {
        Ty::Boolean => false,
        Ty::Number => true,
        Ty::Ratio => true,
    }
}

fn when(holds: bool, ty: Ty) -> Option<Ty> {
    if holds {
        Some(ty)
    } else {
        None
    }
}

/// The kind of a product: that of the factor that is not a ratio.
fn product(a: Ty, b: Ty) -> Ty {
    match a {
        Ty::Ratio => b,
        Ty::Number => a,
        Ty::Boolean => a,
    }
}

/// The row of an operator with one operand.
fn unary(operator: Operator, a: Ty) -> Option<Ty> {
    match operator {
        Operator::Absolute => when(is_numeric(a), a),
        Operator::Round => when(is_numeric(a), a),
        Operator::Floor => when(is_numeric(a), a),
        Operator::Ceiling => when(is_numeric(a), a),
        Operator::Not => when(same(a, Ty::Boolean), Ty::Boolean),
        Operator::ToNumber => when(same(a, Ty::Ratio), Ty::Number),
        Operator::ToRatio => when(same(a, Ty::Number), Ty::Ratio),
        _ => None,
    }
}

fn both_numeric(a: Ty, b: Ty) -> bool {
    is_numeric(a) && is_numeric(b)
}

/// The row of an operator with two operands.
fn binary(operator: Operator, a: Ty, b: Ty) -> Option<Ty> {
    let alike = same(a, b);
    match operator {
        Operator::Add => when(alike && is_numeric(a), a),
        Operator::Subtract => when(alike && is_numeric(a), a),
        Operator::Modulo => when(alike && is_numeric(a), a),
        Operator::Multiply => when(both_numeric(a, b), product(a, b)),
        Operator::Divide => when(both_numeric(a, b), a),
        Operator::Round => when(alike && is_numeric(a), a),
        Operator::Floor => when(alike && is_numeric(a), a),
        Operator::Ceiling => when(alike && is_numeric(a), a),
        Operator::Less => when(alike && is_ordered(a), Ty::Boolean),
        Operator::AtMost => when(alike && is_ordered(a), Ty::Boolean),
        Operator::Greater => when(alike && is_ordered(a), Ty::Boolean),
        Operator::AtLeast => when(alike && is_ordered(a), Ty::Boolean),
        Operator::Is => when(alike, Ty::Boolean),
        _ => None,
    }
}

/// The row of an operator with these operand types.
pub fn row(operator: Operator, operands: &[Ty]) -> Option<Ty> {
    if operands.len() == 1 {
        unary(operator, operands[0])
    } else if operands.len() == 2 {
        binary(operator, operands[0], operands[1])
    } else {
        None
    }
}
