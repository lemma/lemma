//! The types of the IR and the primitive operators, as plain data.
//!
//! A set of definitions is a sorted `Vec` without duplicates, a dimension a `Vec` of measures
//! and exponents sorted by measure with no exponent 0. Equality is by the functions here, which
//! compare the fields in order.

/// A measure: the ratio, or a dimension that is not empty.
pub enum Meas {
    Ratio,
    Dimension(Vec<(usize, i64)>),
}

/// What a range is of.
pub enum RangeOf {
    Number,
    Measure(Meas),
}

/// The type of a part of a key.
pub enum Part {
    Boolean,
    Number,
    Text,
    Measure(Meas),
}

/// A part of a key, or a range of that kind.
pub enum KeyPart {
    Plain(Part),
    Range(Part),
}

/// The types of elements.
pub enum Elem {
    Boolean,
    Number,
    Text,
    Measure(Meas),
    Range(RangeOf),
    /// An instance of one of some definitions.
    Inst(Vec<usize>),
    /// A row of the instance of the scope's frame.
    Row(usize),
}

/// The types.
pub enum Ty {
    Elem(Elem),
    List(Elem),
    /// A table with keys: instances of some definitions, by the parts of their keys.
    Keyed(Vec<usize>, Vec<KeyPart>),
}

/// The primitive operators.
#[derive(Clone, Copy)]
pub enum Op {
    Add,
    Sub,
    Mod,
    Mul,
    Div,
    Pow,
    Abs,
    Round,
    Floor,
    Ceil,
    Sqrt,
    Sin,
    Cos,
    Tan,
    Asin,
    Acos,
    Atan,
    Log,
    Exp,
    Lt,
    Le,
    Gt,
    Ge,
    Is,
    Not,
    ToNumber,
    ToRatio,
    TextLength,
}

/// Ascending or descending.
#[derive(Clone, Copy)]
pub enum Direction {
    Asc,
    Desc,
}

/// Two lists of numbers are equal.
pub fn same_ids(a: &[usize], b: &[usize]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        same = a[i] == b[i];
        i += 1;
    }
    same
}

/// Two dimensions are equal.
pub fn same_dimension(a: &[(usize, i64)], b: &[(usize, i64)]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        same = a[i].0 == b[i].0 && a[i].1 == b[i].1;
        i += 1;
    }
    same
}

/// Two measures are equal.
pub fn same_meas(a: &Meas, b: &Meas) -> bool {
    match (a, b) {
        (Meas::Ratio, Meas::Ratio) => true,
        (Meas::Dimension(x), Meas::Dimension(y)) => same_dimension(x, y),
        _ => false,
    }
}

/// Two range types are equal.
pub fn same_range_of(a: &RangeOf, b: &RangeOf) -> bool {
    match (a, b) {
        (RangeOf::Number, RangeOf::Number) => true,
        (RangeOf::Measure(x), RangeOf::Measure(y)) => same_meas(x, y),
        _ => false,
    }
}

/// Two parts of keys are equal.
pub fn same_part(a: &Part, b: &Part) -> bool {
    match (a, b) {
        (Part::Boolean, Part::Boolean) => true,
        (Part::Number, Part::Number) => true,
        (Part::Text, Part::Text) => true,
        (Part::Measure(x), Part::Measure(y)) => same_meas(x, y),
        _ => false,
    }
}

/// Two key parts are equal.
pub fn same_key_part(a: &KeyPart, b: &KeyPart) -> bool {
    match (a, b) {
        (KeyPart::Plain(x), KeyPart::Plain(y)) => same_part(x, y),
        (KeyPart::Range(x), KeyPart::Range(y)) => same_part(x, y),
        _ => false,
    }
}

/// Two lists of key parts are equal.
pub fn same_key_parts(a: &[KeyPart], b: &[KeyPart]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        same = same_key_part(&a[i], &b[i]);
        i += 1;
    }
    same
}

/// Two element types are equal.
pub fn same_elem(a: &Elem, b: &Elem) -> bool {
    match (a, b) {
        (Elem::Boolean, Elem::Boolean) => true,
        (Elem::Number, Elem::Number) => true,
        (Elem::Text, Elem::Text) => true,
        (Elem::Measure(x), Elem::Measure(y)) => same_meas(x, y),
        (Elem::Range(x), Elem::Range(y)) => same_range_of(x, y),
        (Elem::Inst(x), Elem::Inst(y)) => same_ids(x, y),
        (Elem::Row(x), Elem::Row(y)) => x == y,
        _ => false,
    }
}

/// Two types are equal.
pub fn same_ty(a: &Ty, b: &Ty) -> bool {
    match (a, b) {
        (Ty::Elem(x), Ty::Elem(y)) => same_elem(x, y),
        (Ty::List(x), Ty::List(y)) => same_elem(x, y),
        (Ty::Keyed(s, p), Ty::Keyed(t, q)) => same_ids(s, t) && same_key_parts(p, q),
        _ => false,
    }
}

/// The number of an operator, for comparing two.
pub fn op_number(op: Op) -> usize {
    match op {
        Op::Add => 0,
        Op::Sub => 1,
        Op::Mod => 2,
        Op::Mul => 3,
        Op::Div => 4,
        Op::Pow => 5,
        Op::Abs => 6,
        Op::Round => 7,
        Op::Floor => 8,
        Op::Ceil => 9,
        Op::Sqrt => 10,
        Op::Sin => 11,
        Op::Cos => 12,
        Op::Tan => 13,
        Op::Asin => 14,
        Op::Acos => 15,
        Op::Atan => 16,
        Op::Log => 17,
        Op::Exp => 18,
        Op::Lt => 19,
        Op::Le => 20,
        Op::Gt => 21,
        Op::Ge => 22,
        Op::Is => 23,
        Op::Not => 24,
        Op::ToNumber => 25,
        Op::ToRatio => 26,
        Op::TextLength => 27,
    }
}

/// Two operators are equal.
pub fn same_op(a: Op, b: Op) -> bool {
    op_number(a) == op_number(b)
}

/// Two directions are equal.
pub fn same_direction(a: Direction, b: Direction) -> bool {
    matches!(
        (a, b),
        (Direction::Asc, Direction::Asc) | (Direction::Desc, Direction::Desc)
    )
}
