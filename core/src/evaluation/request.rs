//! Requests (`CORE.md` 7.2).

use crate::ir::program::{WrittenDate, WrittenTime};
use crate::math::calendar::Date;
use crate::math::rationals::Rational;

/// An end of a request range (7.2).
pub enum GivenEnd {
    Number(Rational),
    Ratio(Rational),
    Date(WrittenDate),
    Time(WrittenTime),
    /// A number in a unit.
    Magnitude(Rational, usize),
}

/// A request value that is no list (7.2).
pub enum GivenItem {
    Boolean(bool),
    Number(Rational),
    Ratio(Rational),
    /// A number in a unit.
    Magnitude(Rational, usize),
    /// The code points of a text.
    Text(Vec<u32>),
    Date(WrittenDate),
    Time(WrittenTime),
    /// Two ends, in either order.
    Range(GivenEnd, GivenEnd),
}

/// A request value (7.2). Rows are parts of the request. What has not the shape of its parameter is
/// invalid: intake marks it, and a request may say so itself, with the number of its rows or elements,
/// which counts toward the limit. So is a row count given at a parameter that has no rows: no instance
/// has their parts.
pub enum Given {
    Item(GivenItem),
    List(Vec<GivenItem>),
    Rows(Vec<usize>),
    Invalid(usize),
}

/// What a request gives an instance: a value per parameter, and a part per application.
pub struct Part {
    pub values: Vec<Option<Given>>,
    pub children: Vec<Option<usize>>,
}

/// A request (7.2). The first part is of the root binding terms, the second of the root
/// instance.
pub struct Request {
    /// With the request's offset (3.4).
    pub instant: Date,
    pub parts: Vec<Part>,
}
