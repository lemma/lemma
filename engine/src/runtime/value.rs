//! Typed results shared by compiled artifacts and source plans.
use super::source::{checked_segments, copy_name, path_string_on};
use super::{ExecutionPlan, RequestError, Response, Span, ViolationSource};
use crate::core::{
    eval::{
        heap::{Cell, Measure, Req},
        outcome::Outcome,
    },
    math::{
        naturals::{self as nat, Natural},
        rationals::Rational,
    },
};
use crate::verified::{
    eval::storage::{Stop, Storage},
    plan::{occurrences::Direct, premises::TableBuffer},
};
use serde::{ser::SerializeStruct, Serializer};
use std::fmt::Write;
use std::ops::Deref;

pub(crate) fn integer(mut n: Natural) -> String {
    let base = nat::small(1_000_000_000);
    let mut groups = Vec::new();
    while nat::at_most(&base, &n) {
        let split = nat::divide(&n, &base);
        groups.push(nat::lowest_limb(&split.remainder));
        n = split.quotient;
    }
    let mut result = nat::lowest_limb(&n).to_string();
    for group in groups.into_iter().rev() {
        write!(result, "{group:09}").expect("BUG: writing to String cannot fail");
    }
    result
}

fn rational<S: Serializer>(x: &Rational, serializer: S) -> Result<S::Ok, S::Error> {
    let mut s = serializer.serialize_struct("Rational", 3)?;
    s.serialize_field("negative", &x.is_negative())?;
    s.serialize_field("numerator", &integer(x.numerator()))?;
    s.serialize_field("denominator", &integer(x.denominator()))?;
    s.end()
}

#[derive(serde::Serialize)]
#[serde(tag = "type", content = "value", rename_all = "snake_case")]
pub enum Value {
    Boolean(bool),
    Number(#[serde(serialize_with = "rational")] Rational),
    Text(String),
    Ratio(#[serde(serialize_with = "rational")] Rational),
    Amount(
        #[serde(serialize_with = "rational")] Rational,
        Vec<(Span, i64)>,
    ),
    Range(RangeEndpoints),
    List {
        len: usize,
    },
    Instance,
    Keyed {
        len: usize,
    },
}

/// A single pair allocated through the same storage host as its endpoints.
pub struct RangeEndpoints {
    pair: Vec<(Value, Value)>,
}

impl Deref for RangeEndpoints {
    type Target = (Value, Value);
    fn deref(&self) -> &Self::Target {
        &self.pair[0]
    }
}

impl RangeEndpoints {
    pub fn into_pair(mut self) -> (Value, Value) {
        self.pair.pop().expect("BUG: a range has two endpoints")
    }
}

impl serde::Serialize for RangeEndpoints {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.deref().serialize(serializer)
    }
}

/// A resolved member retains its exact value or all its ordered violation sources.
pub enum ResultValue {
    Value(Value),
    Violation(Vec<Violation>),
}

impl<P: Deref<Target = ExecutionPlan>> Response<P> {
    /// Resolve a named result. Unknown paths have no outcome.
    pub fn get(&mut self, path: &str) -> Result<Option<ResultValue>, RequestError> {
        self.get_on(path, &mut super::storage::Allocation::Growing)
    }

    pub(super) fn get_on(
        &mut self,
        path: &str,
        host: &mut impl Storage,
    ) -> Result<Option<ResultValue>, RequestError> {
        let Some(path) = checked_segments(path, host)? else {
            return Ok(None);
        };
        let Some((_, outcome)) = self.resolve_on(&path, host)? else {
            return Ok(None);
        };
        Ok(Some(match outcome {
            Outcome::Val(id) => ResultValue::Value(self.decode_on(id, host)?),
            Outcome::Violation(_) => {
                let sources = self.outcome_sources_on(outcome, host)?;
                let mut violations = host.fresh(sources.len())?;
                for source in sources {
                    violations.push(Violation::from_on(source, host)?);
                }
                ResultValue::Violation(violations)
            }
        }))
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn decode(&self, id: usize) -> Value {
        self.decode_on(id, &mut Direct)
            .unwrap_or_else(|_| unreachable!("BUG: direct value storage cannot refuse a write"))
    }

    fn decode_on(
        &self,
        id: usize,
        host: &mut (impl TableBuffer<u32>
                  + TableBuffer<u8>
                  + TableBuffer<(Span, i64)>
                  + TableBuffer<(Value, Value)>),
    ) -> Result<Value, Stop> {
        match self.heap().cells[id] {
            Cell::Range(a, b) => {
                let mut pair = host.fresh(1)?;
                pair.push((self.endpoint(a, host)?, self.endpoint(b, host)?));
                Ok(Value::Range(RangeEndpoints { pair }))
            }
            _ => self.endpoint(id, host),
        }
    }

    fn endpoint(
        &self,
        id: usize,
        host: &mut (impl TableBuffer<u32> + TableBuffer<u8> + TableBuffer<(Span, i64)>),
    ) -> Result<Value, Stop> {
        let heap = self.heap();
        Ok(match heap.cells[id] {
            Cell::Bool(b) => Value::Boolean(b),
            Cell::Num(n) => Value::Number(heap.try_rational(n, host)?),
            Cell::Amount(n, Measure::Ratio) => Value::Ratio(heap.try_rational(n, host)?),
            Cell::Amount(n, Measure::Dimension(d)) => {
                let amount = heap.try_rational(n, host)?;
                let items = heap.dims_of(d);
                let mut dimension = host.fresh(items.len())?;
                for &(measure, power) in items {
                    dimension.push((self.sources().measures[measure].try_copy(host)?, power));
                }
                Value::Amount(amount, dimension)
            }
            Cell::Text(t) => {
                let chars = heap
                    .words_of(t)
                    .iter()
                    .map(|&c| char::from_u32(c).expect("BUG: admitted text is Unicode"));
                let length = chars.clone().try_fold(0usize, |n, c| {
                    n.checked_add(c.len_utf8()).ok_or(Stop::Index)
                })?;
                let mut value =
                    String::from_utf8(host.fresh(length)?).expect("BUG: fresh bytes are empty");
                for c in chars {
                    value.push(c);
                }
                Value::Text(value)
            }
            Cell::List(s) => Value::List { len: s.len },
            Cell::Inst(..) => Value::Instance,
            Cell::Keyed(rows, ..) => Value::Keyed { len: rows.len },
            _ => unreachable!("BUG: expected a value cell"),
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct Violation {
    pub path: String,
    pub positions: Vec<usize>,
    pub requirement: Requirement,
    pub message: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub enum Requirement {
    Present,
    Shape,
    DivisorNotZero,
    StepPositive,
    InsideDomain,
    WithinExactLimit,
    PrecisionEnough,
    ScalePositive,
    ListNotEmpty,
    EmptyAverage,
    CountWhole,
    Match,
    KeyContainsValue,
    KeysDistinct,
    Lower,
    Upper,
    Minimum,
    Maximum,
    Above,
    Below,
    LowerExclusive,
    UpperExclusive,
    Length,
    Options,
    Stated,
}

impl From<&Req> for Requirement {
    fn from(req: &Req) -> Self {
        match req {
            Req::Present => Self::Present,
            Req::Shape(..) => Self::Shape,
            Req::DivisorNotZero => Self::DivisorNotZero,
            Req::StepPositive(..) => Self::StepPositive,
            Req::InsideDomain(..) => Self::InsideDomain,
            Req::WithinExactLimit(..) => Self::WithinExactLimit,
            Req::PrecisionEnough(..) => Self::PrecisionEnough,
            Req::ScalePositive(..) => Self::ScalePositive,
            Req::ListNotEmpty => Self::ListNotEmpty,
            Req::CountWhole(..) => Self::CountWhole,
            Req::Match(..) => Self::Match,
            Req::KeyContainsValue(..) => Self::KeyContainsValue,
            Req::KeysDistinct(..) => Self::KeysDistinct,
            Req::Stated(crate::runtime::goal::LIST_EMPTY, _) => Self::EmptyAverage,
            Req::Stated(crate::runtime::goal::LOWER, _) => Self::Lower,
            Req::Stated(crate::runtime::goal::UPPER, _) => Self::Upper,
            Req::Stated(crate::runtime::goal::ABOVE, _) => Self::Above,
            Req::Stated(crate::runtime::goal::BELOW, _) => Self::Below,
            Req::Stated(crate::runtime::goal::LOWER_EXCLUSIVE, _) => Self::LowerExclusive,
            Req::Stated(crate::runtime::goal::UPPER_EXCLUSIVE, _) => Self::UpperExclusive,
            Req::Stated(crate::runtime::goal::MINIMUM, _) => Self::Minimum,
            Req::Stated(crate::runtime::goal::MAXIMUM, _) => Self::Maximum,
            Req::Stated(crate::runtime::goal::LENGTH, _) => Self::Length,
            Req::Stated(crate::runtime::goal::OPTIONS, _) => Self::Options,
            Req::Stated(..) => Self::Stated,
        }
    }
}

impl Requirement {
    pub(super) fn bound_message(&self, range: bool) -> Option<&'static str> {
        match self {
            Self::Length => Some("The text must have the specified length."),
            Self::Options => Some("The value must be one of the available options."),
            Self::EmptyAverage => Some("Cannot compute the average of an empty list."),
            Self::Lower => Some("The lower endpoint is below the minimum"),
            Self::Upper => Some("The upper endpoint is above the maximum"),
            Self::Above if range => Some("The span width must be above the bound"),
            Self::Below if range => Some("The span width must be below the bound"),
            Self::Above => Some("The value must be above the bound"),
            Self::Below => Some("The value must be below the bound"),
            Self::LowerExclusive => Some("The lower endpoint must be above the bound"),
            Self::UpperExclusive => Some("The upper endpoint must be below the bound"),
            Self::Minimum if range => Some("The span is below the minimum width"),
            Self::Maximum if range => Some("The span is above the maximum width"),
            Self::Minimum => Some("The value is below the minimum"),
            Self::Maximum => Some("The value is above the maximum"),
            _ => None,
        }
    }
}

impl From<ViolationSource<'_>> for Violation {
    fn from(source: ViolationSource<'_>) -> Self {
        Self::from_on(source, &mut Direct)
            .unwrap_or_else(|_| unreachable!("BUG: direct violation storage cannot refuse a write"))
    }
}

impl Violation {
    fn from_on(
        source: ViolationSource<'_>,
        host: &mut (impl TableBuffer<u8> + TableBuffer<usize>),
    ) -> Result<Self, Stop> {
        let path = path_string_on(&source.path, host)?;
        let mut positions = host.fresh(source.enclosing.len())?;
        for entry in source.enclosing {
            positions.push(entry.position);
        }
        Ok(Self {
            path,
            positions,
            requirement: Requirement::from(source.requirement),
            message: source
                .message
                .map(|message| copy_name(message, host))
                .transpose()?,
        })
    }
}
