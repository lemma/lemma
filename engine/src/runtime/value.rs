//! Typed results shared by compiled artifacts and source plans.
use super::{segments, ExecutionPlan, RequestError, Response, Span, ViolationSource};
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
    Range(Box<(Value, Value)>),
    List {
        len: usize,
    },
    Instance,
    Keyed {
        len: usize,
    },
}

/// A resolved member retains its exact value or all its ordered violation sources.
pub enum ResultValue {
    Value(Value),
    Violation(Vec<Violation>),
}

impl<P: Deref<Target = ExecutionPlan>> Response<P> {
    /// Resolve a named result. Unknown paths have no outcome.
    pub fn get(&mut self, path: &str) -> Result<Option<ResultValue>, RequestError> {
        let Some(path) = segments(path) else {
            return Ok(None);
        };
        let Some(outcome) = self.outcome_at(&path)? else {
            return Ok(None);
        };
        Ok(Some(match outcome {
            Outcome::Val(id) => ResultValue::Value(self.decode(id)),
            Outcome::Violation(_) => ResultValue::Violation(
                self.outcome_sources(outcome)
                    .into_iter()
                    .map(Violation::from)
                    .collect(),
            ),
        }))
    }
    pub(crate) fn decode(&self, id: usize) -> Value {
        match self.heap().cells[id] {
            Cell::Range(a, b) => Value::Range(Box::new((self.endpoint(a), self.endpoint(b)))),
            _ => self.endpoint(id),
        }
    }

    fn endpoint(&self, id: usize) -> Value {
        let heap = self.heap();
        match heap.cells[id] {
            Cell::Bool(b) => Value::Boolean(b),
            Cell::Num(n) => Value::Number(heap.rational(n)),
            Cell::Amount(n, Measure::Ratio) => Value::Ratio(heap.rational(n)),
            Cell::Amount(n, Measure::Dimension(d)) => Value::Amount(
                heap.rational(n),
                heap.dims_of(d)
                    .iter()
                    .map(|&(measure, power)| (self.sources().measures[measure].clone(), power))
                    .collect(),
            ),
            Cell::Text(t) => Value::Text(
                heap.words_of(t)
                    .iter()
                    .map(|&c| char::from_u32(c).expect("BUG: admitted text is Unicode"))
                    .collect(),
            ),
            Cell::List(s) => Value::List { len: s.len },
            Cell::Inst(..) => Value::Instance,
            Cell::Keyed(rows, ..) => Value::Keyed { len: rows.len },
            _ => unreachable!("BUG: expected a value cell"),
        }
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

impl From<ViolationSource<'_>> for Violation {
    fn from(source: ViolationSource<'_>) -> Self {
        Self {
            path: super::path_string(&source.path),
            positions: source.enclosing.iter().map(|e| e.position).collect(),
            requirement: Requirement::from(source.requirement),
            message: source.message.map(str::to_owned),
        }
    }
}
