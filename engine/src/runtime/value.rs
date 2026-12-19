//! Typed results shared by compiled artifacts and source plans.
use super::{segments, ExecutionPlan, RequestError, Response, Span, ViolationSource};
use crate::core::{
    eval::{
        exact,
        heap::{Cell, Measure, Req},
        outcome::Outcome,
    },
    math::{
        biquadratic,
        naturals::{self as nat, Natural},
        quadratic::{self, Quadratic},
        rationals::{is_zero, parts, Parts, Rational},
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

fn rational<S: Serializer>(x: &Parts, serializer: S) -> Result<S::Ok, S::Error> {
    let mut s = serializer.serialize_struct("Rational", 3)?;
    s.serialize_field("negative", &x.is_negative())?;
    s.serialize_field("numerator", &integer(x.numerator().clone()))?;
    s.serialize_field("denominator", &integer(x.denominator().clone()))?;
    s.end()
}

/// One term in an exact sum. Multiply the coefficient by the principal
/// square root of each radicand. The empty product is one.
#[derive(serde::Serialize)]
pub struct RadicalTerm {
    #[serde(serialize_with = "rational")]
    pub coefficient: Parts,
    #[serde(serialize_with = "radicands")]
    pub radicands: Vec<Parts>,
}

fn radicands<S: Serializer>(values: &[Parts], serializer: S) -> Result<S::Ok, S::Error> {
    #[derive(serde::Serialize)]
    struct Fraction<'a>(#[serde(serialize_with = "rational")] &'a Parts);
    serializer.collect_seq(values.iter().map(Fraction))
}

fn radical_terms(x: &Quadratic, outer: Option<&Rational>, terms: &mut Vec<RadicalTerm>) {
    for (q, root) in [
        (&x.constant, None),
        (&x.coefficient, Some(quadratic::radicand(x))),
    ] {
        if !is_zero(q) {
            terms.push(RadicalTerm {
                coefficient: parts(q),
                radicands: root.into_iter().chain(outer).map(parts).collect(),
            });
        }
    }
}

#[derive(serde::Serialize)]
#[serde(tag = "type", content = "value", rename_all = "snake_case")]
pub enum Value {
    Boolean(bool),
    Radical(Vec<RadicalTerm>),
    RadicalAmount(Vec<RadicalTerm>, Vec<(Span, i64)>),
    Number(#[serde(serialize_with = "rational")] Parts),
    Text(String),
    Ratio(#[serde(serialize_with = "rational")] Parts),
    Amount(
        #[serde(serialize_with = "rational")] Parts,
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
        let dimensions = |d| {
            heap.dims_of(d)
                .iter()
                .map(|&(measure, power)| (self.sources().measures[measure].clone(), power))
                .collect()
        };
        let radical = |terms, d| {
            if heap.dims_of(d).is_empty() {
                Value::Radical(terms)
            } else {
                Value::RadicalAmount(terms, dimensions(d))
            }
        };
        match heap.cells[id] {
            Cell::Bool(b) => Value::Boolean(b),
            Cell::Radical(i, d) => {
                let mut terms = Vec::new();
                radical_terms(&exact::read(heap, i), None, &mut terms);
                radical(terms, d)
            }
            Cell::Pair(i, d) => {
                let x = exact::read_pair(heap, i);
                let (a, b, r) = biquadratic::parts(&x);
                let mut terms = Vec::new();
                radical_terms(a, None, &mut terms);
                radical_terms(b, Some(r), &mut terms);
                radical(terms, d)
            }
            Cell::Num(n) => Value::Number(parts(&heap.rational(n))),
            Cell::Amount(n, Measure::Ratio) => Value::Ratio(parts(&heap.rational(n))),
            Cell::Amount(n, Measure::Dimension(d)) => {
                Value::Amount(parts(&heap.rational(n)), dimensions(d))
            }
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

#[derive(Debug, serde::Serialize)]
pub struct Violation {
    pub path: String,
    pub positions: Vec<usize>,
    pub requirement: Requirement,
    pub message: Option<String>,
}

#[derive(Debug, PartialEq, Eq, serde::Serialize)]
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
    Length,
    Decimals,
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
            Req::ScalePositive(..) | Req::ExactScalePositive(..) => Self::ScalePositive,
            Req::ListNotEmpty => Self::ListNotEmpty,
            Req::CountWhole(..) => Self::CountWhole,
            Req::Match(..) => Self::Match,
            Req::KeyContainsValue(..) => Self::KeyContainsValue,
            Req::KeysDistinct(..) => Self::KeysDistinct,
            Req::Stated(crate::runtime::goal::LIST_EMPTY, _) => Self::EmptyAverage,
            Req::Stated(crate::runtime::goal::LOWER, _) => Self::Lower,
            Req::Stated(crate::runtime::goal::UPPER, _) => Self::Upper,
            Req::Stated(crate::runtime::goal::MINIMUM, _) => Self::Minimum,
            Req::Stated(crate::runtime::goal::MAXIMUM, _) => Self::Maximum,
            Req::Stated(crate::runtime::goal::LENGTH, _) => Self::Length,
            Req::Stated(crate::runtime::goal::DECIMALS, _) => Self::Decimals,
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
