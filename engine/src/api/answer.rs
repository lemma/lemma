mod options;
pub use options::Choice;
mod explain;
pub use explain::ExplanationGraph;
mod format;
mod render;
use super::data::{path_string, segments};
use super::AnswerFormats;
use lemma_core::{
    eval::{
        heap::{Cell, Measure, Req},
        outcome::Outcome as CoreOutcome,
        query::graph::KeyGraph,
    },
    math::rationals::{parts, small_integer, Parts},
    Segment, Span,
};
use std::sync::Arc;
use std::{
    cell::{OnceCell, RefCell},
    ops::Index,
    rc::Rc,
};

type State = Rc<RefCell<lemma_core::SharedAnswer>>;

pub struct Answer {
    formats: Arc<AnswerFormats>,
    state: State,
    labels: Arc<indexmap::IndexMap<String, usize>>,
    roots: Vec<OnceCell<Outcome>>,
}

impl serde::Serialize for Answer {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_map(self.iter())
    }
}

impl serde::Serialize for Outcome {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeStruct;
        let mut result = serializer.serialize_struct("Outcome", 2)?;
        result.serialize_field("value", &self.value())?;
        result.serialize_field("violations", &self.violations())?;
        result.end()
    }
}

impl Answer {
    pub(super) fn new(
        formats: Arc<AnswerFormats>,
        answer: lemma_core::SharedAnswer,
        labels: Arc<indexmap::IndexMap<String, usize>>,
    ) -> Self {
        let roots = (0..labels.len()).map(|_| OnceCell::new()).collect();
        Self {
            formats,
            state: Rc::new(RefCell::new(answer)),
            labels,
            roots,
        }
    }

    /// Public root members in source order.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&str, &Outcome)> {
        self.labels
            .keys()
            .map(|name| (name.as_str(), &self[name.as_str()]))
    }

    /// Look up a root, an instance member or a one-based list element.
    pub fn get(&self, name: &str) -> Option<Outcome> {
        if let Some(root) = self.root(name) {
            return Some(root.clone());
        }
        let path = segments(name)?;
        if path.len() < 2 {
            return None;
        }
        let result = self.state.borrow_mut().outcome_at(&path)?;
        Some(Outcome::new(
            self.state.clone(),
            Target::Nested(path),
            self.formats.clone(),
            result,
        ))
    }

    fn root(&self, name: &str) -> Option<&Outcome> {
        let &label = self
            .labels
            .get(name)
            .or_else(|| self.labels.get(&name.to_ascii_lowercase()))?;
        Some(self.roots[label].get_or_init(|| {
            let result = self
                .state
                .borrow()
                .outcome(label)
                .expect("BUG: missing root outcome");
            Outcome::new(
                self.state.clone(),
                Target::Root(label),
                self.formats.clone(),
                result,
            )
        }))
    }
}

impl Index<&str> for Answer {
    type Output = Outcome;
    fn index(&self, name: &str) -> &Outcome {
        self.root(name)
            .unwrap_or_else(|| panic!("unknown root member {name}"))
    }
}

impl AnswerFormats {
    /// Calendar helpers are applications in Core. Their public owner is the
    /// authored expression in the calling instance, including any row prefix.
    fn calendar_caller(&self, path: &[Segment]) -> Option<(usize, &lemma_core::Identity, &str)> {
        if self.calendar_subjects.is_empty() {
            return None;
        }
        path.iter().enumerate().find_map(|(i, part)| {
            let Segment::Application(name) = part else {
                return None;
            };
            let (definition, subject) = self.calendar_subjects.get(name)?;
            Some((
                i,
                &self.execution.sources().definitions[*definition].identity,
                subject.as_str(),
            ))
        })
    }
}

enum Target {
    Root(usize),
    Nested(Vec<Segment>),
}

#[derive(Clone)]
pub struct Outcome(Rc<ResultData>);

struct ResultData {
    formats: Arc<AnswerFormats>,
    formatted: OnceCell<Option<String>>,
    state: State,
    target: Target,
    result: CoreOutcome,
    needed: OnceCell<Needed>,
    explanation: OnceCell<ExplanationGraph>,
}

pub struct Needed {
    state: State,
    graph: KeyGraph,
}

impl Needed {
    pub fn contains(&self, path: &str) -> bool {
        segments(path).is_some_and(|parts| {
            self.state
                .borrow()
                .keys(&parts)
                .iter()
                .any(|key| self.graph.spells(key))
        })
    }

    pub fn is_empty(&self) -> bool {
        self.graph.ends.is_empty()
    }
}

/// Commands in source order. A command may lower to several trace steps.
#[derive(serde::Serialize)]
pub struct ListPipeline {
    pub input: String,
    pub commands: Vec<ListStage>,
}

#[derive(serde::Serialize)]
pub struct ListStage {
    pub op: &'static str,
    pub stage: String,
}

pub struct Explanation {
    pub pipeline: Option<ListPipeline>,
    pub expression: String,
    /// The compiler introduced this step to implement a surface construct.
    pub synthetic: bool,
    internal: bool,
    written_amount: bool,
    body: Option<String>,
    pub member: Option<String>,
    pub op: String,
    style: Option<Arc<crate::lower::display::Format>>,
    temporal: lemma_core::Temporal,
    path: Vec<Segment>,
    formatted: OnceCell<Option<String>>,
    violations: Vec<Violation>,
    state: State,
    result: CoreOutcome,
    pub repository: Option<String>,
    pub spec: String,
    pub effective_from: Option<u64>,
    pub instance: String,
    pub positions: Vec<usize>,
    pub origins: Vec<(String, Span)>,
    /// Indices into this explanation, in evaluation order.
    pub reads: Vec<usize>,
}

impl Explanation {
    /// Read the exact result at this step without evaluating again.
    pub fn value(&self) -> Option<Value> {
        decode_result(&self.state, self.result)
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

impl Requirement {
    fn bound_message(&self, kind: Option<&crate::parsing::PrimitiveKind>) -> Option<&'static str> {
        use crate::parsing::PrimitiveKind::*;
        let range = matches!(
            kind,
            Some(NumberRange | MeasureRange | DateRange | TimeRange | RatioRange)
        );
        match self {
            Self::Length => Some("The text must have the specified length."),
            Self::Decimals => Some("The number exceeds the permitted decimal places."),
            Self::Options => Some("The value must be one of the available options."),
            Self::EmptyAverage => Some("Cannot compute the average of an empty list."),
            Self::Lower => Some("The lower endpoint is below the minimum"),
            Self::Upper => Some("The upper endpoint is above the maximum"),
            Self::Minimum if range => Some("The span is below the minimum width"),
            Self::Maximum if range => Some("The span is above the maximum width"),
            Self::Minimum => Some("The value is below the minimum"),
            Self::Maximum => Some("The value is above the maximum"),
            _ => None,
        }
    }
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
            Req::Stated(lemma_core::goal::LIST_EMPTY, _) => Self::EmptyAverage,
            Req::Stated(lemma_core::goal::LOWER, _) => Self::Lower,
            Req::Stated(lemma_core::goal::UPPER, _) => Self::Upper,
            Req::Stated(lemma_core::goal::MINIMUM, _) => Self::Minimum,
            Req::Stated(lemma_core::goal::MAXIMUM, _) => Self::Maximum,
            Req::Stated(lemma_core::goal::LENGTH, _) => Self::Length,
            Req::Stated(lemma_core::goal::DECIMALS, _) => Self::Decimals,
            Req::Stated(lemma_core::goal::OPTIONS, _) => Self::Options,
            Req::Stated(..) => Self::Stated,
        }
    }
}

#[derive(serde::Serialize)]
#[serde(tag = "type", content = "value", rename_all = "snake_case")]
pub enum Value {
    Boolean(bool),
    Number(#[serde(serialize_with = "explain::rational")] Parts),
    Text(String),
    Ratio(#[serde(serialize_with = "explain::rational")] Parts),
    Amount(
        #[serde(serialize_with = "explain::rational")] Parts,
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

fn decode_result(state: &State, result: CoreOutcome) -> Option<Value> {
    match result {
        CoreOutcome::Val(id) => Some(decode(&state.borrow(), id)),
        CoreOutcome::Violation(_) => None,
    }
}

impl PartialEq<rust_decimal::Decimal> for Value {
    fn eq(&self, other: &rust_decimal::Decimal) -> bool {
        use lemma_core::math::naturals::same;
        let Self::Number(n) = self else {
            return false;
        };
        let expected = parts(&crate::lower::decimal(other.mantissa(), other.scale()));
        n.is_negative() == expected.is_negative()
            && same(n.numerator(), expected.numerator())
            && same(n.denominator(), expected.denominator())
    }
}

fn decode(state: &lemma_core::SharedAnswer, id: usize) -> Value {
    let heap = state.heap();
    match heap.cells[id] {
        Cell::Bool(b) => Value::Boolean(b),
        Cell::Num(n) => Value::Number(parts(&heap.rational(n))),
        Cell::Amount(n, Measure::Ratio) => Value::Ratio(parts(&heap.rational(n))),
        Cell::Amount(n, Measure::Dimension(d)) => Value::Amount(
            parts(&heap.rational(n)),
            heap.dims_of(d)
                .iter()
                .map(|&(measure, power)| (state.sources().measures[measure].clone(), power))
                .collect(),
        ),
        Cell::Text(t) => Value::Text(
            heap.words_of(t)
                .iter()
                .map(|&c| char::from_u32(c).expect("BUG: admitted text is Unicode"))
                .collect(),
        ),
        Cell::Range(a, b) => Value::Range(Box::new((decode(state, a), decode(state, b)))),
        Cell::List(s) => Value::List { len: s.len },
        Cell::Inst(..) => Value::Instance,
        Cell::Keyed(rows, ..) => Value::Keyed { len: rows.len },
        _ => unreachable!("BUG: expected a value cell"),
    }
}

impl Outcome {
    fn new(state: State, target: Target, formats: Arc<AnswerFormats>, result: CoreOutcome) -> Self {
        Self(Rc::new(ResultData {
            formats,
            formatted: OnceCell::new(),
            state,
            target,
            result,
            needed: OnceCell::new(),
            explanation: OnceCell::new(),
        }))
    }

    pub fn value(&self) -> Option<Value> {
        decode_result(&self.0.state, self.0.result)
    }

    /// The selected spec name and caller-visible instance path.
    pub fn instance(&self) -> Option<(String, String)> {
        use lemma_core::eval::cells;
        let CoreOutcome::Val(id) = self.0.result else {
            return None;
        };
        let state = self.0.state.borrow();
        let heap = state.heap();
        let instance = cells::instance_of_value(heap, id)?;
        let d = cells::instance_definition(heap, instance);
        let path = cells::path_segments(heap, cells::instance_path(heap, instance));
        let parts = self
            .0
            .formats
            .execution
            .caller_path(&path)
            .expect("BUG: admitted instance has a caller path");
        Some((
            state.sources().definitions[d].identity.name.clone(),
            path_string(&parts),
        ))
    }

    pub fn violations(&self) -> Vec<Violation> {
        let state = self.0.state.borrow();
        self.decode_violations(&state, self.0.result)
    }

    fn decode_violations(
        &self,
        state: &lemma_core::SharedAnswer,
        outcome: CoreOutcome,
    ) -> Vec<Violation> {
        let sources = state.outcome_sources(outcome);
        sources
            .into_iter()
            .map(|mut v| {
                if let Some((prefix, _, subject)) = self.0.formats.calendar_caller(&v.path) {
                    v.path.truncate(prefix);
                    v.path.push(Segment::Member(subject.to_owned()));
                }
                let requirement = Requirement::from(v.requirement);
                let kind = match v.path.as_slice() {
                    [Segment::Member(name)] => self.0.formats.primitives.get(name),
                    _ => None,
                };
                Violation {
                    path: path_string(&v.path),
                    positions: v.enclosing.iter().map(|e| e.position).collect(),
                    message: v
                        .message
                        .or_else(|| requirement.bound_message(kind))
                        .map(str::to_owned),
                    requirement,
                }
            })
            .collect()
    }

    pub fn needed(&self) -> &Needed {
        self.0.needed.get_or_init(|| {
            let mut answer = self.0.state.borrow_mut();
            let graph = match &self.0.target {
                Target::Root(label) => answer.query(*label).map(|pair| pair.0),
                Target::Nested(path) => answer.needed_at(path),
            }
            .expect("BUG: missing query target");
            Needed {
                state: self.0.state.clone(),
                graph,
            }
        })
    }

    /// Trace just this result. The ordered graph is built once, on first use.
    pub fn explain(&self) -> &ExplanationGraph {
        self.0.explanation.get_or_init(|| self.build_explanation())
    }
}

impl PartialEq<i64> for Outcome {
    fn eq(&self, other: &i64) -> bool {
        let state = self.0.state.borrow();
        let CoreOutcome::Val(id) = self.0.result else {
            return false;
        };
        let Cell::Num(number) = state.heap().cells[id] else {
            return false;
        };
        small_integer(&state.heap().rational(number)) == Some(i128::from(*other))
    }
}

impl std::fmt::Debug for Outcome {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.value() {
            Some(Value::Number(parts)) => f
                .debug_struct("Number")
                .field("negative", &parts.is_negative())
                .field("numerator", &parts.numerator().limbs)
                .field("denominator", &parts.denominator().limbs)
                .finish(),
            Some(Value::Boolean(b)) => b.fmt(f),
            Some(Value::Text(s)) => s.fmt(f),
            Some(v) => std::mem::discriminant(&v).fmt(f),
            None => self.violations().fmt(f),
        }
    }
}
