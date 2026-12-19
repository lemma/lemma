mod options;
pub use options::Choice;
mod explain;
pub use explain::ExplanationGraph;
mod format;
mod render;
use super::data::{path_string, segments};
use super::AnswerFormats;
use crate::runtime::{
    eval::{heap::Cell, outcome::Outcome as CoreOutcome, query::graph::KeyGraph},
    math::rationals::{parts, small_integer},
    Segment, Span,
};
use std::sync::Arc;
use std::{
    cell::{OnceCell, RefCell},
    ops::Index,
    rc::Rc,
};

type State = Rc<RefCell<crate::runtime::SharedAnswer>>;

/// Take a part that is computed when it is first read. Reading a part grows the
/// storage of the answer. Like a growing `Vec`, it panics when the host cannot
/// address what the part needs.
fn on_demand<T>(part: Result<T, crate::runtime::RequestError>) -> T {
    part.unwrap_or_else(|reason| panic!("the host has no room for this result: {reason:?}"))
}

/// Results of one evaluation. Index a declared root or use [`Answer::get`] for a nested path.
///
/// Nested results, texts, explanations and dependencies are computed when they are first read.
/// Reading them panics when the host cannot address the storage they need.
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
        let preview = self.preview();
        let fields = 2 + usize::from(preview.is_some());
        let mut result = serializer.serialize_struct("Outcome", fields)?;
        result.serialize_field("value", &self.value())?;
        // Only a symbolic value has a preview. A fraction is its own exact rendering.
        if let Some(preview) = &preview {
            result.serialize_field("preview", preview)?;
        }
        result.serialize_field("violations", &self.violations())?;
        result.end()
    }
}

impl Answer {
    pub(super) fn new(
        formats: Arc<AnswerFormats>,
        answer: crate::runtime::SharedAnswer,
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
        let result = on_demand(self.state.borrow_mut().outcome_at(&path))?;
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
    fn calendar_caller(
        &self,
        path: &[Segment],
    ) -> Option<(usize, &crate::runtime::Identity, &str)> {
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
/// A member result with on-demand dependency and explanation queries.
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

/// Input paths that could supply missing data for this outcome.
pub struct Needed {
    state: State,
    graph: KeyGraph,
}

impl Needed {
    /// Test a caller-visible path such as `staff.2.salary`. Row numbers start at one.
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
    style: Option<Arc<crate::compiler::lower::display::Format>>,
    temporal: crate::runtime::Temporal,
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

    /// A separately rounded preview of an exact radical, when certified.
    pub fn decimal_preview(&self) -> Option<String> {
        radical_preview(&self.state, self.result)
    }

    /// The preview of a symbolic value, or that none is certified.
    pub fn preview(&self) -> Option<Preview> {
        preview(&self.state, self.result)
    }
}

/// A decimal rendering of a symbolic value. It never replaces the exact value
/// and is absent for fractions, which are their own exact rendering.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(tag = "status", content = "decimal", rename_all = "snake_case")]
pub enum Preview {
    /// The nearest multiple of 10⁻²⁸, certified against the exact value.
    Rounded(String),
    /// No rounding of this value is certified. Only the exact value is known.
    Unavailable,
}

fn preview(state: &State, result: CoreOutcome) -> Option<Preview> {
    let CoreOutcome::Val(id) = result else {
        return None;
    };
    let symbolic = matches!(
        state.borrow().heap().cells[id],
        Cell::Radical(..) | Cell::Pair(..)
    );
    symbolic.then(|| radical_preview(state, result).map_or(Preview::Unavailable, Preview::Rounded))
}

impl Requirement {
    fn bound_message(
        &self,
        kind: Option<&crate::compiler::parsing::PrimitiveKind>,
    ) -> Option<&'static str> {
        use crate::compiler::parsing::PrimitiveKind::*;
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

pub use crate::runtime::{Requirement, Value, Violation};

fn radical_preview(state: &State, result: CoreOutcome) -> Option<String> {
    let CoreOutcome::Val(id) = result else {
        return None;
    };
    let answer = state.borrow();
    let heap = answer.heap();
    let Cell::Radical(handle, _) = heap.cells[id] else {
        return None;
    };
    let q = parts(&crate::runtime::eval::exact::preview(heap, handle)?);
    Some(super::decimal::render(
        q.is_negative(),
        q.numerator(),
        q.denominator(),
    ))
}

fn decode_result(state: &State, result: CoreOutcome) -> Option<Value> {
    match result {
        CoreOutcome::Val(id) => Some(state.borrow().decode(id)),
        CoreOutcome::Violation(_) => None,
    }
}

impl PartialEq<rust_decimal::Decimal> for Value {
    fn eq(&self, other: &rust_decimal::Decimal) -> bool {
        use crate::runtime::math::naturals::same;
        let Self::Number(n) = self else {
            return false;
        };
        let expected = parts(&crate::compiler::lower::decimal(
            other.mantissa(),
            other.scale(),
        ));
        n.is_negative() == expected.is_negative()
            && same(n.numerator(), expected.numerator())
            && same(n.denominator(), expected.denominator())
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

    /// Read the typed result. Inspect [`Outcome::violations`] if there is no value.
    pub fn value(&self) -> Option<Value> {
        decode_result(&self.0.state, self.0.result)
    }

    /// A separately rounded preview of an exact radical, when certified.
    pub fn decimal_preview(&self) -> Option<String> {
        radical_preview(&self.0.state, self.0.result)
    }

    /// The preview of a symbolic value, or that none is certified.
    pub fn preview(&self) -> Option<Preview> {
        preview(&self.0.state, self.0.result)
    }

    /// The selected spec name and caller-visible instance path.
    pub fn instance(&self) -> Option<(String, String)> {
        use crate::runtime::eval::cells;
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

    /// Return the ordered sources of a violation, or an empty list for a value.
    pub fn violations(&self) -> Vec<Violation> {
        let state = self.0.state.borrow();
        self.decode_violations(&state, self.0.result)
    }

    fn decode_violations(
        &self,
        state: &crate::runtime::SharedAnswer,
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
                let kind = match v.path.as_slice() {
                    [Segment::Member(name)] => self.0.formats.primitives.get(name),
                    _ => None,
                };
                let mut violation = Violation::from(v);
                if violation.message.is_none() {
                    violation.message =
                        violation.requirement.bound_message(kind).map(str::to_owned);
                }
                violation
            })
            .collect()
    }

    /// Compute missing dependencies on first use and reuse the graph on subsequent calls.
    pub fn needed(&self) -> &Needed {
        self.0.needed.get_or_init(|| {
            let mut answer = self.0.state.borrow_mut();
            let graph = match &self.0.target {
                Target::Root(label) => on_demand(answer.query(*label)).map(|pair| pair.0),
                Target::Nested(path) => on_demand(answer.needed_at(path)),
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
