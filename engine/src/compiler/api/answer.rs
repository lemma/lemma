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
    math::rationals::small_integer,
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
        let mut result = serializer.serialize_struct("Outcome", 2)?;
        result.serialize_field("value", &self.value())?;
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
    needed: OnceCell<KeyGraph>,
    explanation: OnceCell<ExplanationGraph>,
}

/// Input paths that could supply missing data for this outcome.
pub struct Needed<'a> {
    state: &'a State,
    execution: &'a crate::runtime::ExecutionPlan,
    graph: &'a KeyGraph,
}

impl Needed<'_> {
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

    /// Concrete caller inputs that can still contribute to this result, in
    /// query order. A possible future row has no caller position yet. Its
    /// symbolic dependencies remain available through [Self::contains].
    pub fn paths(&self) -> Vec<String> {
        use crate::runtime::eval::{heap::Seg, query::graph::SegPat};
        let graph = self.graph;
        if graph.ends.is_empty() {
            return Vec::new();
        }
        let mut edges = vec![Vec::new(); graph.nodes];
        let mut ends = vec![false; graph.nodes];
        for &(from, part, to) in &graph.edges {
            edges[from].push((part, to));
        }
        for &end in &graph.ends {
            ends[end] = true;
        }
        let mut paths = indexmap::IndexSet::new();
        let mut stack = vec![(0, 0, None)];
        let mut key = Vec::new();
        let mut active = vec![false; graph.nodes];
        while let Some((node, depth, step)) = stack.pop() {
            key.truncate(depth);
            if let Some(part) = step {
                key.push(part);
            }
            if active[node] {
                active[node] = false;
                continue;
            }
            active[node] = true;
            stack.push((node, key.len(), None));
            if ends[node] {
                let path = self
                    .execution
                    .caller_path(&key)
                    .expect("BUG: query key must have a caller path");
                // Only expose paths which resolve back to this physical
                // input. Do not search the entire graph again for each end.
                if self.state.borrow().keys(&path).iter().any(|candidate| {
                    candidate.len() == key.len()
                        && candidate
                            .iter()
                            .zip(&key)
                            .all(|(&a, &b)| crate::runtime::eval::heap::same_seg(a, b))
                }) {
                    paths.insert(path_string(&path));
                }
            }
            for &(part, to) in &edges[node] {
                if active[to] {
                    continue;
                }
                let mut push = |segment| stack.push((to, key.len(), Some(segment)));
                match part {
                    SegPat::Application(l) => push(Seg::Application(l)),
                    SegPat::Label(l) => push(Seg::Label(l)),
                    SegPat::Positions(lo, hi) => {
                        (lo..=hi).rev().for_each(|p| push(Seg::Position(p)))
                    }
                    SegPat::AnyPosition => {}
                }
            }
        }
        paths.into_iter().collect()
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

pub use crate::runtime::{Requirement, Value, Violation};

fn decode_result(state: &State, result: CoreOutcome) -> Option<Value> {
    match result {
        CoreOutcome::Val(id) => Some(state.borrow().decode(id)),
        CoreOutcome::Violation(_) => None,
    }
}

impl PartialEq<rust_decimal::Decimal> for Value {
    fn eq(&self, other: &rust_decimal::Decimal) -> bool {
        let Self::Number(n) = self else {
            return false;
        };
        *n == crate::Rational::from(*other)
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

    /// The selected spec name and caller-visible instance path.
    pub fn instance(&self) -> Option<(String, String)> {
        let (identity, path) = self.instance_details()?;
        Some((identity.name.clone(), path))
    }

    pub(super) fn instance_details(&self) -> Option<(&crate::runtime::Identity, String)> {
        use crate::runtime::eval::cells;
        let CoreOutcome::Val(id) = self.0.result else {
            return None;
        };
        let state = self.0.state.borrow();
        let heap = state.heap();
        let instance = cells::instance_of_value(heap, id)?;
        let d = cells::instance_definition(heap, instance);
        let path = cells::path_segments(heap, cells::instance_path(heap, instance));
        let mut parts = self
            .0
            .formats
            .execution
            .caller_path(&path)
            .expect("BUG: admitted instance has a caller path");
        for part in &mut parts {
            if let Segment::Application(name) = part {
                if let Some(public) = self.0.formats.selected_row_names.get(name) {
                    name.clone_from(public);
                }
            }
        }
        Some((
            &self.0.formats.execution.sources().definitions[d].identity,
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
                    [Segment::Member(name)] => self
                        .0
                        .formats
                        .primitives
                        .get(&self.0.formats.public)
                        .and_then(|kinds| kinds.get(name)),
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
    pub fn needed(&self) -> Needed<'_> {
        let graph = self.0.needed.get_or_init(|| {
            let mut answer = self.0.state.borrow_mut();
            match &self.0.target {
                Target::Root(label) => on_demand(answer.query(*label)).map(|pair| pair.0),
                Target::Nested(path) => on_demand(answer.needed_at(path)),
            }
            .expect("BUG: missing query target")
        });
        Needed {
            state: &self.0.state,
            execution: &self.0.formats.execution,
            graph,
        }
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
