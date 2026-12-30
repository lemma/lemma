mod options;
pub use options::Choice;
mod explain;
pub use explain::ExplanationGraph;
mod format;
mod render;
use super::data::{self, path_string, segments};
use super::AnswerFormats;
use crate::runtime::{
    eval::{
        cells,
        heap::{Cell, Seg},
        outcome::{Outcome as CoreOutcome, Place},
        query::{graph::KeyGraph, machine::RequiredKeys},
    },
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
/// Root and nested results, texts, explanations and dependencies are computed when they are first read.
/// Reading them panics when the host cannot address the storage they need.
pub struct Answer {
    formats: Arc<AnswerFormats>,
    state: State,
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
    pub(super) fn new(formats: Arc<AnswerFormats>, answer: crate::runtime::SharedAnswer) -> Self {
        let roots = (0..formats.labels.len()).map(|_| OnceCell::new()).collect();
        Self {
            formats,
            state: Rc::new(RefCell::new(answer)),
            roots,
        }
    }

    /// Public root members in source order.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&str, &Outcome)> {
        on_demand(self.state.borrow_mut().read_all());
        self.formats
            .labels
            .keys()
            .map(|name| (name.as_str(), &self[name.as_str()]))
    }

    /// Look up a root, an instance member or a one-based list element.
    pub fn get(&self, name: &str) -> Option<Outcome> {
        if let Some(root) = self.root(name) {
            return Some(root.clone());
        }
        let path = nested(name)?;
        let result = on_demand(self.state.borrow_mut().outcome_at(&path))?;
        Some(Outcome::new(
            self.state.clone(),
            Target::Nested(path),
            self.formats.clone(),
            result,
        ))
    }

    /// Look up a rule of the root, or of an instance below it such as `staff.2.salary`.
    pub fn rule(&self, name: &str) -> Result<Outcome, crate::Error> {
        let missing = |suggestion| crate::Error::UnknownRule {
            path: name.to_owned(),
            suggestion,
        };
        let (prefix, field) = name.rsplit_once('.').map_or(("", name), |(prefix, field)| {
            (&name[..prefix.len() + 1], field)
        });
        let definition = if prefix.is_empty() {
            self.formats.public
        } else {
            let parts = nested(name).ok_or_else(|| missing(None))?;
            let Some((Segment::Member(_), above)) = parts.split_last() else {
                return Err(missing(None));
            };
            let mut answer = self.state.borrow_mut();
            let Some(CoreOutcome::Val(id)) = on_demand(answer.outcome_at(above)) else {
                return Err(missing(None));
            };
            let instance =
                cells::instance_of_value(answer.heap(), id).ok_or_else(|| missing(None))?;
            cells::instance_definition(answer.heap(), instance)
        };
        {
            let answer = self.state.borrow();
            let source = &answer.sources().definitions[definition];
            let is_rule = |label| self.formats.formulas.is_rule(definition, label);
            let label = if prefix.is_empty() {
                self.formats.root(field).map(|(_, label)| label)
            } else {
                source.label(field)
            };
            if !label.is_some_and(is_rule) {
                let candidates = source
                    .members
                    .iter()
                    .filter(|(label, _)| is_rule(**label))
                    .map(|(_, decl)| decl.name.as_str());
                let suggestion = crate::compiler::lower::string_distance::closest_name(
                    &field.to_ascii_lowercase(),
                    candidates,
                )
                .map(|name| format!("{prefix}{name}"));
                return Err(missing(suggestion));
            }
        }
        self.get(name).ok_or_else(|| missing(None))
    }

    fn root(&self, name: &str) -> Option<&Outcome> {
        let (index, label) = self.formats.root(name)?;
        // Public names are dense in declaration order even when labels have gaps.
        Some(self.roots[index].get_or_init(|| {
            let result = on_demand(self.state.borrow_mut().read_member(label))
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

/// The path of a name below the root.
fn nested(name: &str) -> Option<Vec<Segment>> {
    segments(name).filter(|path| path.len() > 1)
}

impl AnswerFormats {
    /// The position and the label of a root member.
    fn root(&self, name: &str) -> Option<(usize, usize)> {
        let (index, _, &label) = self
            .labels
            .get_full(name)
            .or_else(|| self.labels.get_full(&name.to_ascii_lowercase()))?;
        Some((index, label))
    }

    /// The place that [`Answer::get`] explains for a name.
    fn place(&self, answer: &mut crate::runtime::SharedAnswer, name: &str) -> Option<Place> {
        match self.root(name) {
            Some((_, label)) => answer.root_place(label),
            None => on_demand(answer.place_at(&nested(name)?)),
        }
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
    /// The open and the known data.
    query: OnceCell<(KeyGraph, KeyGraph)>,
    required: OnceCell<Option<Vec<String>>>,
    explanation: OnceCell<ExplanationGraph>,
}

/// A set of input paths of one outcome, as a caller writes them.
pub struct InputPaths<'a> {
    state: &'a State,
    execution: &'a crate::runtime::ExecutionPlan,
    graph: &'a KeyGraph,
}

impl InputPaths<'_> {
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

    /// The concrete paths of the set, in query order. A possible future row has no caller position yet. Its
    /// symbolic dependencies remain available through [Self::contains].
    pub fn paths(&self) -> Vec<String> {
        use crate::runtime::eval::query::graph::SegPat;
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
                paths.extend(caller_name(&self.state.borrow(), self.execution, &key));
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

/// The path that a caller writes for an input. Only a path that resolves back
/// to this physical input is one.
fn caller_name(
    answer: &crate::runtime::SharedAnswer,
    execution: &crate::runtime::ExecutionPlan,
    key: &[Seg],
) -> Option<String> {
    let path = execution
        .caller_path(key)
        .expect("BUG: query key must have a caller path");
    answer
        .keys(&path)
        .iter()
        .any(|candidate| {
            candidate.len() == key.len()
                && candidate
                    .iter()
                    .zip(key)
                    .all(|(&a, &b)| crate::runtime::eval::heap::same_seg(a, b))
        })
        .then(|| path_string(&path))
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

/// One step of an explanation. Its path and its authored text are built when they are read.
pub struct Explanation {
    pub pipeline: Option<ListPipeline>,
    expression: explain::Text,
    /// The compiler introduced this step to implement a surface construct.
    pub synthetic: bool,
    internal: bool,
    written_amount: bool,
    body: Option<explain::Text>,
    pub member: Option<String>,
    pub op: String,
    style: Option<Arc<crate::compiler::lower::display::Format>>,
    temporal: crate::runtime::Temporal,
    /// The instance that owns the units of the result.
    owner: explain::Owner,
    formatted: OnceCell<Option<String>>,
    /// Shared by the steps with the same violations.
    violations: Rc<[Violation]>,
    shared: Rc<explain::Shared>,
    result: CoreOutcome,
    pub book: Option<String>,
    pub spec: String,
    pub effective_from: Option<u64>,
    instance: usize,
    pub positions: Vec<usize>,
    pub origins: Vec<(String, Span)>,
    /// Indices into this explanation, in evaluation order.
    pub reads: Vec<usize>,
    /// The explanation stops at this rule. Explain [`Explanation::path`] for the steps behind it.
    pub more: bool,
}

impl Explanation {
    /// Read the exact result at this step without evaluating again.
    pub fn value(&self) -> Option<Value> {
        decode_result(&self.shared.state, self.result)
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
            query: OnceCell::new(),
            required: OnceCell::new(),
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
        let CoreOutcome::Val(id) = self.0.result else {
            return None;
        };
        let state = self.0.state.borrow();
        let heap = state.heap();
        let instance = cells::instance_of_value(heap, id)?;
        let d = cells::instance_definition(heap, instance);
        let path = cells::path_segments(heap, cells::instance_path(heap, instance));
        let execution = &self.0.formats.execution;
        let mut parts = execution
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
        state
            .outcome_sources(outcome)
            .into_iter()
            .map(Violation::from)
            .collect()
    }

    /// The data without which this result never has a value, whatever else is supplied, in
    /// ascending order. It doesn't depend on the data that was supplied. `None` means that no
    /// data gives this result a value.
    pub fn required(&self) -> Option<&[String]> {
        self.0
            .required
            .get_or_init(|| {
                let mut answer = self.0.state.borrow_mut();
                let keys = match &self.0.target {
                    Target::Root(label) => on_demand(answer.required(*label)),
                    Target::Nested(path) => on_demand(answer.required_at(path)),
                }
                .expect("BUG: missing required target");
                let RequiredKeys::Keys(keys) = keys else {
                    return None;
                };
                let paths: indexmap::IndexSet<_> = keys
                    .into_iter()
                    .filter_map(|key| {
                        let key = cells::path_segments(answer.heap(), key);
                        caller_name(&answer, &self.0.formats.execution, &key)
                    })
                    .collect();
                Some(paths.into_iter().collect())
            })
            .as_deref()
    }

    /// The data without a value that can still matter to this result. No other data without a
    /// value can give it one, so if it is empty and there is no value, there never is one. It can
    /// hold data that turns out not to help, such as `x` in `x / i` when `i` is 0.
    pub fn open(&self) -> InputPaths<'_> {
        self.paths(&self.query().0)
    }

    /// The data with a value, supplied or by default, that this result can use. Changing data
    /// that is neither open nor known doesn't change the result.
    pub fn known(&self) -> InputPaths<'_> {
        self.paths(&self.query().1)
    }

    fn paths<'a>(&'a self, graph: &'a KeyGraph) -> InputPaths<'a> {
        InputPaths {
            state: &self.0.state,
            execution: &self.0.formats.execution,
            graph,
        }
    }

    /// Compute the dependencies on first use and reuse the graphs on subsequent calls.
    fn query(&self) -> &(KeyGraph, KeyGraph) {
        self.0.query.get_or_init(|| {
            let mut answer = self.0.state.borrow_mut();
            match &self.0.target {
                Target::Root(label) => on_demand(answer.query(*label)),
                Target::Nested(path) => on_demand(answer.query_at(path)),
            }
            .expect("BUG: missing query target")
        })
    }

    /// Trace just this result. The ordered graph is built once, on first use.
    pub fn explain(&self) -> &ExplanationGraph {
        self.0
            .explanation
            .get_or_init(|| self.build_explanation(None))
    }

    /// Trace this result through a number of levels of rules. One level has the steps of this
    /// rule and the results of the rules that it reads. A step with [`Explanation::more`] is a
    /// rule whose own steps are left out. Look up its path with [`Answer::get`] to explain it.
    ///
    /// A rule that its path does not lead back to is always explained in place, as part of the
    /// level that reads it.
    pub fn explain_to(&self, levels: std::num::NonZeroUsize) -> ExplanationGraph {
        self.build_explanation(Some(levels.get()))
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
