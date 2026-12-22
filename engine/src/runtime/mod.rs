//! Admission and execution of in-memory Lemma IR on 32-bit and 64-bit hosts.
//! A plan owns its checked program. Each answer owns its request-local storage.

/// The first microsecond outside the supported UTC calendar.
pub const END_OF_DATES: u64 = 315_537_897_600_000_000;

pub(crate) use crate::verified::eval;
#[cfg(feature = "compiler")]
pub(crate) use crate::verified::{ir, math, plan};

mod codec;
pub use codec::CodecError;
mod input;
mod representation;
mod row_index;
mod rows;
mod source;
mod storage;
pub(crate) mod value;
pub use value::{Requirement, ResultValue, Value, Violation};

/// A private size-one row is mapped to its declaring measure in traces.
pub const BASIS_PREFIX: &str = "#basis:";
use rows::{Replacements, Rows};
pub use source::{
    path_string, segments, Declaration, DefinitionSource, Diagnostic, Identity, Origin, Segment,
    Sources, Span, Temporal, TraceStep, ViolationSource,
};

pub use crate::verified::eval::request::ReqVal;
use crate::verified::eval::{
    context::{Ctx, Prepared},
    heap::Heap,
    outcome::{Explained, Memo, Outcome, Place},
    query::{graph::KeyGraph, machine::MustKeys},
    request::Request,
};
use crate::verified::ir::{annotations::Annotations, program::Program};
use crate::verified::plan::{try_missing_list_fallback, try_plan};
pub use input::{Input, RequestError};

/// A compiled program with source mappings. Use [`Artifact::load`] to admit it.
pub struct Artifact {
    pub program: Program,
    pub sources: Sources,
    pub annotations: Annotations,
}

/// Why a compiled artifact could not be admitted or prepared.
pub enum LoadError {
    Platform,
    Room(eval::storage::Stop),
    Representation(&'static str),
    Expression(usize),
    Annotation(usize),
    MissingListFallback {
        definition: usize,
        label: usize,
        span: Span,
    },
    Rejected(Vec<Diagnostic>),
}

impl From<eval::storage::Stop> for LoadError {
    fn from(reason: eval::storage::Stop) -> Self {
        Self::Room(reason)
    }
}

impl std::fmt::Debug for LoadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Platform => f.write_str("Core requires a 32-bit or 64-bit target"),
            Self::Room(_) => f.write_str("this machine has no room for the program"),
            Self::Representation(reason) => f.write_str(reason),
            Self::Expression(i) => write!(f, "invalid expression node {i}"),
            Self::Annotation(i) => write!(f, "invalid annotation node {i}"),
            Self::MissingListFallback {
                definition,
                label,
                span,
            } => write!(
                f,
                "{}:{}: input list {definition}.{label} needs a fallback",
                span.file, span.start
            ),
            Self::Rejected(reports) => {
                write!(f, "Core rejected program with {} reports", reports.len())
            }
        }
    }
}

/// An admitted, prepared program. Each evaluation creates independent request storage.
pub struct ExecutionPlan {
    prepared: Prepared,
    rows: Rows,
    names: Vec<source::Names>,
    bases: Vec<source::Basis>,
    sources: Sources,
}

/// An immutable artifact admitted by Core.
/// Extracting the editable artifact consumes the admission.
pub struct Admitted(Artifact, Vec<source::Names>);

impl Artifact {
    /// Verify the representation before Core traverses any expression or annotation.
    pub fn checked(self) -> Result<Self, LoadError> {
        self.admit().map(Admitted::into_artifact)
    }

    /// Check once and retain ownership until preparation.
    pub fn admit(self) -> Result<Admitted, LoadError> {
        self.admit_with(&mut storage::Allocation::Growing)
    }

    pub(crate) fn admit_with(
        mut self,
        host: &mut impl eval::storage::Storage,
    ) -> Result<Admitted, LoadError> {
        if !matches!(usize::BITS, 32 | 64) {
            return Err(LoadError::Platform);
        }
        let sizes = representation::validate(host, &mut self)?;
        let names = self.sources.check(host, &self.program, &sizes)?;
        let verdict = try_plan(&self.program, &self.annotations, host)?;
        if let Err(reports) = verdict {
            use crate::verified::plan::premises::TableBuffer;
            let mut diagnostics = host.fresh(reports.len())?;
            for report in reports {
                diagnostics.push(self.sources.diagnose(host, &self.program, &sizes, report)?);
            }
            return Err(LoadError::Rejected(diagnostics));
        }
        if let Some((definition, label)) =
            try_missing_list_fallback(&self.program, &self.annotations, host)?
        {
            let span = self.sources.definitions[definition].members[&label].occurrences[0]
                .try_copy(host)?;
            return Err(LoadError::MissingListFallback {
                definition,
                label,
                span,
            });
        }
        Ok(Admitted(self, names))
    }

    /// Prepare a freshly admitted artifact for repeated requests.
    pub fn load(self) -> Result<ExecutionPlan, LoadError> {
        self.load_with(&mut storage::Allocation::Growing)
    }

    fn load_with(self, host: &mut impl eval::storage::Storage) -> Result<ExecutionPlan, LoadError> {
        self.admit_with(host)?.prepare_with(host)
    }
}

#[cfg(feature = "compiler")]
pub(crate) fn prepare_core(
    program: Program,
    annotations: Annotations,
    host: &mut impl eval::storage::Storage,
) -> Result<Prepared, LoadError> {
    Prepared::try_new(program, annotations, host).map_err(LoadError::Room)
}

impl Admitted {
    /// Compiler checks that only inspect the admitted expressions do not need
    /// the additional size nodes used by evaluation.
    #[cfg(feature = "compiler")]
    pub(crate) fn validation_tables(
        &self,
        host: &mut impl eval::storage::Storage,
    ) -> Result<eval::context::Tables, LoadError> {
        let program = &self.0.program;
        let annotations = &self.0.annotations;
        let roots = plan::room::try_index(program, annotations, host)?;
        let members = eval::context::try_declarations(program, host)?;
        Ok(eval::context::try_indexed_tables(
            program,
            annotations,
            members,
            roots,
            host,
        )?)
    }

    pub fn artifact(&self) -> &Artifact {
        &self.0
    }

    pub fn into_artifact(self) -> Artifact {
        self.0
    }

    pub fn prepare(self) -> Result<ExecutionPlan, LoadError> {
        self.prepare_with(&mut storage::Allocation::Growing)
    }

    fn prepare_with(
        self,
        host: &mut impl eval::storage::Storage,
    ) -> Result<ExecutionPlan, LoadError> {
        let mut artifact = self.0;
        let prepared = Prepared::try_new(artifact.program, artifact.annotations, host)?;
        Ok(ExecutionPlan {
            rows: Rows::new(&prepared.program, &artifact.sources, host)?,
            bases: artifact.sources.take_bases(host)?,
            names: self.1,
            sources: artifact.sources,
            prepared,
        })
    }
}

impl ExecutionPlan {
    #[cfg(feature = "compiler")]
    pub(crate) fn prepared(&self) -> &Prepared {
        &self.prepared
    }

    /// Whether this artifact was prepared for the requested UTC instant.
    pub fn covers(&self, instant: u64) -> bool {
        self.sources
            .selection_window
            .map_or(instant == self.sources.selection, |(start, end)| {
                (start..end).contains(&instant)
            })
    }

    /// Select the root and inherited dependencies at the requested UTC instant.
    pub fn evaluate_at(&self, instant: u64, input: Input) -> Result<Answer<'_>, RequestError> {
        Response::evaluate(self, instant, input)
    }

    /// Evaluate root members. The answer computes nested results and dependencies on demand.
    pub fn evaluate(&self, input: Input) -> Result<Answer<'_>, RequestError> {
        Response::evaluate(self, self.sources.selection, input)
    }

    /// Retain the plan for queries after the caller releases its handle.
    pub fn evaluate_shared(
        self: &std::sync::Arc<Self>,
        input: Input,
    ) -> Result<SharedAnswer, RequestError> {
        self.evaluate_shared_at(self.sources.selection, input)
    }

    /// Keep a prepared program alive for a response at the selected instant.
    pub fn evaluate_shared_at(
        self: &std::sync::Arc<Self>,
        instant: u64,
        input: Input,
    ) -> Result<SharedAnswer, RequestError> {
        Response::evaluate(self.clone(), instant, input)
    }
}

/// A response that borrows its execution plan.
pub type Answer<'a> = Response<&'a ExecutionPlan>;
/// A response that keeps its execution plan alive.
pub type SharedAnswer = Response<std::sync::Arc<ExecutionPlan>>;

impl<P: std::ops::Deref<Target = ExecutionPlan>> Response<P> {
    fn evaluate(plan: P, instant: u64, input: Input) -> Result<Self, RequestError> {
        Self::evaluate_on(plan, instant, input, &mut storage::Allocation::Growing)
    }

    fn evaluate_on(
        plan: P,
        instant: u64,
        mut input: Input,
        host: &mut impl eval::storage::Storage,
    ) -> Result<Self, RequestError> {
        if !plan.covers(instant) {
            return Err(RequestError::Selection);
        }
        if !plan.bases.is_empty() {
            for (i, value) in input.values.iter().enumerate() {
                if matches!(value, eval::request::ReqVal::Amount(_, fs) if fs.iter().any(|f|plan.basis((f.measure,f.unit)).is_some()))
                {
                    return Err(RequestError::InvalidValue(i));
                }
            }
        }
        let replacements = plan.deliver(instant, &mut input, host)?;
        if let Some(label) = plan.rows.selection_key {
            input.supply_selection(label, instant, host)?;
        }
        let (mut heap, request) = input.finish_on(host)?;
        let ctx = Ctx::new(&plan.prepared, &request);
        if !eval::try_intake(ctx, &heap, host)? {
            return Err(RequestError::Intake);
        }
        let root = &ctx.program.definitions[ctx.program.root];
        heap.try_root_space(root.members.len(), host)?;
        let (mut memo, mut roots) = eval::try_eval_with_roots(ctx, &mut heap, &mut *host)?;
        let mut definition = ctx.program.root;
        if let Some(label) = plan.rows.family {
            use eval::{cells, reads, stacks};
            let root = roots[ctx
                .member_index(definition, label)
                .expect("BUG: admitted family")];
            let Some(Outcome::Val(value)) = reads::get(&memo, root) else {
                unreachable!("BUG: covered family selection")
            };
            let instance =
                cells::instance_of_value(&heap, value).expect("BUG: selected application");
            definition = cells::instance_definition(&heap, instance);
            let members = &ctx.program.definitions[definition].members;
            roots.clear();
            eval::machine::try_family_places(&mut heap, instance, members, &mut roots, host)?;
            eval::machine::run_roots(
                ctx,
                &mut heap,
                &mut memo,
                &roots,
                &mut stacks::CheckedStack {
                    stack: stacks::PlaceStack::new(),
                    host,
                },
            )?;
        }
        Ok(Self {
            definition,
            plan,
            instant,
            replacements,
            request,
            heap,
            memo,
            total: false,
            roots,
        })
    }
}

/// All cell IDs and places returned by this answer are local to its heap.
pub struct Response<P> {
    definition: usize,
    plan: P,
    instant: u64,
    replacements: Replacements,
    request: Request,
    heap: Heap,
    memo: Memo,
    total: bool,
    roots: Vec<Place>,
}

impl<P: std::ops::Deref<Target = ExecutionPlan>> Response<P> {
    pub fn heap(&self) -> &Heap {
        &self.heap
    }

    fn ensure_total(&mut self) -> Result<(), RequestError> {
        if !self.total {
            let ctx = Ctx::new(&self.plan.prepared, &self.request);
            self.memo = eval::total(ctx, &mut self.heap)?;
            self.total = true;
        }
        Ok(())
    }

    fn response_label(&self, definition: usize, label: usize) -> Option<usize> {
        let source = &self.plan.sources.definitions[definition];
        Some(source.members.get(&label)?.response.unwrap_or(label))
    }

    fn root(&self, label: usize) -> Option<Place> {
        let ctx = Ctx::new(&self.plan.prepared, &self.request);
        let label = self.response_label(self.definition, label)?;
        let index = ctx.member_index(self.definition, label)?;
        Some(self.roots[index])
    }

    /// Returns None only for a label outside the root definition.
    pub fn outcome(&self, label: usize) -> Option<Outcome> {
        let index = self
            .memo
            .index_of(self.root(label)?)
            .expect("BUG: evaluation contains every root");
        Some(self.memo.entries[index].outcome)
    }

    /// Read the checked unit size in this instance. An empty path denotes the
    /// root instance. The lookup shares the answer's total memo.
    pub fn unit_size(
        &mut self,
        path: &[Segment],
        measure: usize,
        unit: usize,
    ) -> Result<Option<Outcome>, RequestError> {
        use crate::verified::eval::{cells, reads};
        let instance = if path.is_empty() {
            let Some(first) = self.roots.first() else {
                return Ok(None);
            };
            cells::frame_instance(&self.heap, first.frame)
        } else {
            match self.outcome_at(path)? {
                Some(Outcome::Val(id)) => match cells::instance_of_value(&self.heap, id) {
                    Some(instance) => instance,
                    None => return Ok(None),
                },
                other => return Ok(other),
            }
        };
        let d = cells::instance_definition(&self.heap, instance);
        if Ctx::new(&self.plan.prepared, &self.request)
            .size_row(d, measure, unit)
            .is_none()
        {
            return Ok(None);
        }
        self.ensure_total()?;
        let ctx = Ctx::new(&self.plan.prepared, &self.request);
        let expr = ctx.size_of_expr(measure, unit);
        Ok(self
            .heap
            .find(crate::verified::eval::heap::Draft::FrameRoot(
                instance, None,
            ))
            .and_then(|frame| reads::get(&self.memo, Place { frame, expr })))
    }

    /// Follow a result path through members, applied specs and one-based list positions.
    /// A violation stops traversal. Empty, unknown and out-of-range paths give None.
    pub fn outcome_at(&mut self, path: &[Segment]) -> Result<Option<Outcome>, RequestError> {
        Ok(self.resolve_outcome(path)?.map(|(_, result)| result))
    }

    /// Keep the place that produced a nested result. A ready list item
    /// already holds its value and has no expression to replay.
    fn resolve_outcome(&mut self, path: &[Segment]) -> Result<Option<Resolved>, RequestError> {
        let Some((first, rest)) = path.split_first() else {
            return Ok(None);
        };
        let Some(mut at) = self.resolve_root(first) else {
            return Ok(None);
        };
        for segment in rest {
            let Outcome::Val(value) = at.1 else {
                return Ok(Some(at));
            };
            let Some(child) = self.child(value, segment) else {
                return Ok(None);
            };
            self.ensure_total()?;
            at = self.resolve_child(value, child);
        }
        Ok(Some(at))
    }

    fn resolve_root(&self, segment: &Segment) -> Option<Resolved> {
        let (Segment::Member(name) | Segment::Application(name)) = segment else {
            return None;
        };
        let root = self.definition;
        let label = self.plan.public_member(root, name)?;
        Some((Some(self.root(label)?), self.outcome(label)?))
    }

    /// The part of a value that a segment names, if the value has it.
    fn child(&self, value: usize, segment: &Segment) -> Option<Child> {
        use crate::verified::eval::cells;
        match segment {
            Segment::Position(position) => {
                let index = position.checked_sub(1)?;
                (index < cells::list_len(&self.heap, value)?).then_some(Child::Item(index))
            }
            Segment::Member(name) | Segment::Application(name) => {
                let instance = cells::instance_of_value(&self.heap, value)?;
                let d = cells::instance_definition(&self.heap, instance);
                let field = self.response_label(d, self.plan.public_member(d, name)?)?;
                Some(Child::Field(instance, field))
            }
        }
    }

    /// Read a part from the total memo.
    fn resolve_child(&mut self, value: usize, child: Child) -> Resolved {
        use crate::verified::eval::{cells, reads};
        match child {
            Child::Item(index) => {
                let thunk = cells::element(&mut self.heap, value, index);
                let reads::Forced::Got(reads, item) = reads::force(&self.heap, &self.memo, thunk)
                else {
                    unreachable!("BUG: total contains each list item")
                };
                (reads.first().copied(), item)
            }
            Child::Field(instance, field) => {
                let d = cells::instance_definition(&self.heap, instance);
                let expr = Ctx::new(&self.plan.prepared, &self.request)
                    .member_expr(d, field)
                    .expect("BUG: checked member mapping");
                let place = cells::member_place(&mut self.heap, instance, field, expr);
                let outcome = reads::get(&self.memo, place)
                    .expect("BUG: total contains every instance member");
                (Some(place), outcome)
            }
        }
    }

    /// Replay the steps of a root result. An unknown label gives None.
    pub fn explain(&mut self, label: usize) -> Result<Option<Vec<Explained>>, RequestError> {
        match self.root(label) {
            Some(root) => Ok(Some(self.explain_place(root)?)),
            None => Ok(None),
        }
    }

    fn explain_place(&mut self, root: Place) -> Result<Vec<Explained>, RequestError> {
        self.explain_on(root, &mut storage::Allocation::Growing)
    }

    fn explain_on(
        &mut self,
        root: Place,
        host: &mut impl eval::storage::Storage,
    ) -> Result<Vec<Explained>, RequestError> {
        let ctx = Ctx::new(&self.plan.prepared, &self.request);
        Ok(eval::try_explain(
            ctx,
            &mut self.heap,
            &self.memo,
            root,
            host,
        )?)
    }

    /// Returns the Needed and Known graphs, in that order.
    pub fn query(&mut self, label: usize) -> Result<Option<(KeyGraph, KeyGraph)>, RequestError> {
        match self.root(label) {
            Some(root) => Ok(Some(self.query_place(root)?)),
            None => Ok(None),
        }
    }

    /// A ready element reads no additional data.
    pub fn needed_at(&mut self, path: &[Segment]) -> Result<Option<KeyGraph>, RequestError> {
        Ok(match self.resolve_outcome(path)? {
            Some((Some(target), _)) => Some(self.query_place(target)?.0),
            Some((None, _)) => Some(eval::query::graph::GraphBuilder::new().finish()),
            None => None,
        })
    }

    fn query_place(&mut self, root: Place) -> Result<(KeyGraph, KeyGraph), RequestError> {
        self.ensure_total()?;
        let ctx = Ctx::new(&self.plan.prepared, &self.request);
        Ok(eval::query(ctx, &mut self.heap, &self.memo, root)?)
    }

    /// Compute the required keys for a root label. An unknown label gives None.
    pub fn must(&mut self, label: usize) -> Result<Option<MustKeys>, RequestError> {
        let Some(root) = self.root(label) else {
            return Ok(None);
        };
        self.ensure_total()?;
        let ctx = Ctx::new(&self.plan.prepared, &self.request);
        Ok(Some(eval::must(ctx, &mut self.heap, &self.memo, root)?))
    }
}

/// A result with the place that produced it, when it has one.
type Resolved = (Option<Place>, Outcome);

/// A part of a value: a list item by index, or a member of an instance.
enum Child {
    Item(usize),
    Field(usize, usize),
}

#[cfg(test)]
mod tests;

#[derive(Debug, PartialEq, Eq)]
pub enum DateError {
    UnknownMember,
    ExpectedDate,
    ExpectedTime,
    InvalidInstant,
    Violation(usize),
}

impl<P: std::ops::Deref<Target = ExecutionPlan>> Response<P> {
    /// Signed UTC microseconds from midnight, without wrapping at the day boundary.
    pub fn time(&self, label: usize) -> Result<i64, DateError> {
        let micros = self.micros(label, Temporal::Time)?;
        if micros <= -86_400_000_000 || micros >= 172_800_000_000 {
            return Err(DateError::InvalidInstant);
        }
        Ok(micros)
    }

    fn micros(&self, label: usize, kind: Temporal) -> Result<i64, DateError> {
        use crate::verified::{
            eval::cells::num_of,
            math::rationals::{from_i64, multiply, small_integer, Exact},
        };
        let source = &self.plan.sources.definitions[self.definition];
        if source
            .members
            .get(&label)
            .ok_or(DateError::UnknownMember)?
            .temporal
            != kind
        {
            return Err(if kind == Temporal::Time {
                DateError::ExpectedTime
            } else {
                DateError::ExpectedDate
            });
        }
        let value = match self.outcome(label).expect("BUG: validated declaration") {
            Outcome::Violation(id) => return Err(DateError::Violation(id)),
            Outcome::Val(value) => value,
        };
        let seconds = num_of(&self.heap, value).ok_or(DateError::InvalidInstant)?;
        let Exact::Value(us) = multiply(&seconds, &from_i64(1_000_000)) else {
            return Err(DateError::InvalidInstant);
        };
        small_integer(&us)
            .and_then(|n| i64::try_from(n).ok())
            .ok_or(DateError::InvalidInstant)
    }

    /// Read a date as a fixed-offset UTC instant. A violation ID refers to
    /// this answer's ordered sources. Durations have a distinct surface type.
    pub fn date(&self, label: usize) -> Result<chrono::DateTime<chrono::FixedOffset>, DateError> {
        date_at(self.micros(label, Temporal::Date)?)
    }
}

/// Convert UTC microseconds since the start of year one to a fixed-offset date.
pub fn date_at(micros: i64) -> Result<chrono::DateTime<chrono::FixedOffset>, DateError> {
    use chrono::{NaiveDate, NaiveTime, TimeDelta};
    if !(0..END_OF_DATES as i64).contains(&micros) {
        return Err(DateError::InvalidInstant);
    }
    let epoch = NaiveDate::from_ymd_opt(1, 1, 1)
        .expect("BUG: valid origin")
        .and_time(NaiveTime::MIN);
    Ok((epoch + TimeDelta::microseconds(micros))
        .and_utc()
        .fixed_offset())
}

/// Labels in stated requirements emitted by the source compiler.
/// The payload of a bound is its literal. Options carry the allowed values.
pub mod goal {
    pub const DATE_RANGE: usize = 0;
    pub const WHOLE_MICROSECONDS: usize = 1;
    pub const NO_VERSION_IN_FORCE: usize = 2;
    pub const MINIMUM: usize = 3;
    pub const MAXIMUM: usize = 4;
    pub const OPTIONS: usize = 5;
    pub const LENGTH: usize = 7;
    pub const DUPLICATE_KEY: usize = 8;
    pub const LIST_EMPTY: usize = 9;
    pub const MONTHS_WHOLE: usize = 10;
    pub const LOWER: usize = 11;
    pub const UPPER: usize = 12;
    pub const VETO: usize = 13;
    pub const TIME_RANGE: usize = 14;
    pub const VERSIONS_DO_NOT_COVER: usize = 15;
    pub const NO_ROW: usize = 16;
    pub const ABOVE: usize = 17;
    pub const BELOW: usize = 18;
    pub const LOWER_EXCLUSIVE: usize = 19;
    pub const UPPER_EXCLUSIVE: usize = 20;
    pub const FIRST_MESSAGE: usize = 21;
}
