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
mod unit_paths;
pub(crate) mod value;
pub use value::{RangeEndpoints, Requirement, ResultValue, Value, Violation};

/// A private size-one row is mapped to its declaring measure in traces.
pub const BASIS_PREFIX: &str = "#basis:";
use rows::{Replacements, Rows};
pub use source::{
    path_string, segments, Declaration, DefinitionSource, Diagnostic, Identity, Origin, Segment,
    Sources, Span, Temporal, Trace, TraceInstance, TraceStep, ViolationSource,
};

pub use crate::verified::eval::request::ReqVal;
use crate::verified::eval::{
    context::{Ctx, Prepared},
    heap::Heap,
    outcome::{Explained, Memo, Outcome, Place},
    query::{graph::KeyGraph, machine::RequiredKeys},
    request::Request,
};
use crate::verified::ir::{annotations::Annotations, program::Program};
use crate::verified::plan::{try_missing_list_fallback, try_plan};
pub use input::{Input, RequestError};

/// A row definition whose applications select the allowed imports of a spec list.
pub(crate) const VARIANT_PREFIX: &str = "#variants.";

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
                write!(f, "Core rejected program with {} reports", reports.len())?;
                for diagnostic in reports {
                    let span = &diagnostic.span;
                    write!(f, "\n{}:{}..{}", span.file, span.start, span.end)?;
                }
                Ok(())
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

    /// Compiler answers request public members when indexed. Intake and
    /// temporal selection still finish before the caller receives the answer.
    #[cfg(feature = "compiler")]
    pub(crate) fn deferred_at(
        self: &std::sync::Arc<Self>,
        instant: u64,
        input: Input,
    ) -> Result<SharedAnswer, RequestError> {
        Response::start(
            self.clone(),
            instant,
            input,
            true,
            &mut storage::Allocation::Growing,
        )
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

impl ExecutionPlan {
    /// The first row in a path of a request whose list has no such row there.
    fn missing_row(
        &self,
        heap: &eval::heap::Heap,
        request: &eval::request::Request,
    ) -> Option<String> {
        use eval::{cells::path_step, heap::Seg, request::ReqVal};
        request.entries.iter().find_map(|&(key, _)| {
            let mut path = key;
            let mut missing = None;
            while let Some((list, step)) = path_step(heap, path) {
                if let Seg::Position(position) = step {
                    let rows = request
                        .first_entry(list)
                        .map(|i| &request.values[request.entries[i].1]);
                    if !matches!(rows, Some(&ReqVal::Rows(count)) if position <= count) {
                        missing = Some(path);
                    }
                }
                path = list;
            }
            let mut steps = Vec::new();
            let mut path = missing?;
            while let Some((above, step)) = path_step(heap, path) {
                steps.push(step);
                path = above;
            }
            steps.reverse();
            let names = self
                .caller_path(&steps)?
                .into_iter()
                .map(|part| match part {
                    Segment::Application(name) | Segment::Member(name) => name,
                    Segment::Position(position) => position.to_string(),
                });
            Some(names.collect::<Vec<_>>().join("."))
        })
    }
}

impl<P: std::ops::Deref<Target = ExecutionPlan>> Response<P> {
    fn evaluate(plan: P, instant: u64, input: Input) -> Result<Self, RequestError> {
        Self::evaluate_on(plan, instant, input, &mut storage::Allocation::Growing)
    }

    fn evaluate_on(
        plan: P,
        instant: u64,
        input: Input,
        host: &mut impl eval::storage::Storage,
    ) -> Result<Self, RequestError> {
        Self::start(plan, instant, input, false, host)
    }

    fn start(
        plan: P,
        instant: u64,
        mut input: Input,
        deferred: bool,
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
            return Err(plan
                .missing_row(&heap, ctx.request)
                .map_or(RequestError::Intake, RequestError::MissingRow));
        }
        let mut definition = ctx.program.root;
        let mut deferred_instance = None;
        let (memo, mut roots) = if deferred && plan.rows.family.is_none() {
            eval::run_room(ctx)?;
            eval::storage::room(heap.cells.len())?;
            deferred_instance = Some(heap.try_root(definition, host)?);
            (Memo::try_with_capacity(0, host)?, Vec::new())
        } else {
            // A temporal wrapper selects the instance before any public read.
            eval::try_eval_with_roots(ctx, &mut heap, &mut *host)?
        };
        if let Some(label) = plan.rows.family {
            use eval::{cells, reads};
            let root = roots[ctx
                .member_index(definition, label)
                .expect("BUG: admitted family")];
            let Some(Outcome::Val(value)) = reads::get(&memo, root) else {
                unreachable!("BUG: covered family selection")
            };
            let instance =
                cells::instance_of_value(&heap, value).expect("BUG: selected application");
            definition = cells::instance_definition(&heap, instance);
            roots.clear();
            deferred_instance = Some(instance);
        }
        let mut answer = Self {
            definition,
            deferred_instance,
            plan,
            instant,
            replacements,
            request,
            heap,
            memo,
            total: false,
            unit_paths: unit_paths::UnitPaths::Unchecked,
            roots,
        };
        if !deferred {
            answer.read_all_on(host)?;
        }
        Ok(answer)
    }

    /// Use one stack and traversal for the full selected definition. The
    /// checked root loop skips any places already evaluated individually.
    fn read_all_on(&mut self, host: &mut impl eval::storage::Storage) -> Result<(), RequestError> {
        let Some(instance) = self.deferred_instance else {
            return Ok(());
        };
        let ctx = Ctx::new(&self.plan.prepared, &self.request);
        let members = &ctx.program.definitions[self.definition].members;
        eval::machine::try_family_places(&mut self.heap, instance, members, &mut self.roots, host)?;
        eval::machine::run_roots(
            ctx,
            &mut self.heap,
            &mut self.memo,
            &self.roots,
            &mut eval::stacks::CheckedStack {
                stack: eval::stacks::PlaceStack::new(),
                host,
            },
        )?;
        self.deferred_instance = None;
        Ok(())
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn read_all(&mut self) -> Result<(), RequestError> {
        self.read_all_on(&mut storage::Allocation::Growing)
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
    unit_paths: unit_paths::UnitPaths,
    roots: Vec<Place>,
    // Compiler-only demand mode interns member frames individually. Fully
    // evaluated runtime answers keep their ordered vector for direct lookup.
    deferred_instance: Option<usize>,
}

impl<P: std::ops::Deref<Target = ExecutionPlan>> Response<P> {
    pub fn heap(&self) -> &Heap {
        &self.heap
    }

    fn ensure_total(&mut self) -> Result<(), RequestError> {
        self.ensure_total_on(&mut storage::Allocation::Growing)
    }

    fn ensure_total_on(
        &mut self,
        host: &mut impl eval::storage::Storage,
    ) -> Result<(), RequestError> {
        if !self.total {
            let ctx = Ctx::new(&self.plan.prepared, &self.request);
            self.memo = eval::try_total(ctx, &mut self.heap, host)?;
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
        if let Some(instance) = self.deferred_instance {
            let frame = self
                .heap
                .find(eval::heap::Draft::FrameRoot(instance, Some(label)))?;
            return Some(Place {
                frame,
                expr: ctx.member_expr(self.definition, label)?,
            });
        }
        let index = ctx.member_index(self.definition, label)?;
        Some(self.roots[index])
    }

    /// The place of a public root member that was read.
    #[cfg(feature = "compiler")]
    pub(crate) fn root_place(&self, label: usize) -> Option<Place> {
        self.root(label)
    }

    /// The place that gives the result at a caller path. A ready list item has none.
    #[cfg(feature = "compiler")]
    pub(crate) fn place_at(&mut self, path: &[Segment]) -> Result<Option<Place>, RequestError> {
        Ok(self.resolve_outcome(path)?.and_then(|(place, _)| place))
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn read_member(&mut self, label: usize) -> Result<Option<Outcome>, RequestError> {
        self.read_on(label, &mut storage::Allocation::Growing)
    }

    fn read_on(
        &mut self,
        label: usize,
        host: &mut impl eval::storage::Storage,
    ) -> Result<Option<Outcome>, RequestError> {
        let Some(instance) = self.deferred_instance else {
            return Ok(self.outcome(label));
        };
        let Some(field) = self.response_label(self.definition, label) else {
            return Ok(None);
        };
        let ctx = Ctx::new(&self.plan.prepared, &self.request);
        let expr = ctx
            .member_expr(self.definition, field)
            .expect("BUG: checked member mapping");
        let frame = self.heap.try_frame(instance, Some(field), host)?;
        self.read_place(Place { frame, expr }, host).map(Some)
    }

    fn read_place(
        &mut self,
        place: Place,
        host: &mut impl eval::storage::Storage,
    ) -> Result<Outcome, RequestError> {
        if let Some(result) = eval::reads::get(&self.memo, place) {
            return Ok(result);
        }
        let ctx = Ctx::new(&self.plan.prepared, &self.request);
        eval::machine::run_roots(
            ctx,
            &mut self.heap,
            &mut self.memo,
            &[place],
            &mut eval::stacks::CheckedStack {
                stack: eval::stacks::PlaceStack::new(),
                host,
            },
        )?;
        Ok(eval::reads::get(&self.memo, place).expect("BUG: evaluated place has an outcome"))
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
            if let Some(instance) = self.deferred_instance {
                instance
            } else if let Some(first) = self.roots.first() {
                cells::frame_instance(&self.heap, first.frame)
            } else {
                return Ok(None);
            }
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
        self.resolve_on(path, &mut storage::Allocation::Growing)
    }

    fn resolve_on(
        &mut self,
        path: &[Segment],
        host: &mut impl eval::storage::Storage,
    ) -> Result<Option<Resolved>, RequestError> {
        let Some((first, rest)) = path.split_first() else {
            return Ok(None);
        };
        let Some(mut at) = self.resolve_root(first, host)? else {
            return Ok(None);
        };
        for segment in rest {
            let Outcome::Val(value) = at.1 else {
                return Ok(Some(at));
            };
            let Some(child) = self.child(value, segment) else {
                return Ok(None);
            };
            if self.deferred_instance.is_none() {
                self.ensure_total_on(host)?;
            }
            at = self.resolve_child(child, host)?;
        }
        Ok(Some(at))
    }

    /// The instance at a caller path below another instance, if there is one.
    #[cfg(feature = "compiler")]
    pub(crate) fn instance_below(
        &mut self,
        mut instance: usize,
        path: &[Segment],
    ) -> Result<Option<usize>, RequestError> {
        use crate::verified::eval::cells::instance_of_value;
        let host = &mut storage::Allocation::Growing;
        if self.deferred_instance.is_none() {
            self.ensure_total_on(host)?;
        }
        let mut value = None;
        for segment in path {
            let child = match (value, segment) {
                (Some(value), segment) => self.child(value, segment),
                (None, Segment::Member(name) | Segment::Application(name)) => {
                    self.member(instance, name)
                }
                (None, Segment::Position(_)) => None,
            };
            let Some(child) = child else {
                return Ok(None);
            };
            let Outcome::Val(found) = self.resolve_child(child, host)?.1 else {
                return Ok(None);
            };
            value = Some(found);
        }
        if let Some(value) = value {
            let Some(found) = instance_of_value(&self.heap, value) else {
                return Ok(None);
            };
            instance = found;
        }
        Ok(Some(instance))
    }

    fn resolve_root(
        &mut self,
        segment: &Segment,
        host: &mut impl eval::storage::Storage,
    ) -> Result<Option<Resolved>, RequestError> {
        let (Segment::Member(name) | Segment::Application(name)) = segment else {
            return Ok(None);
        };
        let Some(label) = self.plan.public_member(self.definition, name) else {
            return Ok(None);
        };
        Ok(self.read_on(label, host)?.map(|result| {
            let root = self.root(label).expect("BUG: evaluated root has a place");
            (Some(root), result)
        }))
    }

    /// The part of a value that a segment names, if the value has it.
    fn child(&self, value: usize, segment: &Segment) -> Option<Child> {
        use crate::verified::eval::cells;
        match segment {
            Segment::Position(position) => {
                let index = position.checked_sub(1)?;
                (index < cells::list_len(&self.heap, value)?).then_some(Child::Item(value, index))
            }
            Segment::Member(name) | Segment::Application(name) => {
                self.member(cells::instance_of_value(&self.heap, value)?, name)
            }
        }
    }

    fn member(&self, instance: usize, name: &str) -> Option<Child> {
        let d = crate::verified::eval::cells::instance_definition(&self.heap, instance);
        let field = self.response_label(d, self.plan.public_member(d, name)?)?;
        Some(Child::Field(instance, field))
    }

    /// Resolve a nested result from the total memo or demand it individually.
    fn resolve_child(
        &mut self,
        child: Child,
        host: &mut impl eval::storage::Storage,
    ) -> Result<Resolved, RequestError> {
        use crate::verified::eval::{cells, heap::Draft, reads};
        let place = match child {
            Child::Item(value, index) => {
                let thunk = cells::try_element(&mut self.heap, value, index, host)?;
                match reads::thunk_read(&self.heap, thunk) {
                    Ok(id) => return Ok((None, Outcome::Val(id))),
                    Err(place) => place,
                }
            }
            Child::Field(instance, field) => {
                let d = cells::instance_definition(&self.heap, instance);
                let expr = Ctx::new(&self.plan.prepared, &self.request)
                    .member_expr(d, field)
                    .expect("BUG: checked member mapping");
                let frame = if self.deferred_instance.is_some() {
                    self.heap.try_frame(instance, Some(field), host)?
                } else {
                    self.heap
                        .find(Draft::FrameRoot(instance, Some(field)))
                        .expect("BUG: total contains every member frame")
                };
                Place { frame, expr }
            }
        };
        let outcome = if self.deferred_instance.is_some() {
            self.read_place(place, host)?
        } else {
            reads::get(&self.memo, place).expect("BUG: total contains each child place")
        };
        Ok((Some(place), outcome))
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

    /// Returns the open and the known graph, in that order.
    pub fn query(&mut self, label: usize) -> Result<Option<(KeyGraph, KeyGraph)>, RequestError> {
        match self.root(label) {
            Some(root) => Ok(Some(self.query_place(root)?)),
            None => Ok(None),
        }
    }

    /// The open and the known graph of a result below a root. A ready element reads no data.
    pub fn query_at(
        &mut self,
        path: &[Segment],
    ) -> Result<Option<(KeyGraph, KeyGraph)>, RequestError> {
        let empty = || eval::query::graph::GraphBuilder::new().finish();
        Ok(match self.resolve_outcome(path)? {
            Some((Some(target), _)) => Some(self.query_place(target)?),
            Some((None, _)) => Some((empty(), empty())),
            None => None,
        })
    }

    fn query_place(&mut self, root: Place) -> Result<(KeyGraph, KeyGraph), RequestError> {
        self.query_place_on(root, &mut storage::Allocation::Growing)
    }

    fn query_place_on(
        &mut self,
        root: Place,
        host: &mut impl eval::storage::Storage,
    ) -> Result<(KeyGraph, KeyGraph), RequestError> {
        if let Some(graphs) = self.shared_query(root, host)? {
            return Ok(graphs);
        }
        self.ensure_total_on(host)?;
        let ctx = Ctx::new(&self.plan.prepared, &self.request);
        Ok(eval::query::try_query(
            ctx,
            &mut self.heap,
            &self.memo,
            root,
            host,
        )?)
    }

    /// Compute the required keys for a root label. An unknown label gives None.
    pub fn required(&mut self, label: usize) -> Result<Option<RequiredKeys>, RequestError> {
        self.required_on(label, &mut storage::Allocation::Growing)
    }

    fn required_on(
        &mut self,
        label: usize,
        host: &mut impl eval::storage::Storage,
    ) -> Result<Option<RequiredKeys>, RequestError> {
        match self.root(label) {
            Some(root) => Ok(Some(self.required_place_on(root, host)?)),
            None => Ok(None),
        }
    }

    /// The required keys of a result below a root. A ready element requires no data.
    pub fn required_at(&mut self, path: &[Segment]) -> Result<Option<RequiredKeys>, RequestError> {
        Ok(match self.resolve_outcome(path)? {
            Some((Some(target), _)) => {
                Some(self.required_place_on(target, &mut storage::Allocation::Growing)?)
            }
            Some((None, _)) => Some(RequiredKeys::Keys(Vec::new())),
            None => None,
        })
    }

    fn required_place_on(
        &mut self,
        root: Place,
        host: &mut impl eval::storage::Storage,
    ) -> Result<RequiredKeys, RequestError> {
        // Required keys concern every accepting request, independent of
        // which supplied lists an amount in this request consults.
        if let Some(keys) = self.shared_units(root, host, |ctx, heap, memo, _, host| {
            eval::query::try_required(ctx, heap, memo, root, host)
        })? {
            return Ok(keys);
        }
        self.ensure_total_on(host)?;
        let ctx = Ctx::new(&self.plan.prepared, &self.request);
        Ok(eval::query::try_required(
            ctx,
            &mut self.heap,
            &self.memo,
            root,
            host,
        )?)
    }
}

/// A result with the place that produced it, when it has one.
type Resolved = (Option<Place>, Outcome);

/// A part of a value: an item of a list by index, or a member of an instance.
enum Child {
    Item(usize, usize),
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
        use crate::verified::eval::heap::Cell;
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
        match self.heap.cells[value] {
            Cell::Num(seconds) | Cell::Amount(seconds, _) => exact_micros(seconds),
            _ => Err(DateError::InvalidInstant),
        }
    }

    /// Read a date as a fixed-offset UTC instant. A violation ID refers to
    /// this answer's ordered sources. Durations have a distinct surface type.
    pub fn date(&self, label: usize) -> Result<UtcInstant, DateError> {
        date_at(self.micros(label, Temporal::Date)?)
    }
}

/// In lowest terms an integral count of microseconds requires a denominator
/// dividing one million. A count fitting i64 also bounds the numerator, so
/// both components fit in the compact representation.
fn exact_micros(seconds: eval::heap::Number) -> Result<i64, DateError> {
    let eval::heap::Number::Small(value) = seconds else {
        return Err(DateError::InvalidInstant);
    };
    if 1_000_000 % value.denominator != 0 {
        return Err(DateError::InvalidInstant);
    }
    value
        .numerator
        .checked_mul(1_000_000 / value.denominator)
        .and_then(|n| i64::try_from(n).ok())
        .ok_or(DateError::InvalidInstant)
}

pub(crate) const ORIGIN: jiff::civil::DateTime = jiff::civil::datetime(1, 1, 1, 0, 0, 0, 0);

/// A UTC instant covering every Lemma date, including the last day of year 9999.
/// Jiff timestamps reserve room for timezone shifts at both ends of their range.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct UtcInstant(jiff::civil::DateTime);

impl UtcInstant {
    pub fn datetime(self) -> jiff::civil::DateTime {
        self.0
    }

    pub fn to_rfc3339(self) -> String {
        format!("{}+00:00", self.0)
    }
}

impl std::fmt::Display for UtcInstant {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let nanos = self.0.subsec_nanosecond();
        let digits = if nanos == 0 { 0 } else if nanos % 1_000_000 == 0 { 3 } else { 6 };
        write!(f, "{:.digits$}Z", self.0)
    }
}

impl serde::Serialize for UtcInstant {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

/// Convert UTC microseconds since the start of year one to a UTC date.
pub fn date_at(micros: i64) -> Result<UtcInstant, DateError> {
    if !(0..END_OF_DATES as i64).contains(&micros) {
        return Err(DateError::InvalidInstant);
    }
    Ok(UtcInstant(ORIGIN.checked_add(jiff::SignedDuration::from_micros(micros))
        .expect("BUG: admitted microseconds fit the civil date range")))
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
