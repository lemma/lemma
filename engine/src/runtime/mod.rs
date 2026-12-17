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
mod rows;
mod source;
mod storage;
pub(crate) mod value;
pub use value::{RadicalTerm, Requirement, ResultValue, Value, Violation};

/// A private size-one row is mapped to its declaring measure in traces.
pub const BASIS_PREFIX: &str = "#basis:";
use rows::{Replacements, Rows};
pub use source::{
    path_string, segments, Declaration, DefinitionSource, Diagnostic, Identity, Origin, Segment,
    Sources, Span, Temporal, TraceStep, ViolationSource,
};

use crate::verified::eval::{
    context::{Ctx, Prepared},
    heap::Heap,
    outcome::{Explained, Memo, Outcome, Place},
    query::{graph::KeyGraph, machine::MustKeys},
    request::Request,
};
use crate::verified::ir::{annotations::Annotations, program::Program};
use crate::verified::plan::plan;
pub use crate::verified::{eval::request::ReqVal, plan::reports::Limits};
pub use input::{Input, RequestError};

// Core's vector room reserves one eighth of the address space before growth.
const HEAP_ROOM: u64 = (1u64 << (usize::BITS - 3)) / size_of::<eval::heap::Cell>() as u64;
const INITIAL_CELLS: u64 = if HEAP_ROOM < 1 << 40 {
    HEAP_ROOM
} else {
    1 << 40
};

fn fits_wasm(
    program: &Program,
    annotations: &Annotations,
    rows: usize,
    initial: u64,
    cost: u64,
) -> bool {
    crate::verified::plan::query_room_for(program, annotations, rows, initial, cost, true)
        <= 1 << 29
}

fn request_heap(heap: &Heap, paths: usize) -> Heap {
    let mut initial = Heap::new();
    for cell in &heap.cells[1..paths] {
        let eval::heap::Cell::PathPush(before, part) = cell else {
            unreachable!("BUG: request heap holds only paths")
        };
        eval::cells::path_push(&mut initial, *before, *part);
    }
    initial
}

/// The RootExplain bound is checked by division to avoid overflowing the product.
fn root_replay_fits(cells: u64, entries: u64) -> bool {
    const REPLAY_CELLS: u64 = 16 + 4 * crate::verified::plan::bound::LONGEST as u64 + (1 << 29);
    cells <= INITIAL_CELLS && entries <= (INITIAL_CELLS - cells) / REPLAY_CELLS
}

/// A compiled program with source mappings and proposed limits. Use [`Artifact::load`] to admit it.
pub struct Artifact {
    pub program: Program,
    pub sources: Sources,
    pub annotations: Annotations,
    pub limits: Limits,
}

/// Why a compiled artifact could not be admitted or prepared.
pub enum LoadError {
    Platform,
    HostLimits,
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

impl std::fmt::Debug for LoadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Platform => f.write_str("Core requires a 32-bit or 64-bit target"),
            Self::HostLimits => f.write_str("artifact exceeds host limits"),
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
    bases: source::Bases,
    sources: Sources,
    limits: Limits,
}

/// An immutable artifact admitted by Core for the supplied host limits.
/// Extracting the editable artifact consumes the admission.
pub struct Admitted(Artifact);

impl Artifact {
    /// Verify the representation before Core traverses any expression or annotation.
    pub fn checked(self, host: Limits) -> Result<Self, LoadError> {
        self.admit(host).map(Admitted::into_artifact)
    }

    /// Check once and retain ownership until preparation.
    pub fn admit(mut self, host: Limits) -> Result<Admitted, LoadError> {
        if !matches!(usize::BITS, 32 | 64) {
            return Err(LoadError::Platform);
        }
        let limits = self.limits;
        if limits.rows > host.rows || limits.steps > host.steps {
            return Err(LoadError::HostLimits);
        }
        let sizes = representation::validate(&mut self)?;
        self.sources.check(&self.program, &sizes)?;
        plan(&self.program, &self.annotations, &limits).map_err(|reports| {
            LoadError::Rejected(
                reports
                    .into_iter()
                    .map(|r| self.sources.diagnose(&self.program, &sizes, r))
                    .collect(),
            )
        })?;
        if let Some((definition, label)) =
            crate::verified::plan::missing_list_fallback(&self.program, &self.annotations)
        {
            let span = self.sources.definitions[definition].members[&label].occurrences[0].clone();
            return Err(LoadError::MissingListFallback {
                definition,
                label,
                span,
            });
        }
        if usize::BITS == 32 && !fits_wasm(&self.program, &self.annotations, limits.rows, 1, 0) {
            return Err(LoadError::Representation(
                "program exceeds 32-bit vector bounds",
            ));
        }
        Ok(Admitted(self))
    }

    /// Prepare a freshly admitted artifact for repeated requests.
    pub fn load(self, host: Limits) -> Result<ExecutionPlan, LoadError> {
        self.admit(host)?.prepare()
    }
}

impl Admitted {
    pub fn artifact(&self) -> &Artifact {
        &self.0
    }

    pub fn into_artifact(self) -> Artifact {
        self.0
    }

    pub fn prepare(self) -> Result<ExecutionPlan, LoadError> {
        let mut artifact = self.0;
        let limits = artifact.limits;
        Ok(ExecutionPlan {
            rows: Rows::new(&artifact.program, &artifact.sources)?,
            bases: artifact.sources.take_bases(),
            names: artifact
                .sources
                .definitions
                .iter()
                .map(source::Names::from)
                .collect(),
            sources: artifact.sources,
            prepared: Prepared::new(artifact.program, artifact.annotations),
            limits,
        })
    }
}

impl ExecutionPlan {
    #[cfg(feature = "compiler")]
    pub(crate) fn prepared(&self) -> &Prepared {
        &self.prepared
    }

    pub fn limits(&self) -> Limits {
        self.limits
    }

    /// Evaluate only if the caller selected the instant compiled into this plan.
    /// A descendant may change even while the root declaration stays in force.
    pub fn evaluate_at(&self, instant: u64, input: Input) -> Result<Answer<'_>, RequestError> {
        if self.sources.selection != instant {
            return Err(RequestError::Selection);
        }
        self.evaluate(input)
    }

    /// Evaluate root members. The answer computes nested results and dependencies on demand.
    pub fn evaluate(&self, input: Input) -> Result<Answer<'_>, RequestError> {
        Response::evaluate(self, input)
    }

    /// Retain the plan for queries after the caller releases its handle.
    pub fn evaluate_shared(
        self: &std::sync::Arc<Self>,
        input: Input,
    ) -> Result<SharedAnswer, RequestError> {
        Response::evaluate(self.clone(), input)
    }
}

/// A response that borrows its execution plan.
pub type Answer<'a> = Response<&'a ExecutionPlan>;
/// A response that keeps its execution plan alive.
pub type SharedAnswer = Response<std::sync::Arc<ExecutionPlan>>;

impl<P: std::ops::Deref<Target = ExecutionPlan>> Response<P> {
    fn evaluate(plan: P, mut input: Input) -> Result<Self, RequestError> {
        if !plan.bases.is_empty() {
            for (i, value) in input.values.iter().enumerate() {
                if matches!(value, eval::request::ReqVal::Amount(_, fs) if fs.iter().any(|f|plan.bases.contains_key(&(f.measure,f.unit))))
                {
                    return Err(RequestError::InvalidValue(i));
                }
            }
        }
        let replacements = plan.deliver(&mut input)?;
        let (mut heap, request, cost) = input.finish()?;
        let ctx = Ctx::new(&plan.prepared, &request);
        let paths = heap.cells.len();
        if usize::BITS == 32
            && !fits_wasm(
                ctx.program,
                ctx.annotations,
                plan.limits.rows,
                paths as u64,
                cost,
            )
        {
            return Err(RequestError::TooLarge);
        }
        if !eval::intake(ctx, &mut heap, plan.limits.rows) {
            return Err(RequestError::Intake);
        }
        // Every root run interns the root instance and one frame per member.
        let root = &ctx.program.definitions[ctx.program.root];
        let last_root_cell = heap
            .cells
            .len()
            .checked_add(root.members.len())
            .ok_or(RequestError::IndexOverflow)?;
        eval::storage::reserve_index(
            &mut storage::Allocation::Exact,
            &mut heap.cells,
            last_root_cell,
        )?;
        let (memo, roots, total) = if usize::BITS == 32 {
            (
                eval::total(ctx, &mut heap),
                ctx.root_places(&mut heap),
                true,
            )
        } else {
            let (memo, roots) =
                eval::try_eval_with_roots(ctx, &mut heap, storage::Allocation::Growing)?;
            if heap.cells.len() as u64 > INITIAL_CELLS {
                // Restart from the admitted paths before publishing any IDs.
                heap = request_heap(&heap, paths);
                (
                    eval::total(ctx, &mut heap),
                    ctx.root_places(&mut heap),
                    true,
                )
            } else {
                (memo, roots, false)
            }
        };
        Ok(Self {
            plan,
            replacements,
            request,
            paths,
            heap,
            memo,
            total,
            roots,
        })
    }
}

/// All cell IDs and places returned by this answer are local to its heap.
pub struct Response<P> {
    plan: P,
    replacements: Replacements,
    request: Request,
    paths: usize,
    heap: Heap,
    memo: Memo,
    total: bool,
    roots: Vec<Place>,
}

impl<P: std::ops::Deref<Target = ExecutionPlan>> Response<P> {
    pub fn heap(&self) -> &Heap {
        &self.heap
    }

    fn ensure_total(&mut self) {
        if !self.total {
            let ctx = Ctx::new(&self.plan.prepared, &self.request);
            self.memo = eval::total(ctx, &mut self.heap);
            self.total = true;
        }
    }

    fn response_label(&self, definition: usize, label: usize) -> Option<usize> {
        let source = &self.plan.sources.definitions[definition];
        Some(source.members.get(&label)?.response.unwrap_or(label))
    }

    fn root(&self, label: usize) -> Option<Place> {
        let ctx = Ctx::new(&self.plan.prepared, &self.request);
        let label = self.response_label(ctx.program.root, label)?;
        let index = ctx.member_index(ctx.program.root, label)?;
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
    pub fn unit_size(&mut self, path: &[Segment], measure: usize, unit: usize) -> Option<Outcome> {
        use crate::verified::eval::{cells, reads};
        let instance = if path.is_empty() {
            cells::frame_instance(&self.heap, self.roots.first()?.frame)
        } else {
            match self.outcome_at(path)? {
                Outcome::Val(id) => cells::instance_of_value(&self.heap, id)?,
                violation @ Outcome::Violation(_) => return Some(violation),
            }
        };
        let d = cells::instance_definition(&self.heap, instance);
        Ctx::new(&self.plan.prepared, &self.request).size_row(d, measure, unit)?;
        self.ensure_total();
        let ctx = Ctx::new(&self.plan.prepared, &self.request);
        let expr = ctx.size_of_expr(measure, unit);
        let frame = self
            .heap
            .find(crate::verified::eval::heap::Draft::FrameRoot(
                instance, None,
            ))?;
        reads::get(&self.memo, Place { frame, expr })
    }

    /// Follow a result path through members, applied specs and one-based list positions.
    /// A violation stops traversal. Empty, unknown and out-of-range paths return None.
    pub fn outcome_at(&mut self, path: &[Segment]) -> Option<Outcome> {
        self.resolve_outcome(path).map(|(_, result)| result)
    }

    /// Keep the place that produced a nested result. A ready list item
    /// already holds its value and has no expression to replay.
    fn resolve_outcome(&mut self, path: &[Segment]) -> Option<(Option<Place>, Outcome)> {
        use crate::verified::eval::{cells, reads};
        let (first, rest) = path.split_first()?;
        let (Segment::Member(name) | Segment::Application(name)) = first else {
            return None;
        };
        let root = self.plan.prepared.program.root;
        let label = self.plan.public_member(root, name)?;
        let mut origin = Some(self.root(label)?);
        let mut result = self.outcome(label)?;
        for segment in rest {
            let Outcome::Val(value) = result else {
                return Some((origin, result));
            };
            result = match segment {
                Segment::Position(position) => {
                    let index = position.checked_sub(1)?;
                    if index >= cells::list_len(&self.heap, value)? {
                        return None;
                    }
                    self.ensure_total();
                    let thunk = cells::element(&mut self.heap, value, index);
                    let reads::Forced::Got(reads, item) =
                        reads::force(&self.heap, &self.memo, thunk)
                    else {
                        unreachable!("BUG: total contains each list item")
                    };
                    origin = reads.first().copied();
                    item
                }
                Segment::Member(name) | Segment::Application(name) => {
                    let instance = cells::instance_of_value(&self.heap, value)?;
                    let d = cells::instance_definition(&self.heap, instance);
                    let field = self.response_label(d, self.plan.public_member(d, name)?)?;
                    self.ensure_total();
                    let ctx = Ctx::new(&self.plan.prepared, &self.request);
                    let expr = ctx
                        .member_expr(d, field)
                        .expect("BUG: checked member mapping");
                    let place = cells::member_place(&mut self.heap, instance, field, expr);
                    origin = Some(place);
                    reads::get(&self.memo, place)
                        .expect("BUG: total contains every instance member")
                }
            };
        }
        Some((origin, result))
    }

    pub fn explain(&mut self, label: usize) -> Option<Vec<Explained>> {
        let root = self.root(label)?;
        Some(self.explain_place(root))
    }

    // A query budget starts at the end of total. Replaying the same request
    // produces identical place IDs and keeps each traversal's scratch local.
    fn replay_total(&self, ctx: Ctx) -> Heap {
        let mut heap = request_heap(&self.heap, self.paths);
        eval::total(ctx, &mut heap);
        heap
    }

    fn explain_place(&mut self, root: Place) -> Vec<Explained> {
        // RootExplain reserves the step, supplied value and shape costs per
        // entry so that the heap can still start a total run after replay.
        let cells = self.heap.cells.len();
        if !self.total && !root_replay_fits(cells as u64, self.memo.entries.len() as u64) {
            self.ensure_total();
        }
        let ctx = Ctx::new(&self.plan.prepared, &self.request);
        if usize::BITS == 32 {
            return eval::explain(ctx, &mut self.replay_total(ctx), &self.memo, root);
        }
        let reads = eval::explain(ctx, &mut self.heap, &self.memo, root);
        // Keep the original root memo only while its heap is unchanged.
        if !self.total && self.heap.cells.len() != cells {
            self.ensure_total();
        }
        reads
    }

    /// Returns the Needed and Known graphs, in that order.
    pub fn query(&mut self, label: usize) -> Option<(KeyGraph, KeyGraph)> {
        let root = self.root(label)?;
        Some(self.query_place(root))
    }

    /// A ready element reads no additional data.
    pub fn needed_at(&mut self, path: &[Segment]) -> Option<KeyGraph> {
        let (place, _) = self.resolve_outcome(path)?;
        Some(match place {
            Some(target) => self.query_place(target).0,
            None => eval::query::graph::GraphBuilder::new().finish(),
        })
    }

    fn query_place(&mut self, root: Place) -> (KeyGraph, KeyGraph) {
        self.ensure_total();
        let ctx = Ctx::new(&self.plan.prepared, &self.request);
        let mut scratch;
        let heap = if usize::BITS == 32 {
            scratch = self.replay_total(ctx);
            &mut scratch
        } else {
            &mut self.heap
        };
        eval::query(ctx, heap, &self.memo, root, self.plan.limits.rows)
    }

    /// Compute the required keys for a root label. An unknown label returns `None`.
    pub fn must(&mut self, label: usize) -> Option<MustKeys> {
        let root = self.root(label)?;
        self.ensure_total();
        let ctx = Ctx::new(&self.plan.prepared, &self.request);
        if usize::BITS == 32 {
            let mut heap = self.replay_total(ctx);
            let mut result = eval::must(ctx, &mut heap, &self.memo, root, self.plan.limits.rows);
            // Only the returned key paths escape the accepting world.
            if let MustKeys::Keys(keys) = &mut result {
                for key in keys {
                    let path = eval::cells::path_segments(&heap, *key);
                    *key = eval::cells::path_of_prefix(&mut self.heap, &path, path.len());
                }
            }
            return Some(result);
        }
        Some(eval::must(
            ctx,
            &mut self.heap,
            &self.memo,
            root,
            self.plan.limits.rows,
        ))
    }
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
        let ctx = Ctx::new(&self.plan.prepared, &self.request);
        let source = &self.plan.sources.definitions[ctx.program.root];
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
    pub const DECIMALS: usize = 6;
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
    pub const FIRST_MESSAGE: usize = 17;
}
