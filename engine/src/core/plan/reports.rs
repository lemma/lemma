//! What `plan` reports of a rejected program (`engine/verification/lean/Specification/Ir/Reports.lean`): every reason of every
//! kind of premise that fails at a spot.

use crate::eval::storage::{append, reserve, reserve_index, Stop, Storage};
use crate::eval::table::KeyTable;
use crate::ir::program::Program;
use crate::ir::syntax::Ty;
use crate::plan::measures::{Wide, WideDim};
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;
use crate::plan::ranking::{copy_ops, Item};
use crate::plan::ranking_reasons::{Found, Walked};
use crate::plan::scope::{direct_scope, try_scope};
use crate::plan::scope_reasons::AnnPos;
use crate::plan::typing::Scope;
use crate::plan::typing_reasons::Pending;

/// Why a program is rejected: a kind of premise (`Rejection`).
#[derive(Clone, Copy)]
pub enum Rejection {
    Scope,
    Ranking,
    Typing,
}

/// Where a premise is checked (`Spot`): the program, a measure, a definition, the expression of
/// a member (definition, label), or the size of a unit (definition, measure, unit).
#[derive(Clone, Copy)]
pub enum Spot {
    Program,
    Measure(usize),
    Definition(usize),
    Member(usize, usize),
    Size(usize, usize, usize),
}

/// Why a premise of a rejection fails (`Reason`), constructor for constructor. A path lists the
/// indices of the parts from the root expression to the sub-expression.
pub enum Reason {
    Cycle,
    DuplicateName,
    AnnotationShape(Vec<usize>),
    UnresolvedName(Vec<usize>),
    UnknownDefinition(Vec<usize>),
    DuplicateArgument(Vec<usize>),
    ArgumentNotGiven(Vec<usize>),
    ApplicationOpen(Vec<usize>),
    Rank(Vec<usize>),
    UnitRank,
    RootOutOfRange,
    DuplicateMemberLabel,
    DuplicateTableMeasure,
    TableMeasureOutOfRange(usize),
    DuplicateUnitName(usize),
    DuplicateKeyLabel,
    KeyMemberMissing,
    KeyNotPart,
    FactorOutOfRange,
    FactorExponentZero,
    MeasureCycle,
    DimensionEmpty,
    DimensionTooLarge,
    OwnNotLinked,
    DeclaredTypeNotWellFormed,
    RowMemberType,
    RowArguments,
    RowFallbackNotEmpty,
    NoType(Vec<usize>),
    DeclaredTypeMismatch,
    GivenNotWhole,
    GivenLabelMismatch,
    InstanceNotBound,
    RequestMakesInstance,
    AboutMissing,
    GivenAboutOther,
    SizeNoType(Vec<usize>),
    SizeTypeMismatch,
    SizeNotPositive,
    SizeReadsGiven,
    SizeNotFactorForm,
}

/// A rejection (`Report`): where it is, the kind of premise, the cause, and whether it is
/// secondary.
pub struct Report {
    pub spot: Spot,
    pub rejection: Rejection,
    pub reason: Reason,
    pub secondary: bool,
}

/// A measure walk can run during type inference without producing a report.
pub(crate) trait MeasureBuffer: TableBuffer<u32> {
    fn term(&mut self, values: WideDim, value: (usize, Wide)) -> Result<WideDim, Stop>;
    fn word(&mut self, values: Vec<usize>, value: usize) -> Result<Vec<usize>, Stop>;
}

impl MeasureBuffer for Direct {
    fn term(&mut self, mut values: WideDim, value: (usize, Wide)) -> Result<WideDim, Stop> {
        values.push(value);
        Ok(values)
    }

    fn word(&mut self, mut values: Vec<usize>, value: usize) -> Result<Vec<usize>, Stop> {
        values.push(value);
        Ok(values)
    }
}

impl<M: Storage> MeasureBuffer for M {
    fn term(&mut self, mut values: WideDim, value: (usize, Wide)) -> Result<WideDim, Stop> {
        append(self, &mut values, value)?;
        Ok(values)
    }

    fn word(&mut self, mut values: Vec<usize>, value: usize) -> Result<Vec<usize>, Stop> {
        append(self, &mut values, value)?;
        Ok(values)
    }
}

/// Write diagnostics in discovery order. A reason owns its path only once
/// the caller has ruled out a duplicate.
pub(super) trait ReportBuffer:
    MeasureBuffer + TableBuffer<WideDim> + TableBuffer<(usize, i64)>
{
    fn infer(
        &mut self,
        members: &KeyTable,
        program: &Program,
        scope: &Scope,
        head: Option<&Ty>,
        expr: usize,
    ) -> Result<Option<Ty>, Stop>;
    fn child_path(&mut self, parent: &[usize], index: usize) -> Result<Vec<usize>, Stop>;
    fn words(&mut self, count: usize) -> Result<Vec<usize>, Stop>;
    fn resolution(
        &mut self,
        queue: Vec<(usize, Scope)>,
        value: (usize, Scope),
    ) -> Result<Vec<(usize, Scope)>, Stop>;
    fn position(&mut self, queue: &mut Vec<AnnPos>, value: AnnPos) -> Result<(), Stop>;
    fn pending(&mut self, queue: &mut Vec<Pending>, value: Pending) -> Result<(), Stop>;
    fn binder(&mut self, binders: &mut Vec<Ty>, value: Ty) -> Result<(), Stop>;
    fn child_scope(&mut self, parent: &Scope, head: Option<Ty>) -> Result<Scope, Stop>;
    fn rank_ops(
        &mut self,
        ops: &[(usize, usize)],
        operand: Option<(usize, usize)>,
    ) -> Result<Vec<(usize, usize)>, Stop>;
    fn rank_item(&mut self, queue: Vec<Item>, value: Item) -> Result<Vec<Item>, Stop>;
    fn rank_position(&mut self, queue: &mut Vec<Walked>, value: Walked) -> Result<(), Stop>;
    fn rank_failure(&mut self, queue: &mut Vec<Found>, value: Found) -> Result<(), Stop>;
    fn failure(
        &mut self,
        queue: &mut Vec<(Vec<usize>, bool)>,
        value: (Vec<usize>, bool),
    ) -> Result<(), Stop>;
    fn path(&mut self, source: &[usize]) -> Result<Vec<usize>, Stop>;
    fn report(&mut self, out: &mut Vec<Report>, value: Report) -> Result<(), Stop>;
}

impl ReportBuffer for Direct {
    fn infer(
        &mut self,
        members: &KeyTable,
        program: &Program,
        scope: &Scope,
        head: Option<&Ty>,
        expr: usize,
    ) -> Result<Option<Ty>, Stop> {
        Ok(crate::plan::typing::least_in(
            Some(members),
            program,
            scope,
            head,
            expr,
        ))
    }

    fn child_path(&mut self, parent: &[usize], index: usize) -> Result<Vec<usize>, Stop> {
        let mut path = parent.to_vec();
        path.push(index);
        Ok(path)
    }

    fn words(&mut self, count: usize) -> Result<Vec<usize>, Stop> {
        self.fresh(count)
    }
    fn resolution(
        &mut self,
        mut queue: Vec<(usize, Scope)>,
        value: (usize, Scope),
    ) -> Result<Vec<(usize, Scope)>, Stop> {
        queue.push(value);
        Ok(queue)
    }

    fn position(&mut self, queue: &mut Vec<AnnPos>, value: AnnPos) -> Result<(), Stop> {
        queue.push(value);
        Ok(())
    }

    fn pending(&mut self, queue: &mut Vec<Pending>, value: Pending) -> Result<(), Stop> {
        queue.push(value);
        Ok(())
    }

    fn binder(&mut self, binders: &mut Vec<Ty>, value: Ty) -> Result<(), Stop> {
        binders.push(value);
        Ok(())
    }

    fn child_scope(&mut self, parent: &Scope, head: Option<Ty>) -> Result<Scope, Stop> {
        Ok(direct_scope(parent, head))
    }
    fn rank_ops(
        &mut self,
        ops: &[(usize, usize)],
        operand: Option<(usize, usize)>,
    ) -> Result<Vec<(usize, usize)>, Stop> {
        Ok(copy_ops(Vec::new(), ops, operand))
    }

    fn rank_item(&mut self, mut queue: Vec<Item>, value: Item) -> Result<Vec<Item>, Stop> {
        queue.push(value);
        Ok(queue)
    }
    fn rank_position(&mut self, queue: &mut Vec<Walked>, value: Walked) -> Result<(), Stop> {
        queue.push(value);
        Ok(())
    }
    fn rank_failure(&mut self, queue: &mut Vec<Found>, value: Found) -> Result<(), Stop> {
        queue.push(value);
        Ok(())
    }

    fn failure(
        &mut self,
        queue: &mut Vec<(Vec<usize>, bool)>,
        value: (Vec<usize>, bool),
    ) -> Result<(), Stop> {
        queue.push(value);
        Ok(())
    }

    fn path(&mut self, source: &[usize]) -> Result<Vec<usize>, Stop> {
        Ok(source.to_vec())
    }

    fn report(&mut self, out: &mut Vec<Report>, value: Report) -> Result<(), Stop> {
        out.push(value);
        Ok(())
    }
}

impl<M: Storage> ReportBuffer for M {
    fn infer(
        &mut self,
        members: &KeyTable,
        program: &Program,
        scope: &Scope,
        head: Option<&Ty>,
        expr: usize,
    ) -> Result<Option<Ty>, Stop> {
        crate::plan::typing::infer(members, program, scope, head, expr, self)
    }

    fn child_path(&mut self, parent: &[usize], index: usize) -> Result<Vec<usize>, Stop> {
        let mut path = Vec::new();
        reserve_index(self, &mut path, parent.len())?;
        path.extend_from_slice(parent);
        path.push(index);
        Ok(path)
    }

    fn words(&mut self, count: usize) -> Result<Vec<usize>, Stop> {
        self.fresh(count)
    }
    fn resolution(
        &mut self,
        mut queue: Vec<(usize, Scope)>,
        value: (usize, Scope),
    ) -> Result<Vec<(usize, Scope)>, Stop> {
        append(self, &mut queue, value)?;
        Ok(queue)
    }

    fn position(&mut self, queue: &mut Vec<AnnPos>, value: AnnPos) -> Result<(), Stop> {
        append(self, queue, value)?;
        Ok(())
    }

    fn pending(&mut self, queue: &mut Vec<Pending>, value: Pending) -> Result<(), Stop> {
        append(self, queue, value)?;
        Ok(())
    }

    fn binder(&mut self, binders: &mut Vec<Ty>, value: Ty) -> Result<(), Stop> {
        append(self, binders, value)?;
        Ok(())
    }

    fn child_scope(&mut self, parent: &Scope, head: Option<Ty>) -> Result<Scope, Stop> {
        try_scope(parent, head, self)
    }
    fn rank_ops(
        &mut self,
        ops: &[(usize, usize)],
        operand: Option<(usize, usize)>,
    ) -> Result<Vec<(usize, usize)>, Stop> {
        let mut copy = Vec::new();
        if operand.is_some() {
            reserve_index(self, &mut copy, ops.len())?;
        } else if !ops.is_empty() {
            reserve(self, &mut copy, ops.len())?;
        }
        Ok(copy_ops(copy, ops, operand))
    }

    fn rank_item(&mut self, mut queue: Vec<Item>, value: Item) -> Result<Vec<Item>, Stop> {
        append(self, &mut queue, value)?;
        Ok(queue)
    }
    fn rank_position(&mut self, queue: &mut Vec<Walked>, value: Walked) -> Result<(), Stop> {
        append(self, queue, value)?;
        Ok(())
    }
    fn rank_failure(&mut self, queue: &mut Vec<Found>, value: Found) -> Result<(), Stop> {
        append(self, queue, value)?;
        Ok(())
    }

    fn failure(
        &mut self,
        queue: &mut Vec<(Vec<usize>, bool)>,
        value: (Vec<usize>, bool),
    ) -> Result<(), Stop> {
        append(self, queue, value)?;
        Ok(())
    }

    fn path(&mut self, source: &[usize]) -> Result<Vec<usize>, Stop> {
        let mut path = Vec::new();
        reserve(self, &mut path, source.len())?;
        path.extend_from_slice(source);
        Ok(path)
    }

    fn report(&mut self, out: &mut Vec<Report>, value: Report) -> Result<(), Stop> {
        append(self, out, value)?;
        Ok(())
    }
}
