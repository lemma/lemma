//! Planned evaluation schedule: the program planning emits for evaluation to run.
//!
//! A rule's [`Segment`] lists its cells in evaluation order as emission points, each
//! in a [`Region`]. A region is live when its parent is and its [`Guard`] holds on
//! values already computed: a decision (an `unless` condition, a dispatch scrutinee,
//! an operand that vetoed) always precedes the region it guards. A point runs when its
//! region is live and its cell is not filled yet, after its operands.
//!
//! Cells are hash-consed, so one cell can be demanded in several regions (`x > 5` in a
//! condition and in a body that condition guards). Each demand is a point, in
//! first-demand order; a point is dropped only when an earlier point of the same cell
//! sits in its own region or an enclosing one, since that point always runs first.
//!
//! The order is the walker's first-demand depth-first order ([`crate::evaluation::tree`]):
//! an `unless` chain scans from the last arm, and its body follows its condition;
//! `and` / `or`, folds, and binary operators read left to right; a dispatch reads its
//! scrutinee before its region; a list command reads its list before its arguments.
//!
//! A per-row list command (`sum`, `where`, ...) is a loop: its first argument's points
//! run once per row of its list. A read of a row written in this plan (a member read,
//! or a row field inside a loop) also runs, before it reads, the targets of that row's
//! deferred bindings this context owns and the read touches: each in a region that
//! holds when the read lands on that row. Row reads in other contexts, pins, key scans
//! and post-evaluation work are not part of the segment yet.

use crate::planning::execution_plan::{ExecutionPlan, RuleIndex, TargetForce};
use crate::planning::normalize::{LeafKind, NormalFormId, NormalFormKind, NormalFormListOp};
use crate::planning::semantics::{DataDefinition, ReferenceEnd, RowBinding, RowInstance};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

/// Index of a [`Region`] in its [`Segment`]. Region 0 is the rule's entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct RegionId(u32);

impl RegionId {
    pub(crate) const ENTRY: RegionId = RegionId(0);

    pub(crate) fn index(self) -> usize {
        self.0 as usize
    }
}

/// When a region is live, given that its parent is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Guard {
    /// The rule is evaluated.
    Entry,
    /// `condition` holds (an `unless` arm is taken).
    Taken(NormalFormId),
    /// `condition` is false (the scan goes on to the next arm).
    NotTaken(NormalFormId),
    /// `operand` is not a definitive veto, or the run explains.
    NotDefinitiveVeto(NormalFormId),
    /// `operand` is a value.
    Value(NormalFormId),
    /// The n-ary `fold` is not settled by a definitive veto after its first `operands`
    /// operands, or the run explains.
    FoldOpen { fold: NormalFormId, operands: usize },
    /// The `logical` cell is not decided by an absorbing operand among its first
    /// `operands` operands.
    LogicalOpen {
        logical: NormalFormId,
        operands: usize,
    },
    /// The `dispatch` cell's scrutinee falls in region `index`.
    Dispatch {
        dispatch: NormalFormId,
        index: usize,
    },
    /// The list command `command`'s list and its first `operands` arguments are values.
    ArgumentsOpen {
        command: NormalFormId,
        operands: usize,
    },
    /// The run explains: work only an explanation narrates (a cell's pre-image).
    Explain,
    /// The member read `base` yields row `row` of the segment's [`Segment::rows`], owned
    /// by this context.
    ReadsRow { base: NormalFormId, row: u32 },
    /// The current row of loop `in_loop` is row `row` of the segment's [`Segment::rows`].
    OwnRow { in_loop: u32, row: u32 },
}

/// A span of the program guarded by a live bit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Region {
    pub(crate) parent: Option<RegionId>,
    pub(crate) guard: Guard,
}

/// What a [`Point`] runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Step {
    /// The cell, when it is not filled, after its operands.
    Cell(NormalFormId),
    /// The whole rule, when it has no value.
    Rule(RuleIndex),
    /// The start of loop [`Segment::loops`]`[loop]`: the points up to its
    /// [`Step::LoopEnd`] run once per row of the loop's list, in row order.
    LoopStart(u32),
    /// The end of a loop's body.
    LoopEnd(u32),
}

/// One step of a segment, run when `region` is live. `in_loop` is the innermost loop
/// whose body holds it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Point {
    pub(crate) region: RegionId,
    pub(crate) step: Step,
    pub(crate) in_loop: Option<u32>,
}

/// A per-row list command's loop over the rows of its list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Loop {
    /// The list command.
    pub(crate) command: NormalFormId,
    /// Its list: the loop runs once per row of this cell's value.
    pub(crate) list: NormalFormId,
    /// The row level its per-row cells read.
    pub(crate) level: u32,
}

/// A rule's steps in evaluation order.
#[derive(Clone, Debug, Default)]
pub(crate) struct Segment {
    pub(crate) regions: Vec<Region>,
    pub(crate) points: Vec<Point>,
    /// Rows written in this plan that a [`Guard::ReadsRow`] or [`Guard::OwnRow`] names.
    pub(crate) rows: Vec<Arc<RowInstance>>,
    pub(crate) loops: Vec<Loop>,
}

/// Rows written in `plan` itself that the value of `cell` can be: the row of a `uses`
/// slot, the stored rows of a list (read directly, through a data reference, or through
/// a command that keeps its rows). Rows a rule yields, inline rows and run-data rows
/// are not written here.
fn own_rows_of(plan: &ExecutionPlan, cell: NormalFormId) -> Vec<Arc<RowInstance>> {
    let mut rows: Vec<Arc<RowInstance>> = Vec::new();
    let push = |row: &Arc<RowInstance>, rows: &mut Vec<Arc<RowInstance>>| {
        if !rows.iter().any(|known| Arc::ptr_eq(known, row)) {
            rows.push(Arc::clone(row));
        }
    };
    let mut pending = vec![cell];
    let mut visited: Vec<NormalFormId> = Vec::new();
    while let Some(cell) = pending.pop() {
        if visited.contains(&cell) {
            continue;
        }
        visited.push(cell);
        if plan.rule_ref_indexes[cell.index()].is_some() {
            continue;
        }
        match &plan.normal_form(cell).kind {
            NormalFormKind::Leaf(LeafKind::DataPath(path)) => {
                if let Some(DataDefinition::Import { row, .. }) = plan.data.get(path) {
                    push(row, &mut rows);
                    continue;
                }
                let list = match plan.reference_ends.get(path) {
                    Some(ReferenceEnd::Promptable(target)) => target,
                    Some(ReferenceEnd::Rule(_)) => continue,
                    None => path,
                };
                if let Some(source) = plan.instance_lists.get(list) {
                    for row in &source.store.rows {
                        push(row, &mut rows);
                    }
                }
            }
            NormalFormKind::ListCommand { list, op, args, .. } => match op {
                NormalFormListOp::Find
                | NormalFormListOp::First
                | NormalFormListOp::Last
                | NormalFormListOp::Predicate { .. }
                | NormalFormListOp::Sort { .. }
                | NormalFormListOp::Top
                | NormalFormListOp::Key { .. } => pending.push(*list),
                NormalFormListOp::With => {
                    pending.push(*list);
                    pending.extend(args.iter().copied());
                }
                _ => {}
            },
            _ => {}
        }
    }
    rows
}

/// The operands `cell` reads, each in the region it is read in, in reading order.
/// Rule reference cells read no operand of this segment: the rule is its own segment.
fn operands(
    plan: &ExecutionPlan,
    cell: NormalFormId,
    region: RegionId,
    regions: &mut RegionTable,
) -> Vec<(NormalFormId, RegionId)> {
    if plan.rule_ref_indexes[cell.index()].is_some() {
        return Vec::new();
    }
    match &plan.normal_form(cell).kind {
        NormalFormKind::Leaf(_)
        | NormalFormKind::Now
        | NormalFormKind::Veto(_)
        | NormalFormKind::RowField { .. } => Vec::new(),
        NormalFormKind::Negate(inner)
        | NormalFormKind::Reciprocal(inner)
        | NormalFormKind::Not(inner)
        | NormalFormKind::MathOp(_, inner)
        | NormalFormKind::StepRounding(_, inner, None)
        | NormalFormKind::UnitConversion(inner, _)
        | NormalFormKind::DateRelative(_, inner)
        | NormalFormKind::DateCalendar(_, _, inner)
        | NormalFormKind::RangeBound(_, inner)
        | NormalFormKind::PastFutureRange(_, inner)
        | NormalFormKind::ResultIsVeto(inner)
        | NormalFormKind::SpecMember { base: inner, .. } => vec![(*inner, region)],
        NormalFormKind::Subtract(left, right)
        | NormalFormKind::Divide(left, right)
        | NormalFormKind::Power(left, right)
        | NormalFormKind::Modulo(left, right)
        | NormalFormKind::Comparison(left, _, right)
        | NormalFormKind::StepRounding(_, left, Some(right))
        | NormalFormKind::RangeLiteral(left, right)
        | NormalFormKind::RangeContainment(left, right) => vec![
            (*left, region),
            (
                *right,
                regions.child(region, Guard::NotDefinitiveVeto(*left)),
            ),
        ],
        NormalFormKind::Sum(terms) | NormalFormKind::Product(terms) => terms
            .iter()
            .enumerate()
            .map(|(index, term)| {
                let read_in = match index {
                    0 => region,
                    operands => regions.child(
                        region,
                        Guard::FoldOpen {
                            fold: cell,
                            operands,
                        },
                    ),
                };
                (term.operand, read_in)
            })
            .collect(),
        NormalFormKind::Logical(_, children) => children
            .iter()
            .enumerate()
            .map(|(index, child)| {
                let read_in = match index {
                    0 => region,
                    operands => regions.child(
                        region,
                        Guard::LogicalOpen {
                            logical: cell,
                            operands,
                        },
                    ),
                };
                (*child, read_in)
            })
            .collect(),
        NormalFormKind::Piecewise(arms) => {
            assert!(!arms.is_empty(), "BUG: empty piecewise");
            let mut reads = Vec::new();
            let mut scan = region;
            for &(condition, body) in arms[1..].iter().rev() {
                reads.push((condition, scan));
                reads.push((body, regions.child(scan, Guard::Taken(condition))));
                scan = regions.child(scan, Guard::NotTaken(condition));
            }
            reads.push((arms[0].1, scan));
            reads
        }
        NormalFormKind::OrderedDispatch {
            scrutinee,
            regions: arms,
            ..
        } => {
            let mut reads = vec![(*scrutinee, region)];
            for (index, arm) in arms.iter().enumerate() {
                reads.push((
                    arm.cell(),
                    regions.child(
                        region,
                        Guard::Dispatch {
                            dispatch: cell,
                            index,
                        },
                    ),
                ));
            }
            reads
        }
        NormalFormKind::ListCommand {
            list,
            op,
            args,
            row_level,
        } => {
            let mut reads = vec![(*list, region)];
            match row_level {
                // Arguments that read no row are read once the list is a value; the
                // per-row arguments are the rows' work.
                Some(_) => {
                    let read_in = regions.child(region, Guard::Value(*list));
                    reads.extend(
                        args.iter()
                            .filter(|arg| plan.row_mask[arg.index()] == 0)
                            .map(|arg| (*arg, read_in)),
                    );
                }
                // A value-list command reads its arguments in order once the list is a
                // value, and stops at the first that is not.
                None => {
                    let count = match op {
                        NormalFormListOp::With => args.len(),
                        NormalFormListOp::Find | NormalFormListOp::Top => 1,
                        _ => 0,
                    };
                    for (operands, arg) in args.iter().take(count).enumerate() {
                        reads.push((
                            *arg,
                            regions.child(
                                region,
                                Guard::ArgumentsOpen {
                                    command: cell,
                                    operands,
                                },
                            ),
                        ));
                    }
                }
            }
            reads
        }
    }
}

/// Regions interned by (parent, guard), so a decision read twice guards one region,
/// with the ancestry that answers [`RegionTable::encloses`] in logarithmic time: an
/// `unless` chain nests one region per arm.
struct RegionTable {
    regions: Vec<Region>,
    by_key: HashMap<(RegionId, Guard), RegionId>,
    /// Depth below the entry, per region.
    depth: Vec<u32>,
    /// `jumps[region][k]` is the ancestor `2^k` levels up (the entry past the top).
    jumps: Vec<Vec<RegionId>>,
}

impl RegionTable {
    fn new() -> Self {
        RegionTable {
            regions: vec![Region {
                parent: None,
                guard: Guard::Entry,
            }],
            by_key: HashMap::new(),
            depth: vec![0],
            jumps: vec![Vec::new()],
        }
    }

    /// The table of `segment`'s regions, as its builder made them.
    fn of(segment: &Segment) -> Self {
        let mut table = RegionTable::new();
        for region in &segment.regions[1..] {
            let parent = region
                .parent
                .expect("BUG: a region past the entry has a parent");
            table.child(parent, region.guard);
        }
        assert_eq!(
            table.regions, segment.regions,
            "BUG: a segment's regions are not the ones its builder interns"
        );
        table
    }

    fn child(&mut self, parent: RegionId, guard: Guard) -> RegionId {
        if let Some(&region) = self.by_key.get(&(parent, guard)) {
            return region;
        }
        let region =
            RegionId(u32::try_from(self.regions.len()).expect("BUG: region count fits u32"));
        self.regions.push(Region {
            parent: Some(parent),
            guard,
        });
        self.by_key.insert((parent, guard), region);
        self.depth.push(self.depth[parent.index()] + 1);
        let mut jumps = vec![parent];
        while let Some(&next) = self.jumps[jumps[jumps.len() - 1].index()].get(jumps.len() - 1) {
            jumps.push(next);
        }
        self.jumps.push(jumps);
        region
    }

    /// Whether `inner` is `outer` or lies inside it.
    fn encloses(&self, outer: RegionId, inner: RegionId) -> bool {
        let (outer_depth, mut depth) = (self.depth[outer.index()], self.depth[inner.index()]);
        if outer_depth > depth {
            return false;
        }
        let mut current = inner;
        while depth > outer_depth {
            let climb = (depth - outer_depth).ilog2() as usize;
            current = self.jumps[current.index()][climb];
            depth -= 1 << climb;
        }
        current == outer
    }
}

/// Work of the segment builder's explicit stack. `Option<u32>` is the innermost loop
/// whose body the work lands in.
enum Work {
    /// Demand `cell` in `region`: its operands, its pre-image when explaining, then it.
    Demand(NormalFormId, RegionId, Option<u32>),
    /// Emit the point of `cell` in `region`.
    Emit(NormalFormId, RegionId, Option<u32>),
    /// Emit a point that runs rule `rule` in `region`.
    Rule(RuleIndex, RegionId, Option<u32>),
    /// Emit a loop marker in `region`.
    Marker(Step, RegionId, Option<u32>),
}

/// Whether the row-level list command `op` runs its first argument once per row.
fn per_row(op: &NormalFormListOp) -> bool {
    matches!(
        op,
        NormalFormListOp::Sum
            | NormalFormListOp::Product
            | NormalFormListOp::Avg
            | NormalFormListOp::Min
            | NormalFormListOp::Max
            | NormalFormListOp::Sort { .. }
            | NormalFormListOp::Predicate { .. }
    )
}

/// Index of `row` in `rows`, interned.
fn intern_row(rows: &mut Vec<Arc<RowInstance>>, row: &Arc<RowInstance>) -> u32 {
    let index = match rows.iter().position(|known| Arc::ptr_eq(known, row)) {
        Some(index) => index,
        None => {
            rows.push(Arc::clone(row));
            rows.len() - 1
        }
    };
    u32::try_from(index).expect("BUG: row count fits u32")
}

/// Deferred bindings owned by this context (`hops` 0) on the slots a read of `end` on
/// `row` touches, with what each target evaluates.
fn row_read_forces(
    plan: &ExecutionPlan,
    row: &RowInstance,
    end: &crate::planning::semantics::RowEnd,
) -> Vec<TargetForce> {
    let template = plan.row_template(&row.identity);
    template
        .row_read_slots(end)
        .iter()
        .filter_map(|slot| match row.get_binding(template, slot) {
            Some(RowBinding::Deferred { target, hops: 0 }) => plan.target_force(target),
            _ => None,
        })
        .collect()
}

/// The segment of the rule whose root cell is `root`.
///
/// Termination: a demand opens its cell until the cell is emitted, and a cell is never
/// demanded while open (a `BUG:` panic: that would be a cycle planning rejects), so open
/// demands nest at most as deep as the plan has cells. Each region is a (parent, guard)
/// pair and every guard names a cell, row or loop of the plan, so there are finitely
/// many regions at that depth. Each (cell, region, loop) demand is processed at most
/// once. The worklist therefore visits a finite set, each element once, and ends.
pub(crate) fn rule_segment(plan: &ExecutionPlan, root: NormalFormId) -> Segment {
    let mut table = RegionTable::new();
    let mut points: Vec<Point> = Vec::new();
    let mut rows: Vec<Arc<RowInstance>> = Vec::new();
    let mut loops: Vec<Loop> = Vec::new();
    // Cells whose demand is open: a demand of one of them again is a cycle.
    let mut open: HashSet<NormalFormId> = HashSet::new();
    // Demands processed, each once.
    let mut demanded: HashSet<(NormalFormId, RegionId, Option<u32>)> = HashSet::new();
    // Regions each cell, and each rule, has a point in already.
    let mut emitted: HashMap<NormalFormId, Vec<RegionId>> = HashMap::new();
    let mut emitted_rules: HashMap<RuleIndex, Vec<RegionId>> = HashMap::new();
    let mut stack = vec![Work::Demand(root, RegionId::ENTRY, None)];
    while let Some(work) = stack.pop() {
        match work {
            Work::Demand(cell, region, in_loop) => {
                if !demanded.insert((cell, region, in_loop)) {
                    continue;
                }
                let covered = emitted.get(&cell).is_some_and(|regions| {
                    regions
                        .iter()
                        .any(|&earlier| table.encloses(earlier, region))
                });
                if covered {
                    continue;
                }
                assert!(
                    open.insert(cell),
                    "BUG: cell {} of '{}' is demanded while its own demand is open",
                    cell.index(),
                    plan.spec_name
                );
                stack.push(Work::Emit(cell, region, in_loop));
                if let Some(origin) = plan.normal_form(cell).origin {
                    stack.push(Work::Demand(
                        origin,
                        table.child(region, Guard::Explain),
                        in_loop,
                    ));
                }
                // Work this cell does between reading its operands and its own value,
                // pushed in reverse.
                let mut between: Vec<Work> = Vec::new();
                match &plan.normal_form(cell).kind {
                    NormalFormKind::SpecMember { base, row, .. }
                        if plan.rule_ref_indexes[cell.index()].is_none() =>
                    {
                        let end = row.ends.first().expect("BUG: a member read has an end");
                        for candidate in own_rows_of(plan, *base) {
                            let row = intern_row(&mut rows, &candidate);
                            let read_in = table.child(region, Guard::ReadsRow { base: *base, row });
                            for force in row_read_forces(plan, &candidate, end) {
                                between.push(match force {
                                    TargetForce::Member(target) => {
                                        Work::Demand(target, read_in, in_loop)
                                    }
                                    TargetForce::Rule(rule) => Work::Rule(rule, read_in, in_loop),
                                });
                            }
                        }
                    }
                    NormalFormKind::RowField { level, end, .. } => {
                        let lp = loops
                            .iter()
                            .rposition(|lp| lp.level == *level)
                            .map(|index| u32::try_from(index).expect("BUG: loop count fits u32"));
                        if let Some(lp) = lp {
                            let list = loops[lp as usize].list;
                            for candidate in own_rows_of(plan, list) {
                                let row = intern_row(&mut rows, &candidate);
                                let read_in =
                                    table.child(region, Guard::OwnRow { in_loop: lp, row });
                                for force in row_read_forces(plan, &candidate, end) {
                                    between.push(match force {
                                        TargetForce::Member(target) => {
                                            Work::Demand(target, read_in, in_loop)
                                        }
                                        TargetForce::Rule(rule) => {
                                            Work::Rule(rule, read_in, in_loop)
                                        }
                                    });
                                }
                            }
                        }
                    }
                    NormalFormKind::ListCommand {
                        list,
                        op,
                        args,
                        row_level: Some(level),
                    } if per_row(op) && plan.rule_ref_indexes[cell.index()].is_none() => {
                        let argument = *args
                            .first()
                            .expect("BUG: a per-row command has an argument");
                        let lp = u32::try_from(loops.len()).expect("BUG: loop count fits u32");
                        loops.push(Loop {
                            command: cell,
                            list: *list,
                            level: *level,
                        });
                        let body = table.child(region, Guard::Value(*list));
                        between.push(Work::Marker(Step::LoopStart(lp), body, in_loop));
                        between.push(Work::Demand(argument, body, Some(lp)));
                        between.push(Work::Marker(Step::LoopEnd(lp), body, in_loop));
                    }
                    _ => {}
                }
                stack.extend(between.into_iter().rev());
                for (operand, read_in) in operands(plan, cell, region, &mut table).into_iter().rev()
                {
                    stack.push(Work::Demand(operand, read_in, in_loop));
                }
            }
            Work::Emit(cell, region, in_loop) => {
                assert!(open.remove(&cell), "BUG: an emitted cell's demand is open");
                let regions = emitted.entry(cell).or_default();
                if regions
                    .iter()
                    .any(|&earlier| table.encloses(earlier, region))
                {
                    continue;
                }
                regions.push(region);
                points.push(Point {
                    region,
                    step: Step::Cell(cell),
                    in_loop,
                });
            }
            Work::Rule(rule, region, in_loop) => {
                let regions = emitted_rules.entry(rule).or_default();
                if regions
                    .iter()
                    .any(|&earlier| table.encloses(earlier, region))
                {
                    continue;
                }
                regions.push(region);
                points.push(Point {
                    region,
                    step: Step::Rule(rule),
                    in_loop,
                });
            }
            Work::Marker(step, region, in_loop) => points.push(Point {
                region,
                step,
                in_loop,
            }),
        }
    }
    assert!(open.is_empty(), "BUG: a demand of the segment never closed");
    assert!(
        demanded.len() <= plan.normal_forms.len() * table.regions.len() * (loops.len() + 1),
        "BUG: the segment builder processed more demands than cells, regions and loops allow"
    );
    Segment {
        regions: table.regions,
        points,
        rows,
        loops,
    }
}

/// Planning checks of `segment`, the segment of the rule at `rule_position` in
/// `plan.rules`: every operand a point reads has an earlier point in the region it is
/// read in or an enclosing one; a point reads a list row only inside a loop at that
/// row's level; loops nest; every row a guard names is in the row table; and every rule
/// a point references or runs comes earlier in topological order.
pub(crate) fn check_rule_segment(plan: &ExecutionPlan, rule_position: usize, segment: &Segment) {
    let mut table = RegionTable::of(segment);
    for region in &segment.regions {
        if let Guard::ReadsRow { row, .. } | Guard::OwnRow { row, .. } = region.guard {
            assert!(
                (row as usize) < segment.rows.len(),
                "BUG: a region reads row {row} of a segment with {} rows",
                segment.rows.len()
            );
        }
    }
    let mut seen: HashMap<NormalFormId, Vec<RegionId>> = HashMap::new();
    let mut loop_stack: Vec<u32> = Vec::new();
    for point in &segment.points {
        let cell = match point.step {
            Step::LoopStart(lp) => {
                assert_eq!(
                    point.in_loop,
                    loop_stack.last().copied(),
                    "BUG: a loop starts outside its parent"
                );
                loop_stack.push(lp);
                continue;
            }
            Step::LoopEnd(lp) => {
                assert_eq!(loop_stack.pop(), Some(lp), "BUG: a loop ends out of order");
                continue;
            }
            Step::Rule(rule) => {
                assert!(
                    rule.index() < rule_position,
                    "BUG: rule '{}' forces a rule later in topological order",
                    plan.rule_at(rule).path
                );
                continue;
            }
            Step::Cell(cell) => cell,
        };
        assert_eq!(
            point.in_loop,
            loop_stack.last().copied(),
            "BUG: segment point {} is not in the loop it was built in",
            cell.index()
        );
        let mask = plan.row_mask[cell.index()];
        if mask != 0 {
            let levels: u32 = loop_stack
                .iter()
                .map(|&lp| 1u32 << segment.loops[lp as usize].level)
                .fold(0, |levels, level| levels | level);
            assert_eq!(
                mask & !levels,
                0,
                "BUG: segment point {} reads a list row outside its loop",
                cell.index()
            );
        }
        if let Some(rule) = plan.rule_ref_indexes[cell.index()] {
            assert!(
                rule.index() < rule_position,
                "BUG: rule '{}' references a rule later in topological order",
                plan.rule_at(rule).path
            );
        }
        for (operand, read_in) in operands(plan, cell, point.region, &mut table) {
            let produced = seen.get(&operand).is_some_and(|regions| {
                regions
                    .iter()
                    .any(|&earlier| table.encloses(earlier, read_in))
            });
            assert!(
                produced,
                "BUG: segment point {} reads cell {} before a point produces it",
                cell.index(),
                operand.index()
            );
        }
        seen.entry(cell).or_default().push(point.region);
    }
    assert!(
        loop_stack.is_empty(),
        "BUG: a loop of the segment never ends"
    );
    assert_eq!(
        table.regions.len(),
        segment.regions.len(),
        "BUG: a segment's checks found a region its builder did not make"
    );
}

/// Build every rule's segment of `plan` and run the planning checks on it.
pub(crate) fn check_program(plan: &ExecutionPlan) {
    for (position, rule) in plan.rules.values().enumerate() {
        assert_eq!(
            plan.rule_index(&rule.path).index(),
            position,
            "BUG: a rule's index is its position in topological order"
        );
        let segment = rule_segment(plan, rule.normal_form);
        check_rule_segment(plan, position, &segment);
    }
}
