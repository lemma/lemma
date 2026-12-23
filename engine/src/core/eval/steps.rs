//! The rule of a place (Lean `Step`): `step` gives, for the expression of a
//! place, the places its rule reads and the outcome from their outcomes in the memo, or the first
//! place that it reads whose outcome the memo has not. It changes the heap only.
//!
//! The rules of the list operators are in `steps_lists`, those of `given` in `given`.

use crate::eval::cells::{
    frame_binder, frame_instance, instance_definition, instance_of_value, instance_path,
    make_instance, member_place, path_push, thunk_pending, thunk_ready, value_bool, value_inst,
    value_num,
};
use crate::eval::context::Ctx;
use crate::eval::copies::{one_id, one_place, two_ids, two_places};
use crate::eval::given::{step_given, KnownPaths};
use crate::eval::heap::{Arg, Cell, Draft, Heap, Requirement, Seg};
use crate::eval::lists::{end_out, member_out, range_out};
use crate::eval::outcome::{Memo, Outcome, Place, Stepped};
use crate::eval::outcomes::{
    is_bool, junction, prim_out, raise, strict, try_combined, try_inspect_veto, try_junction,
    try_prim_out, try_raise_stated, try_strict, veto_status, Strict,
};
use crate::eval::reads::{
    fill_places, force, gather, get, pass_with_reads, places_of, thunk_read, try_gather, Forced,
    Gathered,
};
use crate::eval::steps_lists::{step_list_operator, try_one_read};
use crate::eval::storage::{append, Stop, Storage};
use crate::eval::units::{is_size_frame, size_out, size_places, unit_out, SizeBuffer};
use crate::ir::program::Node;
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;
use crate::plan::typing::Slot;

/// The rule of a place (Lean `Step`). The cursor from `Stepped::Need` skips
/// list elements or logical operands whose outcomes did not stop the rule.
pub fn step(ctx: Ctx, heap: &mut Heap, memo: &Memo, place: Place, cursor: usize) -> Stepped {
    step_with_reads(ctx, heap, memo, place, cursor, true)
}

/// When only the outcome is consumed, omit read lists that serve solely as output.
/// Every operand lookup and suspension still occurs in the same order.
pub(super) fn step_with_reads(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    cursor: usize,
    keep: bool,
) -> Stepped {
    match &ctx.program.exprs.nodes[place.expr] {
        Node::Boolean(b) => Stepped::Done(Vec::new(), Outcome::Val(value_bool(heap, *b))),
        Node::Number(q) => Stepped::Done(Vec::new(), Outcome::Val(value_num(heap, q.clone()))),
        Node::Text(s) => {
            let v = heap.intern(Draft::Text(s));
            Stepped::Done(Vec::new(), Outcome::Val(v))
        }
        Node::SelfInstance => step_self(heap, place),
        Node::Name(l) => step_name(ctx, heap, memo, place, *l, keep),
        Node::Binder(k) => step_binder(heap, memo, place, *k),
        Node::Project(e, l, _, _) => step_project(ctx, heap, memo, place, *e, *l),
        Node::Apply(f, n, args) => step_apply(heap, place, *f, *n, args),
        Node::Given(l, fallback) => {
            // a supplied value that names paths is read through `NamedPaths::step`
            step_given(
                ctx,
                heap,
                memo,
                place,
                (*l, *fallback),
                cursor,
                &KnownPaths::new(),
            )
        }
        Node::Unit(factors) => step_unit(ctx, heap, memo, place, factors),
        Node::SizeOf(m, u) => step_size_of(ctx, heap, memo, place, *m, *u),
        Node::Prim(op, es) => step_prim(ctx, heap, memo, place, *op, es, keep),
        Node::Range(lo, hi) => {
            step_strict(heap, memo, place, StrictKind::Range, &two_ids(*lo, *hi))
        }
        Node::IsVeto(e) => {
            let operand = Place {
                frame: place.frame,
                expr: *e,
            };
            match pass_with_reads(memo, operand, keep) {
                Stepped::Need(p, at) => Stepped::Need(p, at),
                Stepped::Done(reads, o) => {
                    let result = match veto_status(heap, o) {
                        None => o,
                        Some(b) => Outcome::Val(value_bool(heap, b)),
                    };
                    Stepped::Done(reads, result)
                }
            }
        }
        Node::Lower(e) => step_strict(heap, memo, place, StrictKind::Lower, &one_id(*e)),
        Node::Upper(e) => step_strict(heap, memo, place, StrictKind::Upper, &one_id(*e)),
        Node::Member(x, r) => step_strict(heap, memo, place, StrictKind::Member, &two_ids(*x, *r)),
        Node::And(es) => junction_at(heap, memo, place, false, es, cursor),
        Node::Or(es) => junction_at(heap, memo, place, true, es, cursor),
        Node::Choose(d, bs, _) => step_choose(heap, memo, place, *d, bs, keep),
        Node::Violate(g, es, _) => step_violate(ctx, heap, memo, place, *g, es),
        Node::List(es, _) => step_list(heap, place, es),
        _ => step_list_operator(ctx, heap, memo, place, cursor),
    }
}

/// Inspect one operand in the current frame. The explanation keeps its
/// place even when the comparison recovers from a final violation.
pub fn try_step_veto<M: Storage>(
    heap: &mut Heap,
    memo: &Memo,
    operand: Place,
    keep: bool,
    host: &mut M,
) -> Result<Stepped, Stop> {
    match get(memo, operand) {
        None => Ok(Stepped::Need(operand, 0)),
        Some(o) => {
            let mut reads = Vec::new();
            if keep {
                append(host, &mut reads, operand)?;
            }
            Ok(Stepped::Done(reads, try_inspect_veto(heap, o, host)?))
        }
    }
}

/// `self`: the instance of the frame (Lean `Step.self`).
fn step_self(heap: &mut Heap, place: Place) -> Stepped {
    let instance = frame_instance(heap, place.frame);
    Stepped::Done(Vec::new(), Outcome::Val(value_inst(heap, instance)))
}

/// `name`: the outcome of the member's place (Lean `Step.name`).
fn step_name(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    l: usize,
    keep: bool,
) -> Stepped {
    let (instance, expr) = name_target(ctx, heap, place, l);
    pass_with_reads(memo, member_place(heap, instance, l, expr), keep)
}

fn name_target(ctx: Ctx, heap: &Heap, place: Place, l: usize) -> (usize, usize) {
    let instance = frame_instance(heap, place.frame);
    let d = instance_definition(heap, instance);
    match ctx.member(d, l) {
        None => panic!("BUG: no rule applies: a name is a member of the definition of the frame"),
        Some(m) => (instance, m.expr),
    }
}

/// A reference retains its single read only once the place has an outcome.
pub(super) fn try_pass<M: Storage>(
    memo: &Memo,
    operand: Place,
    keep: bool,
    host: &mut M,
) -> Result<Stepped, Stop> {
    match pass_with_reads(memo, operand, false) {
        Stepped::Need(p, at) => Ok(Stepped::Need(p, at)),
        Stepped::Done(mut reads, o) => {
            if keep {
                append(host, &mut reads, operand)?;
            }
            Ok(Stepped::Done(reads, o))
        }
    }
}

pub(super) fn try_step_name<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    l: usize,
    keep: bool,
    host: &mut M,
) -> Result<Stepped, Stop> {
    let (instance, expr) = name_target(ctx, heap, place, l);
    let frame = heap.try_frame(instance, Some(l), host)?;
    try_pass(memo, Place { frame, expr }, keep, host)
}

/// `binder`: force its thunk (Lean `Step.binder`).
fn step_binder(heap: &Heap, memo: &Memo, place: Place, k: usize) -> Stepped {
    match frame_binder(heap, place.frame, k) {
        None => panic!("BUG: no rule applies: a binder is bound in the frame"),
        Some(t) => match force(heap, memo, t) {
            Forced::Need(p) => Stepped::Need(p, 0),
            Forced::Got(reads, o) => Stepped::Done(reads, o),
        },
    }
}

pub(super) fn try_step_binder<M: Storage>(
    heap: &Heap,
    memo: &Memo,
    place: Place,
    k: usize,
    host: &mut M,
) -> Result<Stepped, Stop> {
    match frame_binder(heap, place.frame, k) {
        None => panic!("BUG: no rule applies: a binder is bound in the frame"),
        Some(t) => try_force(heap, memo, t, host),
    }
}

pub(super) fn try_force<M: Storage>(
    heap: &Heap,
    memo: &Memo,
    thunk: usize,
    host: &mut M,
) -> Result<Stepped, Stop> {
    match thunk_read(heap, thunk) {
        Ok(v) => Ok(Stepped::Done(Vec::new(), Outcome::Val(v))),
        Err(operand) => try_pass(memo, operand, true, host),
    }
}

fn project_target(ctx: Ctx, heap: &Heap, value: usize, label: usize) -> (usize, usize) {
    let instance = match instance_of_value(heap, value) {
        Some(j) => j,
        None => panic!("BUG: no rule applies: the operand of a projection is an instance"),
    };
    let d = instance_definition(heap, instance);
    match ctx.member(d, label) {
        None => panic!("BUG: no rule applies: a projected member is of the definition"),
        Some(m) => (instance, m.expr),
    }
}

/// `project` and `projectNone`: the member of the instance that the operand is, or the operand
/// that is no value (Lean `Step.project`, `Step.projectNone`).
fn step_project(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    e: usize,
    l: usize,
) -> Stepped {
    let operand = Place {
        frame: place.frame,
        expr: e,
    };
    match get(memo, operand) {
        None => Stepped::Need(operand, 0),
        Some(Outcome::Violation(v)) => Stepped::Done(one_place(operand), Outcome::Violation(v)),
        Some(Outcome::Val(v)) => {
            let (instance, expr) = project_target(ctx, heap, v, l);
            let p = member_place(heap, instance, l, expr);
            match get(memo, p) {
                None => Stepped::Need(p, 0),
                Some(o) => Stepped::Done(two_places(operand, p), o),
            }
        }
    }
}

fn try_pair<M: Storage>(
    host: &mut M,
    operand: Place,
    member: Place,
    out: Outcome,
) -> Result<Stepped, Stop> {
    let mut reads = Vec::new();
    append(host, &mut reads, operand)?;
    append(host, &mut reads, member)?;
    Ok(Stepped::Done(reads, out))
}

/// Only a successful member lookup records the receiver and the member.
pub(super) fn try_step_project<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    operand: Place,
    label: usize,
    host: &mut M,
) -> Result<Stepped, Stop> {
    match get(memo, operand) {
        None => Ok(Stepped::Need(operand, 0)),
        Some(Outcome::Violation(_)) => try_pass(memo, operand, true, host),
        Some(Outcome::Val(v)) => {
            let (instance, expr) = project_target(ctx, heap, v, label);
            let frame = heap.try_frame(instance, Some(label), host)?;
            let member = Place { frame, expr };
            match get(memo, member) {
                None => Ok(Stepped::Need(member, 0)),
                Some(out) => try_pair(host, operand, member, out),
            }
        }
    }
}

/// `apply`: an instance at once, in the path of the frame, the application and the positions of
/// the elements that enclose it; nothing is read (Lean `Step.apply`).
fn step_apply(
    heap: &mut Heap,
    place: Place,
    f: usize,
    n: usize,
    args: &[crate::ir::program::Argument],
) -> Stepped {
    match try_step_apply(heap, place, f, n, args, &mut Direct) {
        Ok(value) => value,
        Err(_) => panic!("BUG: direct application construction cannot be refused"),
    }
}

pub(super) trait ApplicationBuffer: ListBuffer + TableBuffer<Arg> {
    fn extend(&mut self, heap: &mut Heap, path: usize, segment: Seg) -> Result<usize, Stop>;
    fn instance(
        &mut self,
        heap: &mut Heap,
        definition: usize,
        path: usize,
        args: Vec<Arg>,
    ) -> Result<usize, Stop>;
    fn value(&mut self, heap: &mut Heap, instance: usize) -> Result<usize, Stop>;
}

impl ApplicationBuffer for Direct {
    fn extend(&mut self, heap: &mut Heap, path: usize, segment: Seg) -> Result<usize, Stop> {
        Ok(path_push(heap, path, segment))
    }

    fn instance(
        &mut self,
        heap: &mut Heap,
        definition: usize,
        path: usize,
        args: Vec<Arg>,
    ) -> Result<usize, Stop> {
        Ok(make_instance(heap, definition, path, args))
    }

    fn value(&mut self, heap: &mut Heap, instance: usize) -> Result<usize, Stop> {
        Ok(value_inst(heap, instance))
    }
}

impl<M: Storage> ApplicationBuffer for M {
    fn extend(&mut self, heap: &mut Heap, path: usize, segment: Seg) -> Result<usize, Stop> {
        heap.try_path_push(path, segment, self)
    }

    fn instance(
        &mut self,
        heap: &mut Heap,
        definition: usize,
        path: usize,
        args: Vec<Arg>,
    ) -> Result<usize, Stop> {
        heap.try_instance(definition, path, &args, self)
    }

    fn value(&mut self, heap: &mut Heap, instance: usize) -> Result<usize, Stop> {
        heap.try_inst(instance, self)
    }
}

/// A row contributes its position to the path before any enclosing row.
fn apply_positions<M: ApplicationBuffer>(
    heap: &mut Heap,
    mut frame: usize,
    mut path: usize,
    host: &mut M,
) -> Result<usize, Stop> {
    loop {
        match &heap.cells[frame] {
            Cell::FrameRoot(_, _) => return Ok(path),
            Cell::Frame(_, _, b, parent) => {
                let position = b.position;
                frame = *parent;
                path = host.extend(heap, path, Seg::Position(position))?;
            }
            _ => panic!("BUG: a frame id is a frame"),
        }
    }
}

fn application_args<M: ApplicationBuffer>(
    heap: &mut Heap,
    frame: usize,
    args: &[crate::ir::program::Argument],
    mut arguments: Vec<Arg>,
    host: &mut M,
) -> Result<Vec<Arg>, Stop> {
    let mut i = 0;
    loop {
        if i >= args.len() {
            return Ok(arguments);
        }
        let thunk = host.pending(heap, args[i].expr, frame)?;
        arguments.push(Arg {
            label: args[i].label,
            thunk,
        });
        i += 1;
    }
}

pub(super) fn try_step_apply<M: ApplicationBuffer>(
    heap: &mut Heap,
    place: Place,
    f: usize,
    n: usize,
    args: &[crate::ir::program::Argument],
    host: &mut M,
) -> Result<Stepped, Stop> {
    let instance = frame_instance(heap, place.frame);
    let base = instance_path(heap, instance);
    let start = host.extend(heap, base, Seg::Application(n))?;
    let path = apply_positions(heap, place.frame, start, host)?;
    let room = host.fresh(args.len())?;
    let arguments = application_args(heap, place.frame, args, room, host)?;
    let made = host.instance(heap, f, path, arguments)?;
    let value = host.value(heap, made)?;
    Ok(Stepped::Done(Vec::new(), Outcome::Val(value)))
}

type UnitColumns = (Vec<usize>, Vec<(usize, usize)>, Vec<i64>, Vec<(usize, i64)>);

fn unit_columns(
    factors: &[crate::ir::program::Factor],
    mut exprs: Vec<usize>,
    mut names: Vec<(usize, usize)>,
    mut exps: Vec<i64>,
    mut measures: Vec<(usize, i64)>,
) -> UnitColumns {
    let mut i = 0;
    while i < factors.len() {
        exprs.push(factors[i].instance);
        names.push((factors[i].measure, factors[i].unit));
        exps.push(factors[i].exponent);
        measures.push((factors[i].measure, factors[i].exponent));
        i += 1;
    }
    (exprs, names, exps, measures)
}

fn try_columns<M: Storage>(
    host: &mut M,
    factors: &[crate::ir::program::Factor],
) -> Result<UnitColumns, Stop> {
    let n = factors.len();
    let exprs = host.fresh(n)?;
    let names = host.fresh(n)?;
    let exps = host.fresh(n)?;
    let measures = host.fresh(n)?;
    Ok(unit_columns(factors, exprs, names, exps, measures))
}

pub(super) fn try_step_unit<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    factors: &[crate::ir::program::Factor],
    host: &mut M,
) -> Result<Stepped, Stop> {
    let (exprs, names, exps, measures) = try_columns(host, factors)?;
    let reads = fill_places(place.frame, &exprs, host.fresh(exprs.len())?);
    match try_gather(memo, &reads, host)? {
        Gathered::Need(p) => Ok(Stepped::Need(p, 0)),
        Gathered::Got(os) => crate::eval::units::try_finish_unit(
            ctx,
            heap,
            memo,
            crate::eval::units::UnitTerms {
                frame: place.frame,
                supplied: None,
                names: &names,
                exponents: &exps,
                measures: &measures,
            },
            reads,
            os,
            host,
        ),
    }
}

/// `unit`: its instances, then the sizes in the instances that are values, all of them read
/// (Lean `Step.unit`).
fn step_unit(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    factors: &[crate::ir::program::Factor],
) -> Stepped {
    let (exprs, names, exps, measure_exps) =
        unit_columns(factors, Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let mut reads = places_of(place.frame, &exprs);
    let os = match gather(memo, &reads) {
        Gathered::Need(p) => return Stepped::Need(p, 0),
        Gathered::Got(os) => os,
    };
    let sizes = size_places(ctx, heap, &names, &os);
    let os_sizes = match gather(memo, &sizes) {
        Gathered::Need(p) => return Stepped::Need(p, 0),
        Gathered::Got(x) => x,
    };
    let mut k = 0;
    while k < sizes.len() {
        reads.push(sizes[k]);
        k += 1;
    }
    let mut all = os;
    let mut k = 0;
    while k < os_sizes.len() {
        all.push(os_sizes[k]);
        k += 1;
    }
    match strict(heap, &all) {
        Strict::Violation(o) => Stepped::Done(reads, o),
        Strict::Values(vs) => {
            let dimension = ctx.factors_dimension_narrow(&measure_exps);
            let sizes_only = crate::eval::copies::copy_tail(&vs, factors.len());
            let out = unit_out(ctx, heap, place.frame, &exps, &dimension, &sizes_only);
            done_or_bug!(reads, out, "a unit has the sizes of its units")
        }
    }
}

/// `sizeOf`: the outcome of the row of the unit in the table of the definition, a size that is
/// not greater than zero being a violation (Lean `Step.sizeOf`).
fn step_size_of(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    m: usize,
    u: usize,
) -> Stepped {
    match try_step_size_of(ctx, heap, memo, place, m, u, &mut Direct) {
        Ok(step) => step,
        Err(_) => panic!("BUG: direct size evaluation requires representable storage"),
    }
}

pub(super) fn try_step_size_of<M: SizeBuffer>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    m: usize,
    u: usize,
    host: &mut M,
) -> Result<Stepped, Stop> {
    if !is_size_frame(heap, place.frame) {
        panic!("BUG: no rule applies: a size is read in the size frame of its instance");
    }
    let d = instance_definition(heap, frame_instance(heap, place.frame));
    match ctx.size_row(d, m, u) {
        None => panic!("BUG: no rule applies: the table of the definition has the unit"),
        Some(e) => {
            let p = Place {
                frame: place.frame,
                expr: e,
            };
            match get(memo, p) {
                None => Ok(Stepped::Need(p, 0)),
                Some(oe) => match size_out(ctx, heap, place.frame, m, u, &oe, host)? {
                    None => panic!("BUG: a size is a number"),
                    Some(out) => Ok(Stepped::Done(try_one_read(p, host)?, out)),
                },
            }
        }
    }
}

enum PrimInputs {
    Pair(Outcome, Outcome),
    Outcomes(Vec<Outcome>),
}

/// Binary primitives often suspend once per operand. Keep the first outcome
/// on the stack until both reads are available.
fn prim_inputs(
    memo: &Memo,
    frame: usize,
    es: &[usize],
    keep: bool,
) -> Result<(Vec<Place>, PrimInputs), Place> {
    if es.len() == 2 {
        let first = Place { frame, expr: es[0] };
        let a = match get(memo, first) {
            None => return Err(first),
            Some(o) => o,
        };
        let second = Place { frame, expr: es[1] };
        return match get(memo, second) {
            None => Err(second),
            Some(b) => Ok((
                if keep {
                    two_places(first, second)
                } else {
                    Vec::new()
                },
                PrimInputs::Pair(a, b),
            )),
        };
    }
    let reads = places_of(frame, es);
    match gather(memo, &reads) {
        Gathered::Need(p) => Err(p),
        Gathered::Got(os) => Ok((reads, PrimInputs::Outcomes(os))),
    }
}

pub(super) fn compares(op: crate::ir::syntax::Op) -> bool {
    use crate::ir::syntax::Op;
    matches!(op, Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Is)
}

/// A comparison uses the operands in their original heap. Planning admits
/// matching dimensions. No comparison copies the dimension or a text payload.
fn try_compare_values<M: Storage>(
    heap: &mut Heap,
    op: crate::ir::syntax::Op,
    a: usize,
    b: usize,
    host: &mut M,
) -> Result<Outcome, Stop> {
    use crate::primitives::{compared, Applied, Sc};
    let order = match crate::eval::orders::try_op_cmp(host, heap, a, b)? {
        Some(order) => order,
        None => panic!("BUG: a comparison needs two comparable values"),
    };
    match compared(op, order) {
        Applied::Done(value) => match value.sc {
            Sc::Bool(b) => Ok(Outcome::Val(heap.try_bool(b, host)?)),
            _ => panic!("BUG: a comparison gives a Boolean"),
        },
        _ => panic!("BUG: a comparison is defined for its operands"),
    }
}

pub(super) enum PairKind<'a> {
    Compare(crate::ir::syntax::Op),
    Arithmetic(Ctx<'a>, crate::ir::syntax::Op),
}

pub(super) fn arithmetic_step(op: crate::ir::syntax::Op, count: usize) -> bool {
    use crate::ir::syntax::Op;
    match op {
        Op::Abs
        | Op::Not
        | Op::ToNumber
        | Op::ToRatio
        | Op::TextLength
        | Op::Sqrt
        | Op::Exp
        | Op::Log
        | Op::Sin
        | Op::Cos
        | Op::Tan
        | Op::Asin
        | Op::Acos
        | Op::Atan => count == 1,
        Op::Round | Op::Floor | Op::Ceil => count == 1 || count == 2,
        Op::Add | Op::Sub | Op::Mod | Op::Mul | Op::Div | Op::Pow => count == 2,
        _ => false,
    }
}

/// Read both operands before reserving space for an explanation.
pub(super) fn try_step_pair<M: Storage>(
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    kind: PairKind,
    es: &[usize],
    keep: bool,
    host: &mut M,
) -> Result<Stepped, Stop> {
    let (empty, a, b) = match prim_inputs(memo, place.frame, es, false) {
        Err(p) => return Ok(Stepped::Need(p, 0)),
        Ok((empty, PrimInputs::Pair(a, b))) => (empty, a, b),
        Ok((_, PrimInputs::Outcomes(_))) => panic!("BUG: a pair has two operands"),
    };
    let reads = if keep {
        fill_places(place.frame, es, host.fresh(es.len())?)
    } else {
        empty
    };
    let out = match (a, b) {
        (Outcome::Val(x), Outcome::Val(y)) => match kind {
            PairKind::Compare(op) => try_compare_values(heap, op, x, y, host)?,
            PairKind::Arithmetic(ctx, op) => {
                try_prim_out(ctx, heap, place.frame, op, &[x, y], host)?
            }
        },
        _ => try_combined(heap, &[a, b], host)?,
    };
    Ok(Stepped::Done(reads, out))
}

/// `prim`: a strict operator (Lean `Step.prim`).
fn step_prim(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    op: crate::ir::syntax::Op,
    es: &[usize],
    keep: bool,
) -> Stepped {
    match prim_inputs(memo, place.frame, es, keep) {
        Err(p) => Stepped::Need(p, 0),
        Ok((reads, inputs)) => {
            let frame = place.frame;
            let out = match inputs {
                PrimInputs::Pair(Outcome::Val(a), Outcome::Val(b)) => {
                    prim_out(ctx, heap, frame, op, &[a, b])
                }
                PrimInputs::Pair(a, b) => strict_prim(ctx, heap, frame, op, &[a, b]),
                PrimInputs::Outcomes(os) => strict_prim(ctx, heap, frame, op, &os),
            };
            done_or_bug!(reads, out, "a primitive has a meaning for its operands")
        }
    }
}

fn strict_prim(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    op: crate::ir::syntax::Op,
    os: &[Outcome],
) -> Option<Outcome> {
    match strict(heap, os) {
        Strict::Violation(o) => Some(o),
        Strict::Values(vs) => prim_out(ctx, heap, frame, op, &vs),
    }
}

/// The strict operators of ranges (Lean `Step.range`, `lower`, `upper`, `member`).
#[derive(Clone, Copy)]
pub(super) enum StrictKind {
    Range,
    Lower,
    Upper,
    Member,
}

fn step_strict(
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    kind: StrictKind,
    es: &[usize],
) -> Stepped {
    let reads = places_of(place.frame, es);
    match gather(memo, &reads) {
        Gathered::Need(p) => Stepped::Need(p, 0),
        Gathered::Got(os) => match strict(heap, &os) {
            Strict::Violation(o) => Stepped::Done(reads, o),
            Strict::Values(vs) => match kind {
                StrictKind::Range => {
                    let out = range_out(heap, &vs);
                    done_or_bug!(reads, out, "a range has two ends")
                }
                StrictKind::Lower => {
                    let out = end_out(heap, false, &vs);
                    done_or_bug!(reads, out, "the lower end of a range")
                }
                StrictKind::Upper => {
                    let out = end_out(heap, true, &vs);
                    done_or_bug!(reads, out, "the upper end of a range")
                }
                StrictKind::Member => {
                    let out = member_out(heap, &vs);
                    done_or_bug!(reads, out, "a member test of a range")
                }
            },
        },
    }
}

/// Scan the undecided suffix without allocating a read list on each suspension.
fn junction_missing(
    heap: &Heap,
    memo: &Memo,
    frame: usize,
    absorbing: bool,
    es: &[usize],
    cursor: usize,
) -> Option<(Place, usize)> {
    let mut i = cursor;
    while i < es.len() {
        let p = Place { frame, expr: es[i] };
        match get(memo, p) {
            None => return Some((p, i)),
            Some(o) => {
                if is_bool(heap, absorbing, o) {
                    return None;
                }
            }
        }
        i += 1;
    }
    None
}

/// Assemble the full ordered reads once, including the prefix skipped on retry.
fn junction_at(
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    absorbing: bool,
    es: &[usize],
    cursor: usize,
) -> Stepped {
    match junction_missing(heap, memo, place.frame, absorbing, es, cursor) {
        Some((p, i)) => Stepped::Need(p, i),
        None => step_junction(heap, memo, place, absorbing, es),
    }
}

/// `and` and `or`: the operands are read in order up to the first that is the absorbing boolean
/// (Lean `Step.and`, `Step.or`, `GetJunction`).
pub fn step_junction(
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    absorbing: bool,
    es: &[usize],
) -> Stepped {
    match junction_reads(heap, memo, place.frame, es, absorbing) {
        Err(p) => Stepped::Need(p, 0),
        Ok((reads, os)) => Stepped::Done(reads, junction(heap, absorbing, &os)),
    }
}

pub(super) fn try_junction_at<M: Storage>(
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    absorbing: bool,
    es: &[usize],
    cursor: usize,
    host: &mut M,
) -> Result<Stepped, Stop> {
    if let Some((p, i)) = junction_missing(heap, memo, place.frame, absorbing, es, cursor) {
        return Ok(Stepped::Need(p, i));
    }
    match try_junction_reads(heap, memo, place.frame, es, absorbing, host)? {
        Err(p) => Ok(Stepped::Need(p, 0)),
        Ok((reads, os)) => {
            let outcome = try_junction(heap, absorbing, &os, host)?;
            Ok(Stepped::Done(reads, outcome))
        }
    }
}

type JunctionReads = Result<(Vec<Place>, Vec<Outcome>), Place>;

fn junction_reads(
    heap: &Heap,
    memo: &Memo,
    frame: usize,
    es: &[usize],
    absorbing: bool,
) -> JunctionReads {
    match try_junction_reads(heap, memo, frame, es, absorbing, &mut Direct) {
        Ok(result) => result,
        Err(_) => panic!("BUG: direct junction reads cannot be refused"),
    }
}

/// Record just the visited prefix, including the deciding operand.
fn try_junction_reads<M: Slot<Place> + Slot<Outcome>>(
    heap: &Heap,
    memo: &Memo,
    frame: usize,
    es: &[usize],
    absorbing: bool,
    host: &mut M,
) -> Result<JunctionReads, Stop> {
    let mut reads = Vec::new();
    let mut os = Vec::new();
    let mut decided = false;
    let mut i = 0;
    loop {
        if decided || i >= es.len() {
            return Ok(Ok((reads, os)));
        }
        let p = Place { frame, expr: es[i] };
        match get(memo, p) {
            None => return Ok(Err(p)),
            Some(o) => {
                host.store(&mut reads, p)?;
                decided = is_bool(heap, absorbing, o);
                host.store(&mut os, o)?;
            }
        }
        i += 1;
    }
}

/// `choose`: the conditions are read from the last down (Lean `Step.choose`, `Chooses`).
fn step_choose(
    heap: &Heap,
    memo: &Memo,
    place: Place,
    default: usize,
    branches: &[crate::ir::program::Branch],
    keep: bool,
) -> Stepped {
    match try_choose(heap, memo, place, default, branches, keep, &mut Direct) {
        Ok(value) => value,
        Err(_) => panic!("BUG: direct reads cannot be refused"),
    }
}

pub(super) fn try_choose<S: Slot<Place>>(
    heap: &Heap,
    memo: &Memo,
    place: Place,
    default: usize,
    branches: &[crate::ir::program::Branch],
    keep: bool,
    storage: &mut S,
) -> Result<Stepped, Stop> {
    let mut reads = Vec::new();
    let mut i = branches.len();
    while i > 0 {
        i -= 1;
        let condition = Place {
            frame: place.frame,
            expr: branches[i].condition,
        };
        match get(memo, condition) {
            None => return Ok(Stepped::Need(condition, 0)),
            Some(o) => {
                if keep {
                    storage.store(&mut reads, condition)?;
                }
                if is_bool(heap, true, o) {
                    let body = Place {
                        frame: place.frame,
                        expr: branches[i].value,
                    };
                    return Ok(match get(memo, body) {
                        None => Stepped::Need(body, 0),
                        Some(ob) => {
                            if keep {
                                storage.store(&mut reads, body)?;
                            }
                            Stepped::Done(reads, ob)
                        }
                    });
                } else if !is_bool(heap, false, o) {
                    match o {
                        Outcome::Violation(_) => return Ok(Stepped::Done(reads, o)),
                        Outcome::Val(_) => {
                            panic!("BUG: no rule applies: a condition of a choose is a boolean")
                        }
                    }
                }
            }
        }
    }
    let fallback = Place {
        frame: place.frame,
        expr: default,
    };
    Ok(match get(memo, fallback) {
        None => Stepped::Need(fallback, 0),
        Some(o) => {
            if keep {
                storage.store(&mut reads, fallback)?;
            }
            Stepped::Done(reads, o)
        }
    })
}

pub(super) enum StrictAction {
    Lookup,
    Append,
    Top,
    Interval(StrictKind),
    Primitive(crate::ir::syntax::Op),
    Stated(usize),
}

fn try_interval<M: Storage>(
    host: &mut M,
    heap: &mut Heap,
    kind: StrictKind,
    vs: &[usize],
) -> Result<Outcome, Stop> {
    match kind {
        StrictKind::Range => Ok(Outcome::Val(crate::eval::orders::try_ordered_range(
            host, heap, vs[0], vs[1],
        )?)),
        StrictKind::Lower | StrictKind::Upper => {
            match end_out(heap, matches!(kind, StrictKind::Upper), vs) {
                Some(out) => Ok(out),
                None => panic!("BUG: an endpoint requires one range"),
            }
        }
        StrictKind::Member => match crate::eval::lists::try_membership(host, heap, vs)? {
            Some(holds) => Ok(Outcome::Val(heap.try_bool(holds, host)?)),
            None => panic!("BUG: membership requires comparable operands"),
        },
    }
}

pub(super) fn try_strict_step<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    action: StrictAction,
    es: &[usize],
    host: &mut M,
) -> Result<Stepped, Stop> {
    let reads = fill_places(place.frame, es, host.fresh(es.len())?);
    try_strict_reads(ctx, heap, memo, place, action, reads, host)
}

pub(super) fn try_strict_reads<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    action: StrictAction,
    reads: Vec<Place>,
    host: &mut M,
) -> Result<Stepped, Stop> {
    match try_gather(memo, &reads, host)? {
        Gathered::Need(p) => Ok(Stepped::Need(p, 0)),
        Gathered::Got(os) => {
            let o = match try_strict(heap, &os, host)? {
                Strict::Violation(o) => o,
                Strict::Values(vs) => match action {
                    StrictAction::Lookup => {
                        crate::eval::keyed::try_lookup_out(ctx, heap, place.frame, &vs, host)?
                    }
                    StrictAction::Top => {
                        match crate::eval::lists::try_top_out(ctx, heap, place.frame, &vs, host)? {
                            Some(outcome) => outcome,
                            None => panic!("BUG: top requires a list and a number"),
                        }
                    }
                    StrictAction::Append => {
                        match crate::eval::lists::try_append_out(heap, &vs, host)? {
                            Some(outcome) => outcome,
                            None => panic!("BUG: append requires two lists"),
                        }
                    }
                    StrictAction::Interval(kind) => try_interval(host, heap, kind, &vs)?,
                    StrictAction::Stated(goal) => {
                        try_raise_stated(ctx, heap, place.frame, goal, &vs, host)?
                    }
                    StrictAction::Primitive(op) => {
                        try_prim_out(ctx, heap, place.frame, op, &vs, host)?
                    }
                },
            };
            Ok(Stepped::Done(reads, o))
        }
    }
}

/// `violate`: the program states a goal; its arguments are read as by a strict operator (Lean
/// `Step.violate`).
fn step_violate(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    goal: usize,
    es: &[usize],
) -> Stepped {
    let reads = places_of(place.frame, es);
    match gather(memo, &reads) {
        Gathered::Need(p) => Stepped::Need(p, 0),
        Gathered::Got(os) => match strict(heap, &os) {
            Strict::Violation(o) => Stepped::Done(reads, o),
            Strict::Values(vs) => {
                let o = raise(ctx, heap, place.frame, Requirement::Stated(goal, vs));
                Stepped::Done(reads, o)
            }
        },
    }
}

/// `list`: its elements are thunks in the frame; nothing is read (Lean `Step.list`).
fn step_list(heap: &mut Heap, place: Place, es: &[usize]) -> Stepped {
    match try_step_list(heap, place, es, &mut Direct) {
        Ok(value) => value,
        Err(_) => panic!("BUG: direct list construction cannot be refused"),
    }
}

pub(super) trait ListBuffer: TableBuffer<usize> {
    fn ready(&mut self, heap: &mut Heap, value: usize) -> Result<usize, Stop>;
    fn pending(&mut self, heap: &mut Heap, expr: usize, frame: usize) -> Result<usize, Stop>;
    fn list(&mut self, heap: &mut Heap, thunks: &[usize]) -> Result<usize, Stop>;
}

impl ListBuffer for Direct {
    fn ready(&mut self, heap: &mut Heap, value: usize) -> Result<usize, Stop> {
        Ok(thunk_ready(heap, value))
    }

    fn pending(&mut self, heap: &mut Heap, expr: usize, frame: usize) -> Result<usize, Stop> {
        Ok(thunk_pending(heap, expr, frame))
    }

    fn list(&mut self, heap: &mut Heap, thunks: &[usize]) -> Result<usize, Stop> {
        Ok(heap.intern(Draft::List(thunks)))
    }
}

impl<M: Storage> ListBuffer for M {
    fn ready(&mut self, heap: &mut Heap, value: usize) -> Result<usize, Stop> {
        heap.try_ready(value, self)
    }

    fn pending(&mut self, heap: &mut Heap, expr: usize, frame: usize) -> Result<usize, Stop> {
        heap.try_pending(expr, frame, self)
    }

    fn list(&mut self, heap: &mut Heap, thunks: &[usize]) -> Result<usize, Stop> {
        heap.try_list(thunks, self)
    }
}

/// Construct the list without evaluating any element.
pub(super) fn try_step_list<M: ListBuffer>(
    heap: &mut Heap,
    place: Place,
    es: &[usize],
    host: &mut M,
) -> Result<Stepped, Stop> {
    let room = host.fresh(es.len())?;
    let thunks = list_thunks(heap, place.frame, es, room, host)?;
    let v = host.list(heap, &thunks)?;
    Ok(Stepped::Done(Vec::new(), Outcome::Val(v)))
}

fn list_thunks<M: ListBuffer>(
    heap: &mut Heap,
    frame: usize,
    es: &[usize],
    mut thunks: Vec<usize>,
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let mut i = 0;
    loop {
        if i >= es.len() {
            return Ok(thunks);
        }
        let thunk = host.pending(heap, es[i], frame)?;
        thunks.push(thunk);
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::{step_choose, try_choose, try_junction_at, try_step_binder, try_step_veto};
    use crate::eval::cells::{
        frame_extend, make_frame, make_instance, thunk_pending, thunk_ready, value_bool,
    };
    use crate::eval::heap::{Draft, Heap, ReqDraft};
    use crate::eval::outcome::{same_place, Entry, Memo, Outcome, Place, Stepped};
    use crate::eval::reads::get;
    use crate::eval::storage::{Reservations, Stop};
    use crate::ir::program::Branch;

    #[test]
    fn junction_checks_every_growth_and_preserves_first_read_order() {
        let create = || {
            let mut heap = Heap::new();
            let instance = make_instance(&mut heap, 0, 0, Vec::new());
            let frame = make_frame(&mut heap, instance, Some(1));
            let mut memo = Memo::new();
            let mut inputs = Vec::new();
            let mut expected = Vec::new();
            for label in 1..=19 {
                let subject = heap.intern(Draft::Subject(0, Some(label), &[]));
                let requirement = if label == 4 {
                    ReqDraft::Present
                } else {
                    ReqDraft::Stated(label, &[])
                };
                let cause = heap.intern(Draft::Source(subject, requirement));
                expected.push(cause);
                let id = heap.intern(Draft::Violation(&[cause]));
                let place = Place { frame, expr: label };
                memo.push(Entry {
                    place,
                    outcome: Outcome::Violation(id),
                });
                inputs.extend([label, 1]);
            }
            // The final source of the first operand is read again after the last.
            let extra = heap.intern(Draft::Violation(&[expected[3], expected[0]]));
            memo.push(Entry {
                place: Place { frame, expr: 20 },
                outcome: Outcome::Violation(extra),
            });
            inputs.push(20);
            heap.cells.shrink_to_fit();
            for chunk in &mut heap.ids {
                chunk.shrink_to_fit();
            }
            (heap, memo, Place { frame, expr: 21 }, inputs, expected)
        };
        for absorbing in [false, true] {
            let (mut original, memo, root, inputs, expected) = create();
            let mut host = Reservations {
                sizes: Vec::new(),
                grants: usize::MAX,
            };
            let Ok(Stepped::Done(reads, Outcome::Violation(v))) =
                try_junction_at(&mut original, &memo, root, absorbing, &inputs, 0, &mut host)
            else {
                panic!("BUG: a junction of violations must keep their causes");
            };
            assert_eq!(original.sources_of(v), expected);
            assert_eq!(reads.iter().map(|p| p.expr).collect::<Vec<_>>(), inputs);
            assert!(reads.iter().all(|p| p.frame == root.frame));
            let requests = host.sizes;
            assert!(!requests.is_empty());
            for denied in 0..requests.len() {
                let (mut heap, memo, root, inputs, expected) = create();
                let mut host = Reservations {
                    sizes: Vec::new(),
                    grants: denied,
                };
                let before = heap.cells.len();
                assert!(matches!(
                    try_junction_at(&mut heap, &memo, root, absorbing, &inputs, 0, &mut host),
                    Err(Stop::Refused)
                ));
                assert_eq!(host.sizes, requests[..=denied]);
                assert_eq!(heap.cells.len(), before);
                host.grants = usize::MAX;
                assert!(
                    matches!(try_junction_at(&mut heap,&memo,root,absorbing,&inputs,0,&mut host),Ok(Stepped::Done(_,Outcome::Violation(id))) if id == v)
                );
                assert_eq!(heap.sources_of(v), expected);
            }
        }
    }

    #[test]
    fn a_decisive_junction_replays_only_the_visited_prefix() {
        for absorbing in [false, true] {
            let mut heap = Heap::new();
            let instance = make_instance(&mut heap, 0, 0, Vec::new());
            let frame = make_frame(&mut heap, instance, Some(7));
            let root = Place { frame, expr: 9 };
            let decisive = value_bool(&mut heap, absorbing);
            let first = value_bool(&mut heap, !absorbing);
            let mut memo = Memo::new();
            let mut host = Reservations {
                sizes: Vec::new(),
                grants: 0,
            };
            memo.push(Entry {
                place: Place { frame, expr: 4 },
                outcome: Outcome::Val(first),
            });
            let inputs = [4, 5, 6, 7, 8];
            let Ok(Stepped::Need(p, at)) =
                try_junction_at(&mut heap, &memo, root, absorbing, &inputs, 0, &mut host)
            else {
                panic!("BUG: the second operand is missing");
            };
            assert_eq!(at, 1);
            assert!(same_place(p, Place { frame, expr: 5 }));
            assert!(host.sizes.is_empty());
            memo.push(Entry {
                place: p,
                outcome: Outcome::Val(decisive),
            });
            host.grants = usize::MAX;
            let Ok(Stepped::Done(reads, Outcome::Val(id))) =
                try_junction_at(&mut heap, &memo, root, absorbing, &inputs, at, &mut host)
            else {
                panic!("BUG: the second operand settles the junction");
            };
            assert_eq!(id, decisive);
            assert_eq!(reads.iter().map(|q| q.expr).collect::<Vec<_>>(), [4, 5]);
            assert_eq!(host.sizes, [1, 1, 2, 2]);
        }
    }

    #[test]
    fn inspection_suspends_then_reads_the_final_cause_only_for_its_own_frame() {
        let mut heap = Heap::new();
        let instance = make_instance(&mut heap, 0, 0, Vec::new());
        let operand = Place {
            frame: make_frame(&mut heap, instance, Some(1)),
            expr: 0,
        };
        let other = Place {
            frame: make_frame(&mut heap, instance, Some(2)),
            expr: 0,
        };
        let subject = heap.intern(Draft::Subject(0, Some(1), &[]));
        let cause = heap.intern(Draft::Source(subject, ReqDraft::Stated(1, &[])));
        let id = heap.intern(Draft::Violation(&[cause]));
        let yes = value_bool(&mut heap, true);
        let mut memo = Memo::new();
        memo.push(Entry {
            place: other,
            outcome: Outcome::Val(yes),
        });
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: 0,
        };
        let pending = try_step_veto(&mut heap, &memo, operand, true, &mut host).unwrap();
        assert!(matches!(pending, Stepped::Need(p, 0) if same_place(p, operand)));
        assert!(host.sizes.is_empty());
        memo.push(Entry {
            place: operand,
            outcome: Outcome::Violation(id),
        });
        let plain = try_step_veto(&mut heap, &memo, operand, false, &mut host).unwrap();
        assert!(matches!(plain, Stepped::Done(rs, Outcome::Val(v)) if rs.is_empty() && v == yes));
        assert!(host.sizes.is_empty());
        let refused = try_step_veto(&mut heap, &memo, operand, true, &mut host);
        assert!(matches!(refused, Err(Stop::Refused)));
        assert_eq!(host.sizes, [1]);
        host.grants = 2;
        let kept = try_step_veto(&mut heap, &memo, operand, true, &mut host).unwrap();
        let Stepped::Done(reads, Outcome::Val(v)) = kept else {
            panic!("BUG: a final source establishes the veto");
        };
        assert_eq!(v, yes);
        assert_eq!(host.sizes, [1, 1]);
        assert_eq!(reads.len(), 1);
        assert!(same_place(reads[0], operand));
        assert!(matches!(get(&memo, reads[0]), Some(Outcome::Violation(i)) if i == id));
        assert_eq!(heap.sources_of(id), [cause]);
    }

    #[test]
    fn retaining_branches_checks_the_read_prefix_even_before_a_suspension() {
        let mut heap = Heap::new();
        let instance = make_instance(&mut heap, 0, 0, Vec::new());
        let frame = make_frame(&mut heap, instance, Some(1));
        let price = Place { frame, expr: 5 };
        let branches = [
            Branch {
                condition: 1,
                value: 2,
            },
            Branch {
                condition: 3,
                value: 4,
            },
        ];
        let no = value_bool(&mut heap, false);
        let yes = value_bool(&mut heap, true);
        let mut memo = Memo::new();
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: 0,
        };
        for (i, expr) in [3, 1, 2].into_iter().enumerate() {
            host.sizes.clear();
            host.grants = i;
            let pending = try_choose(&heap, &memo, price, 0, &branches, true, &mut host).unwrap();
            assert!(matches!(pending, Stepped::Need(p, 0) if p.expr == expr && p.frame == frame));
            assert_eq!(host.sizes, (1..=i).collect::<Vec<_>>());
            memo.push(Entry {
                place: Place { frame, expr },
                outcome: Outcome::Val(if expr == 3 { no } else { yes }),
            });
            host.sizes.clear();
            assert!(matches!(
                try_choose(&heap, &memo, price, 0, &branches, true, &mut host),
                Err(Stop::Refused)
            ));
            assert_eq!(host.sizes, (1..=i + 1).collect::<Vec<_>>());
        }
        host.sizes.clear();
        host.grants = 0;
        assert!(matches!(
            try_choose(&heap, &memo, price, 0, &branches, false, &mut host),
            Ok(Stepped::Done(reads, Outcome::Val(v))) if reads.is_empty() && v == yes
        ));
        assert!(host.sizes.is_empty());
        host.grants = 3;
        let result = try_choose(&heap, &memo, price, 0, &branches, true, &mut host).unwrap();
        let Stepped::Done(reads, Outcome::Val(v)) = result else {
            panic!("BUG: a selected branch has a memo entry");
        };
        assert_eq!(v, yes);
        assert_eq!(
            reads.iter().map(|p| (p.frame, p.expr)).collect::<Vec<_>>(),
            [(frame, 3), (frame, 1), (frame, 2)]
        );
        assert_eq!(host.sizes, [1, 2, 3]);
    }

    #[test]
    fn a_bound_row_needs_read_storage_only_for_a_resolved_pending_operand() {
        let mut heap = Heap::new();
        let instance = make_instance(&mut heap, 0, 0, Vec::new());
        let frame = make_frame(&mut heap, instance, Some(1));
        let source = Place { frame, expr: 1 };
        let yes = value_bool(&mut heap, true);
        let ready = thunk_ready(&mut heap, yes);
        let pending = thunk_pending(&mut heap, source.expr, frame);
        let first = Place {
            frame: frame_extend(&mut heap, frame, 2, ready, 1),
            expr: 3,
        };
        let second = Place {
            frame: frame_extend(&mut heap, frame, 2, pending, 2),
            expr: 3,
        };
        let mut memo = Memo::new();
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: 0,
        };
        assert!(matches!(try_step_binder(&heap, &memo, first, 0, &mut host),
            Ok(Stepped::Done(rs, Outcome::Val(v))) if rs.is_empty() && v == yes));
        assert!(
            matches!(try_step_binder(&heap, &memo, second, 0, &mut host),
            Ok(Stepped::Need(p, 0)) if same_place(p, source))
        );
        assert!(host.sizes.is_empty());
        memo.push(Entry {
            place: source,
            outcome: Outcome::Val(yes),
        });
        assert!(matches!(
            try_step_binder(&heap, &memo, second, 0, &mut host),
            Err(Stop::Refused)
        ));
        assert_eq!(host.sizes, [1]);
        host.grants = 2;
        assert!(
            matches!(try_step_binder(&heap, &memo, second, 0, &mut host),
            Ok(Stepped::Done(rs, Outcome::Val(v))) if rs.len() == 1 && same_place(rs[0],source) && v == yes)
        );
        assert_eq!(host.sizes, [1, 1]);
    }

    #[test]
    fn recovery_reads_only_the_selected_provider_and_keeps_the_primary_explanation() {
        let mut heap = Heap::new();
        let instance = make_instance(&mut heap, 0, 0, Vec::new());
        let frame = make_frame(&mut heap, instance, Some(1));
        let primary = Place { frame, expr: 0 };
        let guard = Place { frame, expr: 1 };
        let secondary = Place { frame, expr: 2 };
        let price = Place { frame, expr: 3 };
        let branches = [Branch {
            condition: guard.expr,
            value: secondary.expr,
        }];
        let first = heap.intern(Draft::Subject(0, Some(1), &[]));
        let second = heap.intern(Draft::Subject(0, Some(2), &[]));
        let missing = heap.intern(Draft::Source(first, ReqDraft::Present));
        let refused = heap.intern(Draft::Source(first, ReqDraft::Stated(1, &[])));
        let sold_out = heap.intern(Draft::Source(second, ReqDraft::Stated(2, &[])));
        let mixed = heap.intern(Draft::Violation(&[missing, refused]));
        let final_id = heap.intern(Draft::Violation(&[refused]));
        let backup = heap.intern(Draft::Violation(&[sold_out]));
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: 4,
        };
        for id in [mixed, final_id] {
            let mut memo = Memo::new();
            memo.push(Entry {
                place: primary,
                outcome: Outcome::Violation(id),
            });
            let Stepped::Done(reads, decision) =
                try_step_veto(&mut heap, &memo, primary, true, &mut host).unwrap()
            else {
                panic!("BUG: the memo already has the primary price");
            };
            assert_eq!(reads.len(), 1);
            assert!(same_place(reads[0], primary));
            memo.push(Entry {
                place: guard,
                outcome: decision,
            });
            let chosen = step_choose(&heap, &memo, price, primary.expr, &branches, true);
            if id == mixed {
                assert!(matches!(chosen, Stepped::Done(rs, Outcome::Violation(v))
                    if rs.len() == 1 && same_place(rs[0], guard) && v == mixed));
            } else {
                assert!(matches!(chosen, Stepped::Need(p, 0) if same_place(p, secondary)));
            }
            memo.push(Entry {
                place: secondary,
                outcome: Outcome::Violation(backup),
            });
            let Stepped::Done(route, Outcome::Violation(v)) =
                step_choose(&heap, &memo, price, primary.expr, &branches, true)
            else {
                panic!("BUG: neither provider can give a price");
            };
            assert!(same_place(route[0], guard));
            if id == mixed {
                assert_eq!(route.len(), 1);
                assert_eq!(heap.sources_of(v), [missing, refused]);
            } else {
                assert_eq!(route.len(), 2);
                assert!(same_place(route[1], secondary));
                assert_eq!(heap.sources_of(v), [sold_out]);
            }
            assert!(matches!(get(&memo, reads[0]), Some(Outcome::Violation(v)) if v == id));
            let mut replay = Reservations {
                sizes: Vec::new(),
                grants: 1,
            };
            let cells = heap.cells.len();
            let Stepped::Done(again, repeated) =
                try_step_veto(&mut heap, &memo, primary, true, &mut replay).unwrap()
            else {
                panic!("BUG: a recorded inspection must replay");
            };
            assert_eq!(heap.cells.len(), cells);
            assert_eq!(replay.sizes, [1]);
            assert_eq!(again.len(), 1);
            assert!(same_place(again[0], primary));
            match decision {
                Outcome::Val(expected) => {
                    assert!(matches!(repeated, Outcome::Val(value) if value == expected));
                }
                Outcome::Violation(expected) => {
                    assert!(matches!(repeated, Outcome::Violation(value) if value == expected));
                }
            }
        }
    }
}
