//! The pure combinators of outcomes: Lean `Sources.dedup`, `Outcome.combined`, `strict`, `junction`,
//! `Ctx.subject`, `Ctx.raise`, `Cause.requirement` and `primOut`. A source is the id of a
//! source cell; two sources are equal when their ids are.

use crate::eval::cells::{
    frame_enclosing, frame_instance, frame_owner, instance_definition, instance_path,
    is_bool_value, try_enclosing, try_operand_of, try_value_of_operand, value_bool, OperandBuffer,
};
use crate::eval::context::Ctx;
use crate::eval::heap::{req_draft, Cell, Draft, Heap, Req, Requirement};
use crate::eval::outcome::Outcome;
use crate::eval::storage::{Stop, Storage};
use crate::eval::table::{IndexBuffer, KeyTable};
use crate::ir::syntax::{Op, Ty};
use crate::plan::occurrences::Direct;
use crate::plan::premises::TableBuffer;
use crate::plan::types::{copied, copy_slice};
use crate::primitives::{text, texts, try_binary, try_unary, Applied, Cause};

/// The sources of an outcome: none for a value.
fn sources_of(heap: &Heap, o: Outcome) -> &[usize] {
    match o {
        Outcome::Val(_) => &[],
        Outcome::Violation(v) => heap.sources_of(v),
    }
}

/// Keep each source at its first occurrence, across all operands.
pub(super) fn merge_sources<M: IndexBuffer>(
    all: &mut Vec<usize>,
    seen: &mut KeyTable,
    sources: &[usize],
    host: &mut M,
) -> Result<(), Stop> {
    let mut i = 0;
    loop {
        if i >= sources.len() {
            return Ok(());
        }
        let id = sources[i];
        if host.remember(seen, (id, 0, 0), 0)? {
            host.store(all, id)?;
        }
        i += 1;
    }
}

fn try_sources<M: IndexBuffer>(
    heap: &Heap,
    os: &[Outcome],
    host: &mut M,
) -> Result<Vec<usize>, Stop> {
    let mut all = Vec::new();
    let mut seen = host.index()?;
    let mut i = 0;
    loop {
        if i >= os.len() {
            return Ok(all);
        }
        merge_sources(&mut all, &mut seen, sources_of(heap, os[i]), host)?;
        i += 1;
    }
}

/// Lean `Sources.dedup (os.flatMap Outcome.sources)`.
fn all_sources(heap: &Heap, os: &[Outcome]) -> Vec<usize> {
    match try_sources(heap, os, &mut Direct) {
        Ok(sources) => sources,
        Err(_) => panic!("BUG: direct source collection cannot be refused"),
    }
}

/// The violation of some sources, when there is one: Lean `violationOf`. The sources are
/// interned as one violation cell.
pub fn violation_of(heap: &mut Heap, sources: &[usize]) -> Option<Outcome> {
    if sources.is_empty() {
        None
    } else {
        Some(Outcome::Violation(heap.intern(Draft::Violation(sources))))
    }
}

/// The violation of the operands: every source they hold, in the order of first read, without
/// duplicates; none when every operand is a value: Lean `Outcome.combined`.
pub fn combined(heap: &mut Heap, os: &[Outcome]) -> Option<Outcome> {
    let all = all_sources(heap, os);
    violation_of(heap, &all)
}

/// A violation has a `present` source (`Outcome.HasPresent`).
fn has_present(heap: &Heap, violation: usize) -> bool {
    let sources = heap.sources_of(violation);
    let mut found = false;
    let mut i = 0;
    while !found && i < sources.len() {
        match &heap.cells[sources[i]] {
            Cell::Source(_, r) => found = matches!(r, Req::Present),
            _ => panic!("BUG: a source id is a source cell"),
        }
        i += 1;
    }
    found
}

/// A value settles the comparison without forcing its elements or members.
/// Any missing source leaves the whole comparison unresolved.
pub fn veto_status(heap: &Heap, o: Outcome) -> Option<bool> {
    match o {
        Outcome::Val(_) => Some(false),
        Outcome::Violation(v) => {
            if has_present(heap, v) {
                None
            } else {
                Some(true)
            }
        }
    }
}

/// Inspect the operand already read by the caller. An unresolved comparison
/// reuses the original violation cell, including the order of its sources.
pub fn try_inspect_veto<M: Storage>(
    heap: &mut Heap,
    o: Outcome,
    host: &mut M,
) -> Result<Outcome, Stop> {
    match veto_status(heap, o) {
        None => Ok(o),
        Some(b) => Ok(Outcome::Val(heap.try_bool(b, host)?)),
    }
}

/// Whether the outcome is a value.
pub fn is_val(o: &Outcome) -> bool {
    matches!(o, Outcome::Val(_))
}

/// Whether every outcome is a value.
pub fn all_val(os: &[Outcome]) -> bool {
    let mut all = true;
    let mut i = 0;
    while all && i < os.len() {
        all = is_val(&os[i]);
        i += 1;
    }
    all
}

/// Whether the outcome is the value `true` or the value `false`: Lean `Outcome.IsBool`.
pub fn is_bool(heap: &Heap, b: bool, o: Outcome) -> bool {
    match o {
        Outcome::Val(v) => is_bool_value(heap, v, b),
        Outcome::Violation(_) => false,
    }
}

/// What a strict operator reads: the values of the operands when every operand is one, or
/// else the violation of the operands.
pub enum Strict {
    Values(Vec<usize>),
    Violation(Outcome),
}

fn values_of(os: &[Outcome], mut values: Vec<usize>) -> Vec<usize> {
    let mut i = 0;
    while i < os.len() {
        match &os[i] {
            Outcome::Val(v) => values.push(*v),
            Outcome::Violation(_) => panic!("BUG: every operand is a value"),
        }
        i += 1;
    }
    values
}

pub(super) fn try_strict<M: Storage>(
    heap: &mut Heap,
    os: &[Outcome],
    host: &mut M,
) -> Result<Strict, Stop> {
    if all_val(os) {
        let values = host.fresh(os.len())?;
        Ok(Strict::Values(values_of(os, values)))
    } else {
        Ok(Strict::Violation(try_combined(heap, os, host)?))
    }
}

/// The operands of a strict operator: Lean `strict os f`, before `f`.
pub fn strict(heap: &mut Heap, os: &[Outcome]) -> Strict {
    if all_val(os) {
        Strict::Values(values_of(os, Vec::new()))
    } else {
        match combined(heap, os) {
            Some(o) => Strict::Violation(o),
            None => panic!("BUG: an operand that is no value has a source"),
        }
    }
}

/// The first absorbing Boolean settles a junction even with missing operands.
fn junction_value(heap: &Heap, absorbing: bool, os: &[Outcome]) -> Option<bool> {
    let mut absorbed = false;
    let mut i = 0;
    while !absorbed && i < os.len() {
        absorbed = is_bool(heap, absorbing, os[i]);
        i += 1;
    }
    if absorbed {
        Some(absorbing)
    } else if all_val(os) {
        Some(!absorbing)
    } else {
        None
    }
}

pub fn junction(heap: &mut Heap, absorbing: bool, os: &[Outcome]) -> Outcome {
    match junction_value(heap, absorbing, os) {
        Some(b) => Outcome::Val(value_bool(heap, b)),
        None => match combined(heap, os) {
            Some(o) => o,
            None => panic!("BUG: an operand that is no value has a source"),
        },
    }
}

pub(super) fn try_junction<M: Storage>(
    heap: &mut Heap,
    absorbing: bool,
    os: &[Outcome],
    host: &mut M,
) -> Result<Outcome, Stop> {
    match junction_value(heap, absorbing, os) {
        Some(b) => Ok(Outcome::Val(heap.try_bool(b, host)?)),
        None => try_combined(heap, os, host),
    }
}

fn sole_violation(os: &[Outcome]) -> Option<usize> {
    let mut found = None;
    let mut multiple = false;
    let mut i = 0;
    while !multiple && i < os.len() {
        if let Outcome::Violation(id) = &os[i] {
            multiple = found.is_some();
            found = Some(*id);
        }
        i += 1;
    }
    if multiple {
        None
    } else {
        found
    }
}

/// Increasing IDs certify uniqueness without a scratch index. Other
/// orders still use the first-occurrence merge, never a reorder.
fn increasing_sources(ids: &[usize]) -> bool {
    let mut ordered = !ids.is_empty();
    let mut i = 1;
    while ordered && i < ids.len() {
        ordered = ids[i - 1] < ids[i];
        i += 1;
    }
    ordered
}

pub(super) fn try_combined<M: Storage>(
    heap: &mut Heap,
    os: &[Outcome],
    host: &mut M,
) -> Result<Outcome, Stop> {
    if let Some(id) = sole_violation(os) {
        if increasing_sources(heap.sources_of(id)) {
            return Ok(Outcome::Violation(id));
        }
    }
    let sources = try_sources(heap, os, host)?;
    if sources.is_empty() {
        panic!("BUG: an operand that is no value has a source");
    }
    Ok(Outcome::Violation(heap.try_violation(&sources, host)?))
}

fn subject_owner(ctx: Ctx, heap: &Heap, frame: usize) -> (usize, Option<usize>) {
    let instance = frame_instance(heap, frame);
    let path = instance_path(heap, instance);
    let definition = instance_definition(heap, instance);
    let member = match frame_owner(heap, frame) {
        None => None,
        Some(l) => ctx.about(definition, l),
    };
    (path, member)
}

pub(super) fn try_subject<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    host: &mut M,
) -> Result<usize, Stop> {
    let (path, member) = subject_owner(ctx, heap, frame);
    let enclosing = try_enclosing(heap, frame, Vec::new(), host)?;
    heap.try_subject(path, member, &enclosing, host)
}

pub(super) fn try_raise_scale<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    measure: usize,
    unit: usize,
    value: &crate::math::rationals::Rational,
    host: &mut M,
) -> Result<Outcome, Stop> {
    let owner = try_subject(ctx, heap, frame, host)?;
    let source = heap.try_scale_positive(owner, measure, unit, value, host)?;
    Ok(Outcome::Violation(heap.try_violation(&[source], host)?))
}

pub(super) fn try_raise_limit<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    op: Op,
    host: &mut M,
) -> Result<Outcome, Stop> {
    let owner = try_subject(ctx, heap, frame, host)?;
    let source = heap.try_exact_limit(owner, op, host)?;
    Ok(Outcome::Violation(heap.try_violation(&[source], host)?))
}

pub(super) fn try_raise_count<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    value: usize,
    host: &mut M,
) -> Result<Outcome, Stop> {
    let owner = try_subject(ctx, heap, frame, host)?;
    let source = heap.try_count_whole(owner, value, host)?;
    Ok(Outcome::Violation(heap.try_violation(&[source], host)?))
}

pub(super) fn try_raise_shape<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    expected: &Ty,
    host: &mut M,
) -> Result<Outcome, Stop> {
    let owner = try_subject(ctx, heap, frame, host)?;
    let source = heap.try_shape(owner, expected, host)?;
    Ok(Outcome::Violation(heap.try_violation(&[source], host)?))
}

pub(super) fn try_raise_present<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    host: &mut M,
) -> Result<Outcome, Stop> {
    let owner = try_subject(ctx, heap, frame, host)?;
    let source = heap.try_present(owner, host)?;
    Ok(Outcome::Violation(heap.try_violation(&[source], host)?))
}

pub(super) fn try_raise_empty<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    host: &mut M,
) -> Result<Outcome, Stop> {
    let owner = try_subject(ctx, heap, frame, host)?;
    let source = heap.try_list_not_empty(owner, host)?;
    Ok(Outcome::Violation(heap.try_violation(&[source], host)?))
}

pub(super) fn try_raise_match<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    keys: &[usize],
    host: &mut M,
) -> Result<Outcome, Stop> {
    let owner = try_subject(ctx, heap, frame, host)?;
    let source = heap.try_match(owner, keys, host)?;
    Ok(Outcome::Violation(heap.try_violation(&[source], host)?))
}

pub(super) fn try_raise_stated<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    goal: usize,
    values: &[usize],
    host: &mut M,
) -> Result<Outcome, Stop> {
    let owner = try_subject(ctx, heap, frame, host)?;
    let source = heap.try_stated(owner, goal, values, host)?;
    Ok(Outcome::Violation(heap.try_violation(&[source], host)?))
}

/// The subject of a violation raised at a place in a frame: Lean `Ctx.subject`.
pub fn subject(ctx: Ctx, heap: &mut Heap, frame: usize) -> usize {
    let (path, member) = subject_owner(ctx, heap, frame);
    let enclosing = frame_enclosing(heap, frame);
    heap.intern(Draft::Subject(path, member, &enclosing))
}

/// The id of the source of a requirement raised in a frame.
pub fn source(ctx: Ctx, heap: &mut Heap, frame: usize, requirement: Requirement) -> usize {
    let s = subject(ctx, heap, frame);
    heap.intern(Draft::Source(s, req_draft(&requirement)))
}

/// The violation that a rule raises: one source, about the member of the frame: Lean
/// `Ctx.raise`.
pub fn raise(ctx: Ctx, heap: &mut Heap, frame: usize, requirement: Requirement) -> Outcome {
    let s = source(ctx, heap, frame, requirement);
    Outcome::Violation(heap.intern(Draft::Violation(&[s])))
}

/// The requirement that the primitive's cause is, for an operator and its operand
/// values: Lean `Cause.requirement`.
pub fn cause_requirement(heap: &mut Heap, op: Op, vs: &[usize], cause: Cause) -> Requirement {
    copied(try_cause_requirement(heap, op, vs, cause, &mut Direct))
}

pub(super) fn try_cause_requirement<M: OperandBuffer + TableBuffer<usize>>(
    heap: &mut Heap,
    op: Op,
    vs: &[usize],
    cause: Cause,
    host: &mut M,
) -> Result<Requirement, Stop> {
    Ok(match cause {
        Cause::BeyondExact => Requirement::WithinExactLimit(op),
        Cause::DivisionByZero => Requirement::DivisorNotZero,
        Cause::StepNotPositive(step) => {
            Requirement::StepPositive(try_value_of_operand(heap, step, host)?)
        }
        Cause::OutsideDomain => Requirement::InsideDomain(op, copy_slice(vs, host)?),
        Cause::PrecisionNotEnough => Requirement::PrecisionEnough(op, copy_slice(vs, host)?),
    })
}

/// What a primitive gives as the value that is the result, or the requirement that it fails:
/// Lean `Op.apply`, none when the primitive has no meaning for the values.
pub enum Primitive {
    Value(usize),
    Fails(Requirement),
    Undefined,
}

/// A primitive applied to values: Lean `Op.apply`, none when a value is no operand.
pub fn applied_to(heap: &Heap, op: Op, vs: &[usize]) -> Applied {
    copied(try_applied_to(heap, op, vs, &mut Direct))
}

pub(super) fn try_applied_to<M: TableBuffer<u32> + TableBuffer<(usize, i64)>>(
    heap: &Heap,
    op: Op,
    vs: &[usize],
    host: &mut M,
) -> Result<Applied, Stop> {
    if vs.len() == 1 {
        if let Cell::Text(span) = heap.cells[vs[0]] {
            return Ok(text(op, heap.words_of(span)));
        }
        return match try_operand_of(heap, vs[0], host)? {
            Some(a) => try_unary(host, op, &a),
            None => Ok(Applied::Undefined),
        };
    }
    if vs.len() != 2 {
        return Ok(Applied::Undefined);
    }
    if let (Cell::Text(a), Cell::Text(b)) = (&heap.cells[vs[0]], &heap.cells[vs[1]]) {
        return Ok(texts(op, heap.words_of(*a), heap.words_of(*b)));
    }
    try_read_pair(heap, op, vs[0], vs[1], host)
}

fn try_read_pair<M: TableBuffer<u32> + TableBuffer<(usize, i64)>>(
    heap: &Heap,
    op: Op,
    left: usize,
    right: usize,
    host: &mut M,
) -> Result<Applied, Stop> {
    let a = match try_operand_of(heap, left, host)? {
        Some(x) => x,
        None => return Ok(Applied::Undefined),
    };
    match try_operand_of(heap, right, host)? {
        Some(b) => try_binary(host, op, &a, &b),
        None => Ok(Applied::Undefined),
    }
}

/// Apply a primitive to values: Lean `Op.apply` with `Cause.requirement`.
pub fn apply_primitive(heap: &mut Heap, op: Op, vs: &[usize]) -> Primitive {
    copied(try_apply_primitive(heap, op, vs, &mut Direct))
}

fn try_apply_primitive<M: OperandBuffer + TableBuffer<(usize, i64)> + TableBuffer<usize>>(
    heap: &mut Heap,
    op: Op,
    vs: &[usize],
    host: &mut M,
) -> Result<Primitive, Stop> {
    Ok(match try_applied_to(heap, op, vs, host)? {
        Applied::Done(x) => Primitive::Value(try_value_of_operand(heap, x, host)?),
        Applied::Fault(cause) => {
            Primitive::Fails(try_cause_requirement(heap, op, vs, cause, host)?)
        }
        Applied::Undefined => Primitive::Undefined,
    })
}

pub(super) fn try_raise_primitive<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    req: &Requirement,
    host: &mut M,
) -> Result<Outcome, Stop> {
    let owner = try_subject(ctx, heap, frame, host)?;
    let source = heap.try_primitive_source(owner, req, host)?;
    Ok(Outcome::Violation(heap.try_violation(&[source], host)?))
}

pub(super) fn try_prim_out<M: Storage>(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    op: Op,
    vs: &[usize],
    host: &mut M,
) -> Result<Outcome, Stop> {
    match try_apply_primitive(heap, op, vs, host)? {
        Primitive::Value(v) => Ok(Outcome::Val(v)),
        Primitive::Fails(req) => try_raise_primitive(ctx, heap, frame, &req, host),
        Primitive::Undefined => panic!("BUG: a primitive has a meaning for its operands"),
    }
}

/// What a primitive gives, as an outcome in a frame: Lean `primOut`. None where it has no
/// meaning, which a typed program never reaches.
pub fn prim_out(ctx: Ctx, heap: &mut Heap, frame: usize, op: Op, vs: &[usize]) -> Option<Outcome> {
    match apply_primitive(heap, op, vs) {
        Primitive::Value(v) => Some(Outcome::Val(v)),
        Primitive::Fails(req) => Some(raise(ctx, heap, frame, req)),
        Primitive::Undefined => None,
    }
}

/// A copy of the outcomes.
pub fn copy_outcomes(os: &[Outcome]) -> Vec<Outcome> {
    let mut copy = Vec::new();
    let mut i = 0;
    while i < os.len() {
        copy.push(os[i]);
        i += 1;
    }
    copy
}

#[cfg(test)]
mod tests {
    use super::{
        apply_primitive, junction, merge_sources, strict, try_combined, try_inspect_veto,
        veto_status, Primitive, Strict,
    };
    use crate::eval::cells::{
        make_frame, make_instance, thunk_pending, value_bool, value_inst, value_list,
    };
    use crate::eval::heap::{Draft, Heap, ReqDraft};
    use crate::eval::outcome::Outcome;
    use crate::eval::storage::{Reservations, Stop};
    use crate::ir::syntax::Op;

    #[test]
    fn one_ordered_violation_needs_no_storage_among_values() {
        let mut heap = Heap::new();
        let subject = heap.intern(Draft::Subject(0, Some(1), &[]));
        let missing = heap.intern(Draft::Source(subject, ReqDraft::Present));
        let domain = heap.intern(Draft::Source(subject, ReqDraft::DivisorNotZero));
        let value = Outcome::Val(value_bool(&mut heap, true));
        let mut host = Reservations {
            sizes: vec![13],
            grants: 1,
        };
        for causes in [&[missing][..], &[domain], &[missing, domain]] {
            let id = heap.intern(Draft::Violation(causes));
            let bad = Outcome::Violation(id);
            let before = heap.cells.len();
            for operands in [
                [bad, value, value],
                [value, bad, value],
                [value, value, bad],
            ] {
                let answer = try_combined(&mut heap, &operands, &mut host).unwrap();
                assert!(matches!(answer, Outcome::Violation(v) if v == id));
                assert_eq!(heap.sources_of(id), causes);
                assert_eq!(heap.cells.len(), before);
                assert_eq!(host.sizes, [13]);
            }
        }
    }

    #[test]
    fn unordered_and_repeated_causes_keep_first_read_order_on_retry() {
        for order in [[0, 0].as_slice(), &[0, 1], &[0]] {
            Reservations::check_prefixes(|host| {
                let mut heap = Heap::new();
                let subject = heap.intern(Draft::Subject(0, Some(1), &[]));
                let missing = heap.intern(Draft::Source(subject, ReqDraft::Present));
                let domain = heap.intern(Draft::Source(subject, ReqDraft::DivisorNotZero));
                let bad = Outcome::Violation(heap.intern(Draft::Violation(&[domain, missing])));
                let more = Outcome::Violation(heap.intern(Draft::Violation(&[missing])));
                let operands: Vec<_> = order.iter().map(|&i| [bad, more][i]).collect();
                let result = try_combined(&mut heap, &operands, host)?;
                let Outcome::Violation(id) = result else {
                    panic!("a violation must propagate")
                };
                assert_eq!(heap.sources_of(id), [domain, missing]);
                Ok(())
            });
        }
    }

    #[test]
    fn unresolved_veto_reuses_the_complete_operand_without_storage() {
        let mut heap = Heap::new();
        let subject = heap.intern(Draft::Subject(0, Some(1), &[]));
        let missing = heap.intern(Draft::Source(subject, ReqDraft::Present));
        let domain = heap.intern(Draft::Source(subject, ReqDraft::DivisorNotZero));
        let stated = heap.intern(Draft::Source(subject, ReqDraft::Stated(2, &[])));
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: 0,
        };
        for sources in [
            &[missing][..],
            &[domain, missing, stated],
            &[missing, stated],
            &[domain, stated, missing],
        ] {
            let id = heap.intern(Draft::Violation(sources));
            let count = heap.cells.len();
            let operand = Outcome::Violation(id);
            assert_eq!(veto_status(&heap, operand), None);
            let inspected = try_inspect_veto(&mut heap, operand, &mut host).unwrap();
            assert!(matches!(inspected, Outcome::Violation(v) if v == id));
            assert_eq!(heap.sources_of(id), sources);
            assert_eq!(heap.cells.len(), count);
        }
        let yes = value_bool(&mut heap, true);
        let no = value_bool(&mut heap, false);
        for sources in [&[stated][..], &[domain], &[domain, stated]] {
            let id = heap.intern(Draft::Violation(sources));
            let operand = Outcome::Violation(id);
            assert_eq!(veto_status(&heap, operand), Some(true));
            let inspected = try_inspect_veto(&mut heap, operand, &mut host).unwrap();
            assert!(matches!(inspected, Outcome::Val(v) if v == yes));
            assert_eq!(heap.sources_of(id), sources);
            let twice = try_inspect_veto(&mut heap, inspected, &mut host).unwrap();
            assert!(matches!(twice, Outcome::Val(v) if v == no));
        }
        assert!(host.sizes.is_empty());
    }

    #[test]
    fn missing_approval_cannot_establish_a_veto_before_a_decisive_boolean() {
        let mut heap = Heap::new();
        let approval = heap.intern(Draft::Subject(0, Some(1), &[]));
        let prohibition = heap.intern(Draft::Subject(0, Some(2), &[]));
        let missing = heap.intern(Draft::Source(approval, ReqDraft::Present));
        let final_cause = heap.intern(Draft::Source(prohibition, ReqDraft::Stated(2, &[])));
        let open = Outcome::Violation(heap.intern(Draft::Violation(&[missing])));
        let prohibited = Outcome::Violation(heap.intern(Draft::Violation(&[final_cause])));
        let yes = value_bool(&mut heap, true);
        let no = value_bool(&mut heap, false);
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: 0,
        };
        for absorbing in [false, true] {
            let undecided = junction(&mut heap, absorbing, &[open, prohibited]);
            let Outcome::Violation(id) = undecided else {
                panic!("BUG: a missing approval leaves the junction unresolved");
            };
            assert_eq!(heap.sources_of(id), [missing, final_cause]);
            let inspected = try_inspect_veto(&mut heap, undecided, &mut host).unwrap();
            assert!(matches!(inspected, Outcome::Violation(v) if v == id));
            assert!(
                matches!(strict(&mut heap, &[inspected]), Strict::Violation(Outcome::Violation(v)) if v == id)
            );
            for supplied in [false, true] {
                let input = Outcome::Val(if supplied { yes } else { no });
                let answer = junction(&mut heap, absorbing, &[input, prohibited]);
                let inspected = try_inspect_veto(&mut heap, answer, &mut host).unwrap();
                let expected = supplied != absorbing;
                assert!(
                    matches!(inspected, Outcome::Val(v) if v == (if expected { yes } else { no }))
                );
                let Strict::Values(values) = strict(&mut heap, &[inspected]) else {
                    panic!("BUG: a settled comparison gives a Boolean");
                };
                let negated = apply_primitive(&mut heap, Op::Not, &values);
                assert!(
                    matches!(negated, Primitive::Value(v) if v == (if expected { no } else { yes }))
                );
            }
        }
        assert!(host.sizes.is_empty());
    }

    #[test]
    fn veto_inspects_a_value_without_forcing_a_member_or_a_list_element() {
        let mut heap = Heap::new();
        let no = value_bool(&mut heap, false);
        let instance = make_instance(&mut heap, 0, 0, Vec::new());
        let frame = make_frame(&mut heap, instance, Some(0));
        let pending = thunk_pending(&mut heap, 0, frame);
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: 0,
        };
        for id in [
            no,
            value_inst(&mut heap, instance),
            value_list(&mut heap, Vec::new()),
            value_list(&mut heap, vec![pending]),
        ] {
            let input = Outcome::Val(id);
            let count = heap.cells.len();
            let inspected = try_inspect_veto(&mut heap, input, &mut host).unwrap();
            assert!(matches!(inspected, Outcome::Val(v) if v == no));
            assert_eq!(heap.cells.len(), count);
        }
        assert!(host.sizes.is_empty());
    }

    #[test]
    fn veto_stops_before_publishing_a_boolean_if_cell_or_index_growth_is_refused() {
        for grants in [0, 1, 2] {
            let mut heap = Heap::new();
            let subject = heap.intern(Draft::Subject(0, Some(1), &[]));
            let cause = heap.intern(Draft::Source(subject, ReqDraft::DivisorNotZero));
            let id = heap.intern(Draft::Violation(&[cause]));
            while heap.cells.len() < heap.index.slots.len() / 2 {
                heap.intern(Draft::Subject(0, Some(heap.cells.len()), &[]));
            }
            heap.cells.shrink_to_fit();
            let count = heap.cells.len();
            let slots = heap.index.slots.clone();
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let answer = try_inspect_veto(&mut heap, Outcome::Violation(id), &mut host);
            assert_eq!(heap.sources_of(id), [cause]);
            let required = [count + 1, 2 * slots.len()];
            assert_eq!(host.sizes, required[..(grants + 1).min(2)]);
            if grants < 2 {
                assert!(matches!(answer, Err(Stop::Refused)));
                assert_eq!(heap.cells.len(), count);
                assert_eq!(heap.index.slots, slots);
            } else {
                assert!(matches!(answer, Ok(Outcome::Val(v)) if v == count));
                assert_eq!(heap.cells.len(), count + 1);
                assert_eq!(value_bool(&mut heap, true), count);
            }
        }
    }

    fn dedup(sources: &[usize]) -> Vec<usize> {
        let mut kept = Vec::new();
        let mut seen = crate::eval::table::KeyTable::new();
        merge_sources(
            &mut kept,
            &mut seen,
            sources,
            &mut crate::plan::occurrences::Direct,
        )
        .expect("BUG: direct source collection cannot be refused");
        kept
    }

    /// Reference order by linear search among the retained sources.
    fn dedup_by_search(sources: &[usize]) -> Vec<usize> {
        let mut kept: Vec<usize> = Vec::new();
        let mut i = 0;
        while i < sources.len() {
            let mut there = false;
            let mut j = 0;
            while !there && j < kept.len() {
                there = kept[j] == sources[i];
                j += 1;
            }
            if !there {
                kept.push(sources[i]);
            }
            i += 1;
        }
        kept
    }

    #[test]
    fn dedup_through_a_table_keeps_the_order_of_first_read() {
        let mut seed: u64 = 88172645463325252;
        let mut trial = 0;
        while trial < 2000 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let n = (seed % 60) as usize;
            let range = 1 + (seed >> 20) % 40;
            let mut sources = Vec::new();
            let mut i = 0;
            while i < n {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                sources.push((seed % range) as usize);
                i += 1;
            }
            assert_eq!(dedup(&sources), dedup_by_search(&sources));
            trial += 1;
        }
    }
}
