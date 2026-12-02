//! The pure combinators of outcomes: Lean `Sources.dedup`,
//! `Sources.needed`, `Sources.mayYet`, `Outcome.needed`, `Outcome.mayYet`, `strict`, `junction`,
//! `Ctx.subject`, `Ctx.raise`, `Cause.requirement` and `primOut`. A source is the id of a
//! source cell; two sources are equal when their ids are.

use crate::eval::cells::{
    frame_enclosing, frame_instance, frame_owner, instance_definition, instance_path,
    is_bool_value, operand_of, value_bool, value_of_operand,
};
use crate::eval::context::Ctx;
use crate::eval::copies::{copy_ids, copy_outcome, copy_req, one_id};
use crate::eval::heap::{Cell, Heap, Req};
use crate::eval::outcome::Outcome;
use crate::ir::syntax::Op;
use crate::primitives::{apply, Applied, Cause, Operand};

/// Whether a source is final: its requirement is not `present`: Lean `Source.IsFinal`.
pub fn is_final(heap: &Heap, source: usize) -> bool {
    match &heap.cells[source] {
        Cell::Source(_, Req::Present) => false,
        Cell::Source(_, _) => true,
        _ => panic!("BUG: a source id is a source"),
    }
}

/// The sources of an outcome: none for a value.
fn sources_of(o: &Outcome) -> &[usize] {
    match o {
        Outcome::Val(_) => &[],
        Outcome::Violation(sources) => sources,
    }
}

/// Whether a list of numbers has a number.
fn has(ids: &[usize], id: usize) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < ids.len() {
        found = ids[i] == id;
        i += 1;
    }
    found
}

/// The sources in the order of first read, without duplicates: Lean `Sources.dedup`.
pub fn dedup(sources: &[usize]) -> Vec<usize> {
    let mut kept = Vec::new();
    let mut i = 0;
    while i < sources.len() {
        if !has(&kept, sources[i]) {
            kept.push(sources[i]);
        }
        i += 1;
    }
    kept
}

/// The sources of some outcomes, in the order of first read, without duplicates: Lean
/// `Sources.dedup (os.flatMap Outcome.sources)`. A source is added when it is not there, so the
/// list is never longer than the number of sources of the heap.
fn all_sources(os: &[Outcome]) -> Vec<usize> {
    let mut all = Vec::new();
    let mut i = 0;
    while i < os.len() {
        let ss = sources_of(&os[i]);
        let mut j = 0;
        while j < ss.len() {
            if !has(&all, ss[j]) {
                all.push(ss[j]);
            }
            j += 1;
        }
        i += 1;
    }
    all
}

/// The sources that are final, or those that are not.
fn sources_with_finality(heap: &Heap, sources: &[usize], finality: bool) -> Vec<usize> {
    let mut kept = Vec::new();
    let mut i = 0;
    while i < sources.len() {
        if is_final(heap, sources[i]) == finality {
            kept.push(sources[i]);
        }
        i += 1;
    }
    kept
}

/// Whether some source is final, or some is not.
fn some_source_with_finality(heap: &Heap, sources: &[usize], finality: bool) -> bool {
    let mut found = false;
    let mut i = 0;
    while !found && i < sources.len() {
        found = is_final(heap, sources[i]) == finality;
        i += 1;
    }
    found
}

/// The sources that the rule "all needed" gives: the final ones if there are any,
/// otherwise all: Lean `Sources.needed`.
pub fn sources_needed(heap: &Heap, sources: &[usize]) -> Vec<usize> {
    if some_source_with_finality(heap, sources, true) {
        sources_with_finality(heap, sources, true)
    } else {
        copy_ids(sources)
    }
}

/// The sources that the rule "any may settle" gives: the `present` ones if there are any,
/// otherwise all: Lean `Sources.mayYet`.
pub fn sources_may_yet(heap: &Heap, sources: &[usize]) -> Vec<usize> {
    if some_source_with_finality(heap, sources, false) {
        sources_with_finality(heap, sources, false)
    } else {
        copy_ids(sources)
    }
}

/// The violation of some sources, when there is one: Lean `violationOf`.
pub fn violation_of(sources: Vec<usize>) -> Option<Outcome> {
    if sources.is_empty() {
        None
    } else {
        Some(Outcome::Violation(sources))
    }
}

/// The violation of the operands that have none, by "all needed": Lean `Outcome.needed`.
pub fn needed(heap: &Heap, os: &[Outcome]) -> Option<Outcome> {
    let all = all_sources(os);
    violation_of(sources_needed(heap, &all))
}

/// The violation of the operands, by "any may settle": Lean `Outcome.mayYet`.
pub fn may_yet(heap: &Heap, os: &[Outcome]) -> Option<Outcome> {
    let all = all_sources(os);
    violation_of(sources_may_yet(heap, &all))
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
pub fn is_bool(heap: &Heap, b: bool, o: &Outcome) -> bool {
    match o {
        Outcome::Val(v) => is_bool_value(heap, *v, b),
        Outcome::Violation(_) => false,
    }
}

/// What a strict operator reads: the values of the operands when every operand is one, or
/// else the violation of the operands that are, by "all needed".
pub enum Strict {
    Values(Vec<usize>),
    Violation(Outcome),
}

/// The operands of a strict operator: Lean `strict os f`, before `f`.
pub fn strict(heap: &Heap, os: &[Outcome]) -> Strict {
    if all_val(os) {
        let mut values = Vec::new();
        let mut i = 0;
        while i < os.len() {
            match &os[i] {
                Outcome::Val(v) => values.push(*v),
                Outcome::Violation(_) => panic!("BUG: every operand is a value"),
            }
            i += 1;
        }
        Strict::Values(values)
    } else {
        match needed(heap, os) {
            Some(o) => Strict::Violation(o),
            None => panic!("BUG: an operand that is no value has a source"),
        }
    }
}

/// `and` (absorbing `false`) and `or` (absorbing `true`), by their outcomes: Lean
/// `junction`.
pub fn junction(heap: &mut Heap, absorbing: bool, os: &[Outcome]) -> Outcome {
    let mut absorbed = false;
    let mut i = 0;
    while !absorbed && i < os.len() {
        absorbed = is_bool(heap, absorbing, &os[i]);
        i += 1;
    }
    if absorbed {
        Outcome::Val(value_bool(heap, absorbing))
    } else if all_val(os) {
        Outcome::Val(value_bool(heap, !absorbing))
    } else {
        match may_yet(heap, os) {
            Some(o) => o,
            None => panic!("BUG: an operand that is no value has a source"),
        }
    }
}

/// The subject of a violation raised at a place in a frame: Lean `Ctx.subject`.
pub fn subject(ctx: &Ctx, heap: &mut Heap, frame: usize) -> usize {
    let instance = frame_instance(heap, frame);
    let path = instance_path(heap, instance);
    let definition = instance_definition(heap, instance);
    let member = match frame_owner(heap, frame) {
        None => None,
        Some(l) => ctx.about(definition, l),
    };
    let enclosing = frame_enclosing(heap, frame);
    heap.intern(Cell::Subject(path, member, enclosing))
}

/// The id of the source of a requirement raised in a frame.
pub fn source(ctx: &Ctx, heap: &mut Heap, frame: usize, requirement: Req) -> usize {
    let s = subject(ctx, heap, frame);
    heap.intern(Cell::Source(s, requirement))
}

/// The violation that a rule raises: one source, about the member of the frame: Lean
/// `Ctx.raise`.
pub fn raise(ctx: &Ctx, heap: &mut Heap, frame: usize, requirement: Req) -> Outcome {
    Outcome::Violation(one_id(source(ctx, heap, frame, requirement)))
}

/// The violation of a list of requirements raised in a frame, when there is one: Lean
/// `Ctx.raiseAll`.
pub fn raise_all(
    ctx: &Ctx,
    heap: &mut Heap,
    frame: usize,
    requirements: &[Req],
) -> Option<Outcome> {
    let mut sources = Vec::new();
    let mut i = 0;
    while i < requirements.len() {
        sources.push(source(ctx, heap, frame, copy_req(&requirements[i])));
        i += 1;
    }
    violation_of(dedup(&sources))
}

/// The requirement that the primitive's cause is, for an operator and its operand
/// values: Lean `Cause.requirement`.
pub fn cause_requirement(heap: &mut Heap, op: Op, vs: &[usize], cause: Cause) -> Req {
    match cause {
        Cause::BeyondExact => Req::WithinExactLimit(op),
        Cause::DivisionByZero => Req::DivisorNotZero,
        Cause::StepNotPositive(step) => Req::StepPositive(value_of_operand(heap, step)),
        Cause::OutsideDomain => Req::InsideDomain(op, copy_ids(vs)),
        Cause::PrecisionNotEnough => Req::PrecisionEnough(op, copy_ids(vs)),
    }
}

/// The operands that a primitive reads of values, none when a value is no operand.
fn operands_of(heap: &Heap, vs: &[usize]) -> Option<Vec<Operand>> {
    let mut operands = Vec::new();
    let mut i = 0;
    while i < vs.len() {
        match operand_of(heap, vs[i]) {
            Some(x) => operands.push(x),
            None => return None,
        }
        i += 1;
    }
    Some(operands)
}

/// What a primitive gives as the value that is the result, or the requirement that it fails:
/// Lean `Op.apply`, none when the primitive has no meaning for the values.
pub enum Primitive {
    Value(usize),
    Fails(Req),
    Undefined,
}

/// Apply a primitive to values: Lean `Op.apply` with `Cause.requirement`.
pub fn apply_primitive(heap: &mut Heap, op: Op, vs: &[usize]) -> Primitive {
    match operands_of(heap, vs) {
        None => Primitive::Undefined,
        Some(operands) => match apply(op, &operands) {
            Applied::Done(x) => Primitive::Value(value_of_operand(heap, x)),
            Applied::Fault(cause) => Primitive::Fails(cause_requirement(heap, op, vs, cause)),
            Applied::Undefined => Primitive::Undefined,
        },
    }
}

/// What a primitive gives, as an outcome in a frame: Lean `primOut`. None where it has no
/// meaning, which a typed program never reaches.
pub fn prim_out(ctx: &Ctx, heap: &mut Heap, frame: usize, op: Op, vs: &[usize]) -> Option<Outcome> {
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
        copy.push(copy_outcome(&os[i]));
        i += 1;
    }
    copy
}
