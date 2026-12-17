//! The pure combinators of outcomes: Lean `Sources.dedup`, `Outcome.combined`, `strict`, `junction`,
//! `Ctx.subject`, `Ctx.raise`, `Cause.requirement` and `primOut`. A source is the id of a
//! source cell; two sources are equal when their ids are.

use crate::eval::cells::{
    frame_enclosing, frame_instance, frame_owner, instance_definition, instance_path,
    is_bool_value, operand_of, value_bool, value_of_operand,
};
use crate::eval::context::Ctx;
use crate::eval::copies::{copy_ids, copy_req};
use crate::eval::heap::{req_draft, Cell, Draft, Heap, Requirement};
use crate::eval::outcome::Outcome;
use crate::eval::table::KeyTable;
use crate::ir::syntax::Op;
use crate::primitives::{apply, texts, Applied, Cause, Operand};

/// The sources of an outcome: none for a value.
fn sources_of(heap: &Heap, o: Outcome) -> &[usize] {
    match o {
        Outcome::Val(_) => &[],
        Outcome::Violation(v) => heap.sources_of(v),
    }
}

/// The sources in the order of first read, without duplicates: Lean `Sources.dedup`. Whether a
/// source is already kept is asked of a table on the source ids.
pub fn dedup(sources: &[usize]) -> Vec<usize> {
    let mut kept = Vec::new();
    let mut seen = KeyTable::new();
    let mut i = 0;
    while i < sources.len() {
        if seen.insert((sources[i], 0, 0), 0) {
            kept.push(sources[i]);
        }
        i += 1;
    }
    kept
}

/// The sources of some outcomes, in the order of first read, without duplicates: Lean
/// `Sources.dedup (os.flatMap Outcome.sources)`. A source is added when it is not there (a table
/// on the source ids says), so the list is never longer than the number of sources of the heap.
fn all_sources(heap: &Heap, os: &[Outcome]) -> Vec<usize> {
    let mut all = Vec::new();
    let mut seen = KeyTable::new();
    let mut i = 0;
    while i < os.len() {
        let ss = sources_of(heap, os[i]);
        let mut j = 0;
        while j < ss.len() {
            if seen.insert((ss[j], 0, 0), 0) {
                all.push(ss[j]);
            }
            j += 1;
        }
        i += 1;
    }
    all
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

/// The operands of a strict operator: Lean `strict os f`, before `f`.
pub fn strict(heap: &mut Heap, os: &[Outcome]) -> Strict {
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
        match combined(heap, os) {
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
        absorbed = is_bool(heap, absorbing, os[i]);
        i += 1;
    }
    if absorbed {
        Outcome::Val(value_bool(heap, absorbing))
    } else if all_val(os) {
        Outcome::Val(value_bool(heap, !absorbing))
    } else {
        match combined(heap, os) {
            Some(o) => o,
            None => panic!("BUG: an operand that is no value has a source"),
        }
    }
}

/// The subject of a violation raised at a place in a frame: Lean `Ctx.subject`.
pub fn subject(ctx: Ctx, heap: &mut Heap, frame: usize) -> usize {
    let instance = frame_instance(heap, frame);
    let path = instance_path(heap, instance);
    let definition = instance_definition(heap, instance);
    let member = match frame_owner(heap, frame) {
        None => None,
        Some(l) => ctx.about(definition, l),
    };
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

/// The violation of a list of requirements raised in a frame, when there is one: Lean
/// `Ctx.raiseAll`.
pub fn raise_all(
    ctx: Ctx,
    heap: &mut Heap,
    frame: usize,
    requirements: &[Requirement],
) -> Option<Outcome> {
    let mut sources = Vec::new();
    let mut i = 0;
    while i < requirements.len() {
        sources.push(source(ctx, heap, frame, copy_req(&requirements[i])));
        i += 1;
    }
    let kept = dedup(&sources);
    violation_of(heap, &kept)
}

/// The requirement that the primitive's cause is, for an operator and its operand
/// values: Lean `Cause.requirement`.
pub fn cause_requirement(heap: &mut Heap, op: Op, vs: &[usize], cause: Cause) -> Requirement {
    match cause {
        Cause::BeyondExact => Requirement::WithinExactLimit(op),
        Cause::DivisionByZero => Requirement::DivisorNotZero,
        Cause::StepNotPositive(step) => Requirement::StepPositive(value_of_operand(heap, step)),
        Cause::OutsideDomain => Requirement::InsideDomain(op, copy_ids(vs)),
        Cause::PrecisionNotEnough => Requirement::PrecisionEnough(op, copy_ids(vs)),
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
    Fails(Requirement),
    Undefined,
}

/// A primitive applied to values: Lean `Op.apply`, none when a value is no operand.
pub fn applied_to(heap: &Heap, op: Op, vs: &[usize]) -> Applied {
    if vs.len() == 1 {
        return match operand_of(heap, vs[0]) {
            Some(a) => apply(op, &[a]),
            None => Applied::Undefined,
        };
    }
    if vs.len() == 2 {
        if let (Cell::Text(a), Cell::Text(b)) = (&heap.cells[vs[0]], &heap.cells[vs[1]]) {
            return texts(op, heap.words_of(*a), heap.words_of(*b));
        }
        let a = match operand_of(heap, vs[0]) {
            Some(x) => x,
            None => return Applied::Undefined,
        };
        return match operand_of(heap, vs[1]) {
            Some(b) => apply(op, &[a, b]),
            None => Applied::Undefined,
        };
    }
    match operands_of(heap, vs) {
        None => Applied::Undefined,
        Some(operands) => apply(op, &operands),
    }
}

/// Apply a primitive to values: Lean `Op.apply` with `Cause.requirement`.
pub fn apply_primitive(heap: &mut Heap, op: Op, vs: &[usize]) -> Primitive {
    match applied_to(heap, op, vs) {
        Applied::Done(x) => Primitive::Value(value_of_operand(heap, x)),
        Applied::Fault(cause) => Primitive::Fails(cause_requirement(heap, op, vs, cause)),
        Applied::Undefined => Primitive::Undefined,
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
    use super::dedup;

    /// The dedup as it was: each source looked for among those kept.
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
