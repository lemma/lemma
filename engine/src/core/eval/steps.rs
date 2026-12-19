//! The rule of a place (Lean `Step`): `step` gives, for the expression of a
//! place, the places its rule reads and the outcome from their outcomes in the memo, or the first
//! place that it reads whose outcome the memo has not. It changes the heap only.
//!
//! The rules of the list operators are in `steps_lists`, those of `given` in `given`.

use crate::eval::cells::{
    frame_binder, frame_instance, frame_positions, instance_definition, instance_of_value,
    instance_path, make_instance, member_place, path_push, thunk_pending, value_bool, value_inst,
    value_num,
};
use crate::eval::context::Ctx;
use crate::eval::copies::{one_id, one_place, two_ids, two_places};
use crate::eval::given::{step_given, KnownPaths};
use crate::eval::heap::{Arg, Draft, Heap, Requirement, Seg};
use crate::eval::lists::{end_out, member_out, range_out};
use crate::eval::outcome::{Memo, Outcome, Place, Stepped};
use crate::eval::outcomes::{is_bool, junction, prim_out, raise, strict, Strict};
use crate::eval::reads::{force, gather, get, pass_with_reads, places_of, Forced, Gathered};
use crate::eval::steps_lists::step_list_operator;
use crate::eval::units::{is_size_frame, size_out, size_places, unit_out};
use crate::ir::program::Node;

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
    let instance = frame_instance(heap, place.frame);
    let d = instance_definition(heap, instance);
    match ctx.member(d, l) {
        None => panic!("BUG: no rule applies: a name is a member of the definition of the frame"),
        Some(m) => {
            let p = member_place(heap, instance, l, m.expr);
            pass_with_reads(memo, p, keep)
        }
    }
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
            let instance = match instance_of_value(heap, v) {
                Some(j) => j,
                None => panic!("BUG: no rule applies: the operand of a projection is an instance"),
            };
            let d = instance_definition(heap, instance);
            match ctx.member(d, l) {
                None => panic!("BUG: no rule applies: a projected member is of the definition"),
                Some(m) => {
                    let p = member_place(heap, instance, l, m.expr);
                    match get(memo, p) {
                        None => Stepped::Need(p, 0),
                        Some(o) => Stepped::Done(two_places(operand, p), o),
                    }
                }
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
    let instance = frame_instance(heap, place.frame);
    let mut path = instance_path(heap, instance);
    path = path_push(heap, path, Seg::Application(n));
    let positions = frame_positions(heap, place.frame);
    let mut k = 0;
    while k < positions.len() {
        path = path_push(heap, path, Seg::Position(positions[k]));
        k += 1;
    }
    let mut arguments = Vec::new();
    let mut a = 0;
    while a < args.len() {
        let thunk = thunk_pending(heap, args[a].expr, place.frame);
        arguments.push(Arg {
            label: args[a].label,
            thunk,
        });
        a += 1;
    }
    let made = make_instance(heap, f, path, arguments);
    Stepped::Done(Vec::new(), Outcome::Val(value_inst(heap, made)))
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
    let mut exprs = Vec::new();
    let mut names = Vec::new();
    let mut exps = Vec::new();
    let mut measure_exps = Vec::new();
    let mut i = 0;
    while i < factors.len() {
        exprs.push(factors[i].instance);
        names.push((factors[i].measure, factors[i].unit));
        exps.push(factors[i].exponent);
        measure_exps.push((factors[i].measure, factors[i].exponent));
        i += 1;
    }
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
                None => Stepped::Need(p, 0),
                Some(oe) => {
                    let out = size_out(ctx, heap, place.frame, m, u, &oe);
                    done_or_bug!(one_place(p), out, "a size is a number")
                }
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
enum StrictKind {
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
    let places = places_of(place.frame, es);
    match junction_reads(heap, memo, &places, absorbing) {
        Err(p) => Stepped::Need(p, 0),
        Ok((reads, os)) => Stepped::Done(reads, junction(heap, absorbing, &os)),
    }
}

/// Lean `GetJunction`: the places read in order up to and including the first that decides, and
/// their outcomes; or the first place that has no outcome.
pub fn junction_reads(
    heap: &Heap,
    memo: &Memo,
    places: &[Place],
    absorbing: bool,
) -> Result<(Vec<Place>, Vec<Outcome>), Place> {
    let mut reads = Vec::new();
    let mut os = Vec::new();
    let mut decided = false;
    let mut i = 0;
    while !decided && i < places.len() {
        match get(memo, places[i]) {
            None => return Err(places[i]),
            Some(o) => {
                reads.push(places[i]);
                decided = is_bool(heap, absorbing, o);
                os.push(o);
            }
        }
        i += 1;
    }
    Ok((reads, os))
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
    let mut reads = Vec::new();
    let mut i = branches.len();
    while i > 0 {
        i -= 1;
        let condition = Place {
            frame: place.frame,
            expr: branches[i].condition,
        };
        match get(memo, condition) {
            None => return Stepped::Need(condition, 0),
            Some(o) => {
                if keep {
                    reads.push(condition);
                }
                if is_bool(heap, true, o) {
                    let body = Place {
                        frame: place.frame,
                        expr: branches[i].value,
                    };
                    return match get(memo, body) {
                        None => Stepped::Need(body, 0),
                        Some(ob) => {
                            if keep {
                                reads.push(body);
                            }
                            Stepped::Done(reads, ob)
                        }
                    };
                } else if !is_bool(heap, false, o) {
                    match o {
                        Outcome::Violation(_) => return Stepped::Done(reads, o),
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
    match get(memo, fallback) {
        None => Stepped::Need(fallback, 0),
        Some(o) => {
            if keep {
                reads.push(fallback);
            }
            Stepped::Done(reads, o)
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
    let mut thunks = Vec::new();
    let mut i = 0;
    while i < es.len() {
        thunks.push(thunk_pending(heap, es[i], place.frame));
        i += 1;
    }
    let v = heap.intern(Draft::List(&thunks));
    Stepped::Done(Vec::new(), Outcome::Val(v))
}
