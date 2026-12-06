//! The rule of `given` (Lean `Step.givenBound`, `givenSupplied`,
//! `givenFallback`, `givenPresent`) and the reading of a supplied value (Lean `ReadsSup`,
//! `ReadsItems`, `Shape`, `PathRead`, `PathsReadW`, `InstanceAt`).

use crate::eval::cells::{
    frame_instance, instance_argument, instance_definition, instance_of_value, instance_path,
    make_frame, make_instance, member_place, path_push, path_segments, thunk_ready, value_inst,
    value_list, value_num,
};
use crate::eval::context::{same_wide_dimension, Ctx};
use crate::eval::copies::{copy_elem, copy_tail, copy_ty, two_ids};
use crate::eval::heap::{number_draft, Cell, Draft, Heap, MeasDraft, Requirement, Seg};
use crate::eval::lists::range_out;
use crate::eval::outcome::{Memo, Outcome, Place, Stepped};
use crate::eval::outcomes::{prim_out, raise, strict, Strict};
use crate::eval::reads::{force, gather, get, pass, Forced, Gathered};
use crate::eval::request::{ratio_unit_size, ReqFactor, ReqVal};
use crate::eval::units::size_places;
use crate::ir::program::Node;
use crate::ir::syntax::{Elem, Meas, Op, RangeOf, Ty};
use crate::math::rationals::{self, Rational};

/// What a supplied value is read for: the frame of the `given`, its instance and definition, the
/// label of the member, and the type of the member.
struct Sup {
    frame: usize,
    instance: usize,
    definition: usize,
    label: usize,
    ty: Ty,
}

/// `given`: an argument, a supplied value, a fallback or `present` (Lean `Step.given*`).
pub fn step_given(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    l: usize,
    fallback: Option<usize>,
    cursor: usize,
) -> Stepped {
    let instance = frame_instance(heap, place.frame);
    match instance_argument(heap, instance, l) {
        Some(t) => match force(heap, memo, t) {
            Forced::Need(p) => Stepped::Need(p, 0),
            Forced::Got(reads, o) => Stepped::Done(reads, o),
        },
        None => {
            let base = instance_path(heap, instance);
            let key = path_push(heap, base, Seg::Label(l));
            match ctx.request.lookup(key) {
                Some(rv) => {
                    let definition = instance_definition(heap, instance);
                    match ctx.member(definition, l) {
                        None => {
                            panic!("BUG: no rule applies: a given is of a member of its definition")
                        }
                        Some(m) => {
                            let sup = Sup {
                                frame: place.frame,
                                instance,
                                definition,
                                label: l,
                                ty: copy_ty(&m.ty),
                            };
                            reads_top(ctx, heap, memo, &sup, rv, cursor)
                        }
                    }
                }
                None => match fallback {
                    Some(e) => pass(
                        memo,
                        Place {
                            frame: place.frame,
                            expr: e,
                        },
                    ),
                    None => Stepped::Done(
                        Vec::new(),
                        raise(ctx, heap, place.frame, Requirement::Present),
                    ),
                },
            }
        }
    }
}

/// Whether every code point of a text is a scalar value.
fn valid_text(s: &[u32]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < s.len() {
        ok = s[i] < 0xD800 || (0xDFFF < s[i] && s[i] < 0x110000);
        i += 1;
    }
    ok
}

/// The measures and exponents of the units of an amount.
fn measure_exponents(fs: &[ReqFactor]) -> Vec<(usize, i64)> {
    let mut v = Vec::new();
    let mut i = 0;
    while i < fs.len() {
        v.push((fs[i].measure, fs[i].exponent));
        i += 1;
    }
    v
}

/// Whether every unit that an amount names exists, at an instance site, and ranks lower than the
/// member (the units clause of Lean `Shape.amount`).
fn units_ok(ctx: Ctx, heap: &Heap, s: &Sup, fs: &[ReqFactor]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < fs.len() {
        ok = match ctx.site(heap, fs[i].path) {
            None => false,
            Some(dd) => {
                ctx.size_row(dd, fs[i].measure, fs[i].unit).is_some()
                    && ctx.unit_rank(dd, fs[i].measure, fs[i].unit)
                        < ctx.member_rank(s.definition, s.label)
            }
        };
        i += 1;
    }
    ok
}

/// The shape of a request value of an element type that is no range (Lean `Shape`).
fn shape_leaf(ctx: Ctx, heap: &Heap, s: &Sup, e: &Elem, rv: &ReqVal) -> bool {
    match (e, rv) {
        (Elem::Boolean, ReqVal::Bool(_)) => true,
        (Elem::Number, ReqVal::Num(q)) => rationals::fits(q),
        (Elem::Text, ReqVal::Text(t)) => valid_text(t),
        (Elem::Measure(Meas::Dimension(dim)), ReqVal::Amount(n, fs)) => {
            rationals::fits(n)
                && !fs.is_empty()
                && units_ok(ctx, heap, s, fs)
                && same_wide_dimension(&ctx.factors_dimension(&measure_exponents(fs)), dim)
        }
        (Elem::Measure(Meas::Ratio), ReqVal::Ratio(n, _)) => rationals::fits(n),
        _ => false,
    }
}

/// The element type of an end of a range.
fn range_end_elem(r: &RangeOf) -> Elem {
    match r {
        RangeOf::Number => Elem::Number,
        RangeOf::Measure(m) => Elem::Measure(crate::eval::copies::copy_meas(m)),
    }
}

/// The shape of a request value of an element type (Lean `Shape`).
fn shape_elem(ctx: Ctx, heap: &Heap, s: &Sup, e: &Elem, rv: &ReqVal) -> bool {
    match (e, rv) {
        (Elem::Range(r), ReqVal::Range(a, b)) => {
            let end = range_end_elem(r);
            shape_leaf(ctx, heap, s, &end, &ctx.request.values[*a])
                && shape_leaf(ctx, heap, s, &end, &ctx.request.values[*b])
        }
        (Elem::Range(_), _) => false,
        _ => shape_leaf(ctx, heap, s, e, rv),
    }
}

/// Whether an element type holds no instance: Lean `Elem.NoInstance`.
pub fn no_instance(e: &Elem) -> bool {
    !matches!(e, Elem::Inst(_) | Elem::Row(_))
}

/// The shape of a request value of the type of a member (Lean `Shape`).
fn shape_top(ctx: Ctx, heap: &Heap, s: &Sup, rv: &ReqVal) -> bool {
    match (&s.ty, rv) {
        (Ty::Elem(e), _) => shape_elem(ctx, heap, s, e, rv),
        (Ty::List(e), ReqVal::List(items)) => {
            let mut ok = no_instance(e);
            let mut i = 0;
            while ok && i < items.len() {
                ok = shape_elem(ctx, heap, s, e, &ctx.request.values[items[i]]);
                i += 1;
            }
            ok
        }
        (Ty::List(Elem::Inst(ds)), ReqVal::Rows(_)) => ds.len() == 1,
        (Ty::List(Elem::Row(_)), ReqVal::Rows(_)) => true,
        _ => false,
    }
}

/// A request value has the shape of the type of the member `label` of the instance of a frame
/// (Lean `Shape`, for the definition of the instance).
pub(crate) fn shape_of_member(
    ctx: Ctx,
    heap: &Heap,
    frame: usize,
    label: usize,
    ty: &Ty,
    rv: usize,
) -> bool {
    let instance = frame_instance(heap, frame);
    let s = Sup {
        frame,
        instance,
        definition: instance_definition(heap, instance),
        label,
        ty: copy_ty(ty),
    };
    shape_top(ctx, heap, &s, &ctx.request.values[rv])
}

/// A path passes through a row that the request does not give and that may yet be given (Lean
/// `Ctx.PathPending`).
pub(crate) fn path_pending(ctx: Ctx, heap: &mut Heap, q: usize) -> bool {
    matches!(classify(ctx, heap, q), PathClass::Pending(_, _))
}

/// A value of the wrong shape is the violation `shape` (Lean `ReadsSup.wrong`).
fn wrong(ctx: Ctx, heap: &mut Heap, s: &Sup) -> Stepped {
    let o = raise(ctx, heap, s.frame, Requirement::Shape(copy_ty(&s.ty)));
    Stepped::Done(Vec::new(), o)
}

/// A step as its reads and outcome, or the place that is needed.
fn split(step: Stepped) -> Result<(Vec<Place>, Outcome), Place> {
    match step {
        Stepped::Need(p, _) => Err(p),
        Stepped::Done(reads, o) => Ok((reads, o)),
    }
}

/// The reading of a value that is no range and no list (Lean `ReadsSup`).
fn reads_leaf(ctx: Ctx, heap: &mut Heap, memo: &Memo, s: &Sup, e: &Elem, id: usize) -> Stepped {
    let rv = &ctx.request.values[id];
    if !shape_leaf(ctx, heap, s, e, rv) {
        return wrong(ctx, heap, s);
    }
    match rv {
        ReqVal::Bool(b) => Stepped::Done(
            Vec::new(),
            Outcome::Val(crate::eval::cells::value_bool(heap, *b)),
        ),
        ReqVal::Num(q) => Stepped::Done(Vec::new(), Outcome::Val(value_num(heap, q.clone()))),
        ReqVal::Text(t) => {
            let v = heap.intern(Draft::Text(t));
            Stepped::Done(Vec::new(), Outcome::Val(v))
        }
        ReqVal::Amount(n, fs) => reads_amount(ctx, heap, memo, s, n, fs),
        ReqVal::Ratio(n, u) => reads_ratio(ctx, heap, s, n, *u),
        _ => panic!("BUG: no rule applies: a value of the shape of a leaf is a leaf"),
    }
}

/// A ratio is supplied as an amount of one of its units: the number times the size, by `mul`
/// (Lean `ReadsSup.ratio`).
fn reads_ratio(
    ctx: Ctx,
    heap: &mut Heap,
    s: &Sup,
    n: &Rational,
    u: crate::eval::request::RatioUnit,
) -> Stepped {
    let number = value_num(heap, n.clone());
    let size = value_num(heap, ratio_unit_size(u));
    match prim_out(ctx, heap, s.frame, Op::Mul, &two_ids(number, size)) {
        None => panic!("BUG: no rule applies: the product of two numbers"),
        Some(Outcome::Val(v)) => {
            let q = match &heap.cells[v] {
                Cell::Num(x) => heap.rational(*x),
                _ => panic!("BUG: the product of two numbers is a number"),
            };
            let a = heap.intern(Draft::Amount(number_draft(&q), MeasDraft::Ratio));
            Stepped::Done(Vec::new(), Outcome::Val(a))
        }
        Some(o) => Stepped::Done(Vec::new(), o),
    }
}

/// The reading of a value of an element type, a range included (Lean `ReadsSup`).
fn reads_elem(ctx: Ctx, heap: &mut Heap, memo: &Memo, s: &Sup, e: &Elem, id: usize) -> Stepped {
    match e {
        Elem::Range(r) => {
            let rv = &ctx.request.values[id];
            if !shape_elem(ctx, heap, s, e, rv) {
                return wrong(ctx, heap, s);
            }
            match rv {
                ReqVal::Range(a, b) => {
                    let end = range_end_elem(r);
                    let (ra, oa) = match split(reads_leaf(ctx, heap, memo, s, &end, *a)) {
                        Ok(x) => x,
                        Err(p) => return Stepped::Need(p, 0),
                    };
                    let (rb, ob) = match split(reads_leaf(ctx, heap, memo, s, &end, *b)) {
                        Ok(x) => x,
                        Err(p) => return Stepped::Need(p, 0),
                    };
                    let mut reads = ra;
                    let mut i = 0;
                    while i < rb.len() {
                        reads.push(rb[i]);
                        i += 1;
                    }
                    let mut os = Vec::new();
                    os.push(oa);
                    os.push(ob);
                    match strict(heap, &os) {
                        Strict::Violation(o) => Stepped::Done(reads, o),
                        Strict::Values(vs) => {
                            let out = range_out(heap, &vs);
                            done_or_bug!(reads, out, "a supplied range has two ends")
                        }
                    }
                }
                _ => panic!("BUG: no rule applies: a value of the shape of a range is a range"),
            }
        }
        _ => reads_leaf(ctx, heap, memo, s, e, id),
    }
}

/// The reading of a supplied value of the type of the member (Lean `ReadsSup`). The items of a
/// list are read from the item `cursor`, up to the first that needs a place; when none does, all
/// of them are read in one pass.
fn reads_top(ctx: Ctx, heap: &mut Heap, memo: &Memo, s: &Sup, id: usize, cursor: usize) -> Stepped {
    let rv = &ctx.request.values[id];
    if !shape_top(ctx, heap, s, rv) {
        return wrong(ctx, heap, s);
    }
    match (&s.ty, rv) {
        (Ty::Elem(e), _) => reads_elem(ctx, heap, memo, s, &copy_elem(e), id),
        (Ty::List(e), ReqVal::List(items)) => {
            let e = copy_elem(e);
            let mut i = cursor;
            while i < items.len() {
                if let Err(p) = split(reads_elem(ctx, heap, memo, s, &e, items[i])) {
                    return Stepped::Need(p, i);
                }
                i += 1;
            }
            let mut reads = Vec::new();
            let mut os = Vec::new();
            let mut i = 0;
            while i < items.len() {
                let (r, o) = match split(reads_elem(ctx, heap, memo, s, &e, items[i])) {
                    Ok(x) => x,
                    Err(_) => panic!("BUG: an item before the cursor needs a place"),
                };
                let mut k = 0;
                while k < r.len() {
                    reads.push(r[k]);
                    k += 1;
                }
                os.push(o);
                i += 1;
            }
            match strict(heap, &os) {
                Strict::Violation(o) => Stepped::Done(reads, o),
                Strict::Values(vs) => {
                    let mut thunks = Vec::new();
                    let mut k = 0;
                    while k < vs.len() {
                        thunks.push(thunk_ready(heap, vs[k]));
                        k += 1;
                    }
                    Stepped::Done(reads, Outcome::Val(value_list(heap, thunks)))
                }
            }
        }
        (Ty::List(Elem::Inst(ds)), ReqVal::Rows(n)) => rows_list(heap, s, ds[0], *n),
        (Ty::List(Elem::Row(d)), ReqVal::Rows(n)) => rows_list(heap, s, *d, *n),
        _ => panic!("BUG: no rule applies: a value of the shape of the type of a member"),
    }
}

/// The rows a request makes: `n` instances of a definition, each at a position of the list
/// (Lean `ReadsSup.rowsInst`, `rowsRow`).
fn rows_list(heap: &mut Heap, s: &Sup, definition: usize, n: usize) -> Stepped {
    let base = instance_path(heap, s.instance);
    let list_path = path_push(heap, base, Seg::Label(s.label));
    let mut thunks = Vec::new();
    let mut j = 0;
    while j < n {
        let path = path_push(heap, list_path, Seg::Position(j + 1));
        let row = make_instance(heap, definition, path, Vec::new());
        let v = value_inst(heap, row);
        thunks.push(thunk_ready(heap, v));
        j += 1;
    }
    Stepped::Done(Vec::new(), Outcome::Val(value_list(heap, thunks)))
}

/// How a path that an amount names is read (Lean `PathMade`, `PathPending`): the request makes
/// every row on it; or the first row on it is of a list that a `given` with no fallback holds,
/// which the request does not give; or neither.
enum PathClass {
    Made,
    /// The path before the first row that is not made, and the label of its list.
    Pending(usize, usize),
    Wrong,
}

/// Whether a path that passes through a row of a list nobody gives may yet be given: the list is
/// a `given` with no fallback that no application binds.
fn may_yet_be_given(ctx: Ctx, heap: &Heap, before: usize, label: usize) -> bool {
    match ctx.site(heap, before) {
        None => false,
        Some(d) => match ctx.member(d, label) {
            None => false,
            Some(m) => match &ctx.program.exprs.nodes[m.expr] {
                Node::Given(l, None) => *l == label && !ctx.sealed(heap, before, label),
                _ => false,
            },
        },
    }
}

/// Classify a path that an amount names.
fn classify(ctx: Ctx, heap: &mut Heap, q: usize) -> PathClass {
    let segs = path_segments(heap, q);
    let mut current = 0;
    let mut i = 0;
    while i < segs.len() {
        if let Seg::Label(l) = segs[i] {
            if i + 1 < segs.len() {
                if let Seg::Position(j) = segs[i + 1] {
                    let key = path_push(heap, current, Seg::Label(l));
                    let given = ctx.request.lookup(key);
                    let made = match given {
                        Some(id) => match &ctx.request.values[id] {
                            ReqVal::Rows(n) => 1 <= j && j <= *n,
                            _ => false,
                        },
                        None => false,
                    };
                    if !made {
                        return if given.is_none() && may_yet_be_given(ctx, heap, current, l) {
                            PathClass::Pending(current, l)
                        } else {
                            PathClass::Wrong
                        };
                    }
                }
            }
        }
        current = path_push(heap, current, segs[i]);
        i += 1;
    }
    PathClass::Made
}

/// The instance at a path, with the places read to find it, or the place that is needed (Lean
/// `InstanceAt`).
enum InstanceAt {
    Need(Place),
    Found(usize, Vec<Place>),
}

/// The instance at a path: from the root, an application or a row of a list at each step.
fn instance_at(ctx: Ctx, heap: &mut Heap, memo: &Memo, q: usize) -> InstanceAt {
    let segs = path_segments(heap, q);
    let mut instance = make_instance(heap, ctx.program.root, 0, Vec::new());
    let mut path = 0;
    let mut reads: Vec<Place> = Vec::new();
    let mut i = 0;
    while i < segs.len() {
        match segs[i] {
            Seg::Application(n) => {
                let d = instance_definition(heap, instance);
                let (owner, e) = match ctx.application(d, n) {
                    Some(x) => x,
                    None => panic!("BUG: no rule applies: a site path names an application"),
                };
                let frame = make_frame(heap, instance, owner);
                let p = Place { frame, expr: e };
                let next = match get(memo, p) {
                    None => return InstanceAt::Need(p),
                    Some(Outcome::Val(v)) => match instance_of_value(heap, v) {
                        Some(j) => j,
                        None => panic!("BUG: no rule applies: an application is an instance"),
                    },
                    Some(Outcome::Violation(_)) => {
                        panic!("BUG: no rule applies: an application is an instance")
                    }
                };
                reads.push(p);
                path = path_push(heap, path, segs[i]);
                if instance_path(heap, next) != path {
                    panic!("BUG: no rule applies: the path of an application is its key");
                }
                instance = next;
                i += 1;
            }
            Seg::Label(l) => {
                let k = if i + 1 < segs.len() {
                    match segs[i + 1] {
                        Seg::Position(j) if j >= 1 => j,
                        _ => {
                            panic!("BUG: no rule applies: a site path has a position after a label")
                        }
                    }
                } else {
                    panic!("BUG: no rule applies: a site path has a position after a label")
                };
                let d = instance_definition(heap, instance);
                let expr = match ctx.member(d, l) {
                    Some(m) => m.expr,
                    None => panic!("BUG: no rule applies: a row is of a member"),
                };
                let mp = member_place(heap, instance, l, expr);
                let rows = match get(memo, mp) {
                    None => return InstanceAt::Need(mp),
                    Some(Outcome::Val(v)) => match &heap.cells[v] {
                        Cell::List(s) => *s,
                        _ => panic!("BUG: no rule applies: the list of rows is a list"),
                    },
                    Some(Outcome::Violation(_)) => {
                        panic!("BUG: no rule applies: the list of rows is a list")
                    }
                };
                if k > rows.len {
                    panic!("BUG: no rule applies: the request makes the row");
                }
                let thunk = heap.ids_of(rows)[k - 1];
                let (rt, o) = match force(heap, memo, thunk) {
                    Forced::Need(p) => return InstanceAt::Need(p),
                    Forced::Got(rt, o) => (rt, o),
                };
                let next = match o {
                    Outcome::Val(v) => match instance_of_value(heap, v) {
                        Some(j) => j,
                        None => panic!("BUG: no rule applies: a row is an instance"),
                    },
                    Outcome::Violation(_) => panic!("BUG: no rule applies: a row is an instance"),
                };
                reads.push(mp);
                let mut r = 0;
                while r < rt.len() {
                    reads.push(rt[r]);
                    r += 1;
                }
                path = path_push(heap, path, Seg::Label(l));
                path = path_push(heap, path, Seg::Position(k));
                if instance_path(heap, next) != path {
                    panic!("BUG: no rule applies: the path of a row is its key");
                }
                instance = next;
                i += 2;
            }
            Seg::Position(_) => panic!("BUG: no rule applies: a site path has no lone position"),
        }
    }
    InstanceAt::Found(instance, reads)
}

/// What a path gives when an amount names it (Lean `PathRead`): the instance, or the violation
/// that the list of its rows is `present`, with the places read; or the place that is needed.
fn path_read(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    q: usize,
    class: &PathClass,
) -> Result<(Vec<Place>, Outcome), Place> {
    match class {
        PathClass::Made => match instance_at(ctx, heap, memo, q) {
            InstanceAt::Need(p) => Err(p),
            InstanceAt::Found(i, reads) => Ok((reads, Outcome::Val(value_inst(heap, i)))),
        },
        PathClass::Pending(before, label) => match instance_at(ctx, heap, memo, *before) {
            InstanceAt::Need(p) => Err(p),
            InstanceAt::Found(i, mut reads) => {
                let d = instance_definition(heap, i);
                let expr = match ctx.member(d, *label) {
                    Some(m) => m.expr,
                    None => panic!("BUG: no rule applies: a pending list is a member"),
                };
                if instance_argument(heap, i, *label).is_some() {
                    panic!("BUG: no rule applies: no argument binds a list that is not sealed");
                }
                let mp = member_place(heap, i, *label, expr);
                match get(memo, mp) {
                    None => Err(mp),
                    Some(o) => {
                        reads.push(mp);
                        Ok((reads, o))
                    }
                }
            }
        },
        PathClass::Wrong => panic!("BUG: a path that is wrong is not read"),
    }
}

/// What the paths of an amount gave: the places they read and their outcomes, in order of the
/// factors.
struct PathsGave {
    reads: Vec<Place>,
    outcomes: Vec<Outcome>,
}

/// What an amount reads of the path of one of its factors: the places read and the outcome, or
/// the place that is needed. A path that no request can make is the violation `shape` of the
/// amount, and reads nothing (Lean `PathsReadW.wrong`).
fn read_factor(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    s: &Sup,
    q: usize,
) -> Result<(Vec<Place>, Outcome), Place> {
    let class = classify(ctx, heap, q);
    match class {
        PathClass::Wrong => {
            let o = raise(ctx, heap, s.frame, Requirement::Shape(copy_ty(&s.ty)));
            Ok((Vec::new(), o))
        }
        _ => path_read(ctx, heap, memo, q, &class),
    }
}

/// An amount: what each path it names gives, then the size of each unit in the instances that
/// are values, and the outcome of all of them as a strict operator (Lean `ReadsSup.amount`).
fn reads_amount(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    s: &Sup,
    n: &Rational,
    fs: &[ReqFactor],
) -> Stepped {
    let mut reads: Vec<Place> = Vec::new();
    let mut os: Vec<Outcome> = Vec::new();
    let mut i = 0;
    while i < fs.len() {
        match read_factor(ctx, heap, memo, s, fs[i].path) {
            Err(p) => return Stepped::Need(p, 0),
            Ok((r, o)) => {
                let mut k = 0;
                while k < r.len() {
                    reads.push(r[k]);
                    k += 1;
                }
                os.push(o);
            }
        }
        i += 1;
    }
    amount_sizes(
        ctx,
        heap,
        memo,
        s,
        n,
        fs,
        PathsGave {
            reads,
            outcomes: os,
        },
    )
}

/// The size of each unit of an amount in the instances that its paths gave, and the outcome of
/// all of them as a strict operator, after the places and the outcomes of its paths.
fn amount_sizes(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    s: &Sup,
    n: &Rational,
    fs: &[ReqFactor],
    gave: PathsGave,
) -> Stepped {
    let mut reads = gave.reads;
    let os = gave.outcomes;
    let mut names = Vec::new();
    let mut exps = Vec::new();
    let mut k = 0;
    while k < fs.len() {
        names.push((fs[k].measure, fs[k].unit));
        exps.push(fs[k].exponent);
        k += 1;
    }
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
            let dimension = ctx.factors_dimension_narrow(&measure_exponents(fs));
            let size_values = copy_tail(&vs, fs.len());
            let out = crate::eval::units::supplied_out(
                ctx,
                heap,
                s.frame,
                n,
                &exps,
                &dimension,
                &size_values,
            );
            done_or_bug!(reads, out, "a supplied amount has the sizes of its units")
        }
    }
}
