//! The rule of `given` (Lean `Step.givenBound`, `givenSupplied`,
//! `givenFallback`, `givenPresent`) and the reading of a supplied value (Lean `ReadsSup`,
//! `ReadsItems`, `Shape`, `PathRead`, `PathsReadW`, `InstanceAt`).

use crate::eval::cells::{
    frame_instance, instance_argument, instance_definition, instance_of_value, instance_path,
    make_frame, make_instance, member_place, path_push, thunk_ready, value_inst, value_list,
    value_num,
};
use crate::eval::context::{same_wide_dimension, Ctx};
use crate::eval::copies::{copy_elem, copy_tail, copy_ty, two_ids};
use crate::eval::heap::{number_draft, Cell, Draft, Heap, MeasDraft, Requirement, Seg};
use crate::eval::lists::range_out;
use crate::eval::outcome::{Memo, Outcome, Place, Stepped};
use crate::eval::outcomes::{prim_out, raise, strict, Strict};
use crate::eval::paths::PathIndex;
use crate::eval::reads::{copy_places, force, gather, get, pass, Forced, Gathered};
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

/// `given` of a label with its fallback: an argument, a supplied value, the fallback or `present`
/// (Lean `Step.given*`). The caller follows the paths that a supplied value names: `known` has what
/// it found.
pub fn step_given(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    place: Place,
    declared: (usize, Option<usize>),
    cursor: usize,
    known: &KnownPaths,
) -> Stepped {
    let (l, fallback) = declared;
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
                            reads_top(ctx, heap, memo, known, &sup, rv, cursor)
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
fn units_ok(ctx: Ctx, known: &KnownPaths, s: &Sup, fs: &[ReqFactor]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while ok && i < fs.len() {
        ok = match known.of(fs[i].path).site {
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
fn shape_leaf(ctx: Ctx, known: &KnownPaths, s: &Sup, e: &Elem, rv: &ReqVal) -> bool {
    match (e, rv) {
        (Elem::Boolean, ReqVal::Bool(_)) => true,
        (Elem::Number, ReqVal::Num(q)) => rationals::fits(q),
        (Elem::Text, ReqVal::Text(t)) => valid_text(t),
        (Elem::Measure(Meas::Dimension(dim)), ReqVal::Amount(n, fs)) => {
            rationals::fits(n)
                && !fs.is_empty()
                && units_ok(ctx, known, s, fs)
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
fn shape_elem(ctx: Ctx, known: &KnownPaths, s: &Sup, e: &Elem, rv: &ReqVal) -> bool {
    match (e, rv) {
        (Elem::Range(r), ReqVal::Range(a, b)) => {
            let end = range_end_elem(r);
            shape_leaf(ctx, known, s, &end, &ctx.request.values[*a])
                && shape_leaf(ctx, known, s, &end, &ctx.request.values[*b])
        }
        (Elem::Range(_), _) => false,
        _ => shape_leaf(ctx, known, s, e, rv),
    }
}

/// Whether an element type holds no instance: Lean `Elem.NoInstance`.
pub fn no_instance(e: &Elem) -> bool {
    !matches!(e, Elem::Inst(_) | Elem::Row(_))
}

/// The shape of a request value of the type of a member (Lean `Shape`).
fn shape_top(ctx: Ctx, known: &KnownPaths, s: &Sup, rv: &ReqVal) -> bool {
    match (&s.ty, rv) {
        (Ty::Elem(e), _) => shape_elem(ctx, known, s, e, rv),
        (Ty::List(e), ReqVal::List(items)) => {
            let mut ok = no_instance(e);
            let mut i = 0;
            while ok && i < items.len() {
                ok = shape_elem(ctx, known, s, e, &ctx.request.values[items[i]]);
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
pub fn shape_of_member(
    ctx: Ctx,
    heap: &Heap,
    frame: usize,
    label: usize,
    rv: usize,
    known: &KnownPaths,
) -> bool {
    let instance = frame_instance(heap, frame);
    let definition = instance_definition(heap, instance);
    let ty = match ctx.member(definition, label) {
        Some(m) => copy_ty(&m.ty),
        None => panic!("BUG: a given is of a member of the definition of its frame"),
    };
    let s = Sup {
        frame,
        instance,
        definition,
        label,
        ty,
    };
    shape_top(ctx, known, &s, &ctx.request.values[rv])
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
fn reads_leaf(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    known: &KnownPaths,
    s: &Sup,
    e: &Elem,
    id: usize,
) -> Stepped {
    let rv = &ctx.request.values[id];
    if !shape_leaf(ctx, known, s, e, rv) {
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
        ReqVal::Amount(n, fs) => reads_amount(ctx, heap, memo, known, s, n, fs),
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
fn reads_elem(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    known: &KnownPaths,
    s: &Sup,
    e: &Elem,
    id: usize,
) -> Stepped {
    match e {
        Elem::Range(r) => {
            let rv = &ctx.request.values[id];
            if !shape_elem(ctx, known, s, e, rv) {
                return wrong(ctx, heap, s);
            }
            match rv {
                ReqVal::Range(a, b) => {
                    let end = range_end_elem(r);
                    let (ra, oa) = match split(reads_leaf(ctx, heap, memo, known, s, &end, *a)) {
                        Ok(x) => x,
                        Err(p) => return Stepped::Need(p, 0),
                    };
                    let (rb, ob) = match split(reads_leaf(ctx, heap, memo, known, s, &end, *b)) {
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
        _ => reads_leaf(ctx, heap, memo, known, s, e, id),
    }
}

/// The reading of a supplied value of the type of the member (Lean `ReadsSup`). The items of a
/// list are read from the item `cursor`, up to the first that needs a place; when none does, all
/// of them are read in one pass.
fn reads_top(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    known: &KnownPaths,
    s: &Sup,
    id: usize,
    cursor: usize,
) -> Stepped {
    let rv = &ctx.request.values[id];
    if !shape_top(ctx, known, s, rv) {
        return wrong(ctx, heap, s);
    }
    match (&s.ty, rv) {
        (Ty::Elem(e), _) => reads_elem(ctx, heap, memo, known, s, &copy_elem(e), id),
        (Ty::List(e), ReqVal::List(items)) => {
            let e = copy_elem(e);
            let mut i = cursor;
            while i < items.len() {
                if let Err(p) = split(reads_elem(ctx, heap, memo, known, s, &e, items[i])) {
                    return Stepped::Need(p, i);
                }
                i += 1;
            }
            let mut reads = Vec::new();
            let mut os = Vec::new();
            let mut i = 0;
            while i < items.len() {
                let (r, o) = match split(reads_elem(ctx, heap, memo, known, s, &e, items[i])) {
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
#[derive(Clone, Copy)]
pub enum PathClass {
    Made,
    /// The path before the first row that is not made, and the label of its list.
    Pending(usize, usize),
    Wrong,
}

/// Whether a list that nobody gives may yet be given, the member `label` of a site of the
/// definition `site`, unless an application binds it: it is a `given` with no fallback.
pub fn may_yet_be_given(ctx: Ctx, site: Option<usize>, label: usize) -> bool {
    match site {
        None => false,
        Some(d) => match ctx.member(d, label) {
            None => false,
            Some(m) => match &ctx.program.exprs.nodes[m.expr] {
                Node::Given(l, None) => *l == label,
                _ => false,
            },
        },
    }
}

/// Whether the request makes the row at the position `j` of the list at a key, when it gives that
/// list.
pub fn row_made(ctx: Ctx, key: usize, j: usize) -> Option<bool> {
    match ctx.request.lookup(key) {
        Some(id) => match &ctx.request.values[id] {
            ReqVal::Rows(n) => Some(1 <= j && j <= *n),
            _ => Some(false),
        },
        None => None,
    }
}

/// What the caller of the rule of `given` knows of a path that the supplied value names.
pub struct KnownPath {
    pub path: usize,
    /// The definition of the site at the path.
    pub site: Option<usize>,
    pub class: PathClass,
    /// The instance that finding the instance at the path gives: that at the path when the request
    /// makes every row on it, or that of the first list on it that may yet be given. None for a
    /// path that is wrong.
    pub instance: Option<usize>,
    /// The places read to find that instance, when the caller wants them among the reads of the
    /// rule.
    pub reads: Vec<Place>,
}

/// What the caller of the rule of `given` knows of the paths that the supplied value names, so that
/// the rule does not follow them.
pub struct KnownPaths {
    /// A path to its position in `paths`.
    pub index: PathIndex,
    pub paths: Vec<KnownPath>,
}

impl KnownPaths {
    pub fn new() -> KnownPaths {
        KnownPaths {
            index: PathIndex::new(),
            paths: Vec::new(),
        }
    }

    /// The path that is followed for the path at the position `i` of `paths`: itself when the request
    /// makes every row on it, the path to the first list on it that may yet be given, or none.
    pub fn followed(&self, i: usize) -> Option<usize> {
        match self.paths[i].class {
            PathClass::Made => Some(self.paths[i].path),
            PathClass::Pending(before, _) => Some(before),
            PathClass::Wrong => None,
        }
    }

    /// What is known of a path that the value names.
    pub fn of(&self, path: usize) -> &KnownPath {
        match self.index.get(path, 0) {
            Some(k) => &self.paths[k],
            None => panic!("BUG: every path that the supplied value names is known"),
        }
    }
}

impl Default for KnownPaths {
    fn default() -> KnownPaths {
        KnownPaths::new()
    }
}

/// The instance that the application `n` makes in an instance at a site, and the place read, or the
/// place that is needed.
pub fn application_at(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    instance: usize,
    n: usize,
) -> Result<(usize, Place), Place> {
    let d = instance_definition(heap, instance);
    let (owner, e) = match ctx.application(d, n) {
        Some(x) => x,
        None => panic!("BUG: no rule applies: a site path names an application"),
    };
    let frame = make_frame(heap, instance, owner);
    let p = Place { frame, expr: e };
    match get(memo, p) {
        None => Err(p),
        Some(Outcome::Val(v)) => match instance_of_value(heap, v) {
            Some(j) => Ok((j, p)),
            None => panic!("BUG: no rule applies: an application is an instance"),
        },
        Some(Outcome::Violation(_)) => {
            panic!("BUG: no rule applies: an application is an instance")
        }
    }
}

/// The row at the position `k` of the list of the member `l` of an instance at a site, and the
/// places read, or the place that is needed.
pub fn row_of(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    instance: usize,
    l: usize,
    k: usize,
) -> Result<(usize, Vec<Place>), Place> {
    if k == 0 {
        panic!("BUG: no rule applies: the position of a row on a site path is at least 1");
    }
    let d = instance_definition(heap, instance);
    let expr = match ctx.member(d, l) {
        Some(m) => m.expr,
        None => panic!("BUG: no rule applies: a row is of a member"),
    };
    let mp = member_place(heap, instance, l, expr);
    let rows = match get(memo, mp) {
        None => return Err(mp),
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
        Forced::Need(p) => return Err(p),
        Forced::Got(rt, o) => (rt, o),
    };
    let next = match o {
        Outcome::Val(v) => match instance_of_value(heap, v) {
            Some(j) => j,
            None => panic!("BUG: no rule applies: a row is an instance"),
        },
        Outcome::Violation(_) => panic!("BUG: no rule applies: a row is an instance"),
    };
    let mut reads = Vec::new();
    reads.push(mp);
    reads.extend_from_slice(&rt);
    Ok((next, reads))
}

/// What a path gives when an amount names it (Lean `PathRead`): the instance, or the violation
/// that the list of its rows is `present`, with the places read; or the place that is needed.
fn path_read(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    to: &KnownPath,
) -> Result<(Vec<Place>, Outcome), Place> {
    let i = match to.instance {
        Some(i) => i,
        None => panic!("BUG: the instance on a path that is read is known"),
    };
    let mut reads = copy_places(&to.reads);
    match to.class {
        PathClass::Made => Ok((reads, Outcome::Val(value_inst(heap, i)))),
        PathClass::Pending(_, label) => {
            let d = instance_definition(heap, i);
            let expr = match ctx.member(d, label) {
                Some(m) => m.expr,
                None => panic!("BUG: no rule applies: a pending list is a member"),
            };
            if instance_argument(heap, i, label).is_some() {
                panic!("BUG: no rule applies: no argument binds a list that is not sealed");
            }
            let mp = member_place(heap, i, label, expr);
            match get(memo, mp) {
                None => Err(mp),
                Some(o) => {
                    reads.push(mp);
                    Ok((reads, o))
                }
            }
        }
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
    known: &KnownPaths,
    s: &Sup,
    q: usize,
) -> Result<(Vec<Place>, Outcome), Place> {
    let to = known.of(q);
    match to.class {
        PathClass::Wrong => {
            let o = raise(ctx, heap, s.frame, Requirement::Shape(copy_ty(&s.ty)));
            Ok((Vec::new(), o))
        }
        _ => path_read(ctx, heap, memo, to),
    }
}

/// An amount: what each path it names gives, then the size of each unit in the instances that
/// are values, and the outcome of all of them as a strict operator (Lean `ReadsSup.amount`).
fn reads_amount(
    ctx: Ctx,
    heap: &mut Heap,
    memo: &Memo,
    known: &KnownPaths,
    s: &Sup,
    n: &Rational,
    fs: &[ReqFactor],
) -> Stepped {
    let mut reads: Vec<Place> = Vec::new();
    let mut os: Vec<Outcome> = Vec::new();
    let mut i = 0;
    while i < fs.len() {
        match read_factor(ctx, heap, memo, known, s, fs[i].path) {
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
