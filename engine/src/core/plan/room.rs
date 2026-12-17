//! The room of `query` and `must` (`engine/verification/lean/Specification/Ir/Room.lean`): a static count of what
//! the query may hold, per occurrence of the program, and the bytes of the vectors of its run
//! (`Program.queryRoom`); and the room of the Hermite normal form of the query (`Program.HnfRoom`).
//! Planning rejects a program whose room is above `ROOM_CAP` (`Room.roomCap`), and one with a member
//! whose unit vectors make `member` meet an integer of more than `hnf::ROOM_LIMBS` limbs.
//!
//! Every count is a natural number in the Lean and a `u128` saturated at `CAP` here, with `sat_add`,
//! `sat_mul`, `max` and `min`. Each of them commutes with `clamp(x) = min(x, CAP)`, and so does every
//! function built from them, so a count here is `clamp` of the count of the Lean (the argument of the
//! header of `bound.rs`); `ROOM_CAP` is below `CAP`, so `clamp(x) <= ROOM_CAP` exactly when
//! `x <= ROOM_CAP`.
//!
//! `Room.mc n d l`, the counts of a member with `n` rows left, is defined by well-founded recursion
//! on the rank of its evidence, the rows left and its layer. It reads the members of a lower rank
//! with `N + 1` rows left (`low`, and the arguments), those of its rank and a lower layer with `n`
//! (`low`, the names), and those of a rank not above it with `n - 1` (`row`, none at `n = 0`).
//! `member_counts` counts them in that order: a round for each rank from the lowest counts the
//! members of that rank and below with `0, 1, ...` rows left, each level from the one before.
//!
//! The Lean defines other counts by fuel. Each is a sequence `x (k + 1) = step (x k)` of a step that
//! reads nothing else, so where a step gives the value it was given, every later step gives it too:
//! the loops here stop there, and their value is that at the fuel. The levels of a round of
//! `member_counts` are such a sequence too (`n` to `n + 1`, from `n = 0`).
//! - `Room.rhoF`, `Room.regionF`, `Room.ownF` (`row_depths`, `region_frames`, `own_frames`).
//!
//! `Room.cntF` and `Room.occWF` recurse on the parts of an expression with fuel `sizeOf e + 1`, which
//! the parts never run out of; here they are walks with an explicit stack. The frames of an
//! occurrence of a region (`occWF` with `reg`) are those of the root of its definition times a
//! weight that is the product of `len al + 1` over the bodies that hold it, so the frames of the
//! applications and of the producers of elements of a region are computed from these weights
//! (`Shape`), as `clamp(F * w) = clamp(F * clamp(w))`.

use crate::eval::context::{member_ann_table, member_table, tables_of, Ctx};
use crate::eval::query::graph::{amount_dimension, unit_candidates, unit_vectors};
use crate::eval::query::hnf::{member_room, ROOM_LIMBS};
use crate::eval::request::Request;
use crate::ir::annotations::Annotations;
use crate::ir::program::{Definition, Node, Program};
use crate::ir::syntax::{Elem, Ty};
use crate::plan::bound::{program_bound, row_count, sat_add, sat_mul};
use crate::plan::measures::member_ty;
use crate::plan::occurrences::{
    body_op, children, node_parts, root_annotation, roots_of, Occurrence,
};
use crate::plan::{
    ann_layer, ann_length, ann_part, ann_parts_len, ann_rank, ann_total, is_first_member,
    member_ann, AnnRef,
};

/// The most bytes the room of the query may be (`Room.roomCap`, `2^61`).
pub const ROOM_CAP: u128 = 1 << 61;

/// The world constant of `must` (`Room.Cm`).
const CM: u128 = 3;

/// `Room.cellsSize`: the cells of a place that checks the size of a unit (`cellsSize_eq`).
const CELLS_SIZE: u128 = 67;

/// `Room.runsSize`: the runs of the abstract step at a place that checks the size of a unit,
/// `1 + Occ.rrOne` of it (`runsSize_eq`).
pub(crate) const RUNS_SIZE: u128 = 2;

/// `Room.kHeap`: the cells of the machine's heap per entry and per entry of its law.
const K_HEAP: u128 = (1 << 30) + (1 << 26) + 28 + 3;

/// `Room.reqCap`: the cells of the request together.
const REQ_CAP: u128 = 1 << 40;

/// `Room.factors`: the factors a request may supply, each of at least 24 cells.
const FACTORS: u128 = REQ_CAP / 24;

/// The bytes of the elements of the vectors of the query (`Room.b*`).
const B_USIZE: u128 = 8;
const B_PLACE: u128 = 16;
const B_OUTCOME: u128 = 16;
const B_OPT_USIZE: u128 = 16;
const B_SWAP: u128 = 16;
const B_EDGE: u128 = 24;
const B_VEC: u128 = 24;
const B_CLASS_EDGE: u128 = 24;
const B_KEY_ENTRY: u128 = 32;
const B_ENTRY: u128 = 32;
const B_INTEGER: u128 = 32;
const B_CONTEXT: u128 = 48;
const B_GIVEN_AT: u128 = 64;
const B_ID_SET: u128 = 72;
const B_KEY_SET: u128 = 72;
const B_REACHED: u128 = 80;
const B_GLOBAL_STEP: u128 = 88;
const B_CELL: u128 = 96;
const B_RECORD: u128 = 448;
const B_LIMB: u128 = 4;

/// Bounds on the record of a place (`Room.Cnt`): its values, the instances that the elements of its
/// lists may force to, its element thunks, its families, the instances that one element of its
/// lists may force to, and the families of the place of one element of its lists.
#[derive(Clone, Copy)]
pub struct Cnt {
    pub v: u128,
    pub ei: u128,
    pub el: u128,
    pub fa: u128,
    pub ee: u128,
    pub fe: u128,
}

/// `Cnt.zero`.
fn cnt_zero() -> Cnt {
    Cnt {
        v: 0,
        ei: 0,
        el: 0,
        fa: 0,
        ee: 0,
        fe: 0,
    }
}

/// `Cnt.one`.
fn cnt_one() -> Cnt {
    Cnt {
        v: 1,
        ei: 0,
        el: 0,
        fa: 0,
        ee: 0,
        fe: 0,
    }
}

/// The greater of two counts.
fn max(a: u128, b: u128) -> u128 {
    if a < b {
        b
    } else {
        a
    }
}

/// The smaller of two counts.
fn min(a: u128, b: u128) -> u128 {
    if a < b {
        a
    } else {
        b
    }
}

/// `Cnt.add`.
fn cnt_add(x: Cnt, y: Cnt) -> Cnt {
    Cnt {
        v: sat_add(x.v, y.v),
        ei: sat_add(x.ei, y.ei),
        el: sat_add(x.el, y.el),
        fa: sat_add(x.fa, y.fa),
        ee: max(x.ee, y.ee),
        fe: max(x.fe, y.fe),
    }
}

/// `Cnt.sup`.
fn cnt_sup(x: Cnt, y: Cnt) -> Cnt {
    Cnt {
        v: max(x.v, y.v),
        ei: max(x.ei, y.ei),
        el: max(x.el, y.el),
        fa: max(x.fa, y.fa),
        ee: max(x.ee, y.ee),
        fe: max(x.fe, y.fe),
    }
}

/// `Cnt.scale`.
fn cnt_scale(k: u128, x: Cnt) -> Cnt {
    Cnt {
        v: sat_mul(k, x.v),
        ei: sat_mul(k, x.ei),
        el: sat_mul(k, x.el),
        fa: sat_mul(k, x.fa),
        ee: x.ee,
        fe: x.fe,
    }
}

/// `Cnt.own`: a count with the place itself among its families.
fn own(x: Cnt) -> Cnt {
    Cnt {
        v: x.v,
        ei: x.ei,
        el: x.el,
        fa: sat_add(x.fa, 1),
        ee: x.ee,
        fe: x.fe,
    }
}

/// Two counts are equal.
fn cnt_same(x: Cnt, y: Cnt) -> bool {
    x.v == y.v && x.ei == y.ei && x.el == y.el && x.fa == y.fa && x.ee == y.ee && x.fe == y.fe
}

/// Counts by definition and label (`Nat → Nat → Cnt`): for each definition, labels with their
/// counts; a definition and a label with no entry count zero.
type Table = Vec<Vec<(usize, Cnt)>>;

/// A table with no entry for each of `n` definitions: every count zero.
fn empty_table(n: usize) -> Table {
    let mut out = Vec::new();
    let mut d = 0;
    while d < n {
        out.push(Vec::new());
        d += 1;
    }
    out
}

/// The count of the label `l` of the definition `d`: its first entry, zero when it has none.
fn lookup(table: &[Vec<(usize, Cnt)>], d: usize, l: usize) -> Cnt {
    let mut out = cnt_zero();
    let n = if d < table.len() { table[d].len() } else { 0 };
    let mut found = false;
    let mut i = 0;
    while !found && i < n {
        if table[d][i].0 == l {
            out = table[d][i].1;
            found = true;
        }
        i += 1;
    }
    out
}

/// Puts the greatest of a count and the entry of a label of a definition `d < table.len()` in that
/// entry, which it makes when there is none.
fn sup_into(table: &mut [Vec<(usize, Cnt)>], d: usize, l: usize, c: Cnt) {
    let n = table[d].len();
    let mut at = n;
    let mut i = 0;
    while at == n && i < n {
        if table[d][i].0 == l {
            at = i;
        }
        i += 1;
    }
    if at < n {
        table[d][at].1 = cnt_sup(table[d][at].1, c);
    } else {
        table[d].push((l, c));
    }
}

/// Two tables have the same entries.
fn same_table(a: &[Vec<(usize, Cnt)>], b: &[Vec<(usize, Cnt)>]) -> bool {
    let mut same = a.len() == b.len();
    let mut d = 0;
    while same && d < a.len() {
        same = a[d].len() == b[d].len();
        let mut i = 0;
        while same && i < a[d].len() {
            same = a[d][i].0 == b[d][i].0 && cnt_same(a[d][i].1, b[d][i].1);
            i += 1;
        }
        d += 1;
    }
    same
}

/// Two lists of counts are equal.
pub(super) fn same_counts(a: &[u128], b: &[u128]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        same = a[i] == b[i];
        i += 1;
    }
    same
}

/// `n` zeros.
fn zeros(n: usize) -> Vec<u128> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        out.push(0);
        i += 1;
    }
    out
}

/// `Room.len`: the length of the evidence and one.
fn len(annotations: &Annotations, a: AnnRef) -> u128 {
    sat_add(ann_length(annotations, a) as u128, 1)
}

/// The part `i` of the evidence, or the default tree when it has none (`a.parts.getD i default`).
fn part_or_default(annotations: &Annotations, a: AnnRef, i: usize) -> AnnRef {
    if i < ann_parts_len(annotations, a) {
        ann_part(annotations, a, i)
    } else {
        AnnRef::Default
    }
}

/// The operand `j` of the enclosing list operators, the innermost first (`E.ops.getD j Cnt.zero`);
/// `ops` has the innermost last.
fn op_at(ops: &[Cnt], j: usize) -> Cnt {
    if j < ops.len() {
        ops[ops.len() - 1 - j]
    } else {
        cnt_zero()
    }
}

/// The expression is a `map`.
fn is_map(node: &Node) -> bool {
    matches!(node, Node::Map(_, _))
}

/// The count of the expression reads the count of its body with its operand pushed, and in a
/// concrete count also abstractly (`Room.cntF`): a `map` or a `product`.
fn counts_body(node: &Node) -> bool {
    matches!(node, Node::Map(_, _) | Node::Product(_, _))
}

/// The expression is a list expression.
fn is_list(node: &Node) -> bool {
    matches!(node, Node::List(_, _))
}

/// The expression is a `given`.
fn is_given(node: &Node) -> bool {
    matches!(node, Node::Given(_, _))
}

/// The body of a list operator has the operand pushed (`Room.occWF`, `Expr.children`): the
/// expression has an operand and a body, and the evidence two parts.
fn pushes(annotations: &Annotations, node: &Node, a: AnnRef) -> bool {
    body_op(node).is_some() && ann_parts_len(annotations, a) == 2
}

/// `Room.supplied`: a supplied list of rows, or of instances of one definition, holds at most `N`
/// request rows and the row at the position `0`.
fn supplied(program: &Program, rows: u128, d: usize, l: usize) -> Cnt {
    let many = Cnt {
        v: 1,
        ei: sat_add(rows, 1),
        el: sat_add(rows, 1),
        fa: 1,
        ee: 1,
        fe: 0,
    };
    match member_ty(program, d, l) {
        Some(Ty::List(Elem::Row(_))) => many,
        Some(Ty::List(Elem::Inst(s))) => {
            if s.len() == 1 {
                many
            } else {
                cnt_one()
            }
        }
        _ => cnt_one(),
    }
}

/// `Room.rowZero`: the element of the list `[row0]` that a supplied list of rows, or of instances
/// of one definition, holds while a request may still supply it: one element, of one instance.
fn row_zero(program: &Program, d: usize, l: usize) -> Cnt {
    let one = Cnt {
        v: 0,
        ei: 1,
        el: 1,
        fa: 0,
        ee: 1,
        fe: 0,
    };
    match member_ty(program, d, l) {
        Some(Ty::List(Elem::Row(_))) => one,
        Some(Ty::List(Elem::Inst(s))) => {
            if s.len() == 1 {
                one
            } else {
                cnt_zero()
            }
        }
        _ => cnt_zero(),
    }
}

/// What a count reads besides the expression and the operands (`Room.Env`): the program, its
/// evidence, `N`, the definition, the counts of the members of a lower rank (`low`), of the members
/// one row deeper (`row`), and of the arguments that bind a member (`arg`).
#[derive(Clone, Copy)]
struct Env<'a> {
    program: &'a Program,
    annotations: &'a Annotations,
    rows: u128,
    d: usize,
    low: &'a [Vec<(usize, Cnt)>],
    row: &'a [Vec<(usize, Cnt)>],
    arg: &'a [Vec<(usize, Cnt)>],
}

/// `Room.projCnt`: the count of the member `l` of the definitions `s` that a projection with the
/// evidence `a` reads, from `low` when the member has a lower rank, from `row` otherwise.
fn project_count(env: Env, s: &[usize], l: usize, a: AnnRef) -> Cnt {
    let mut acc = cnt_zero();
    let mut i = 0;
    while i < s.len() {
        let dd = s[i];
        let c = if ann_rank(env.annotations, member_ann(env.annotations, dd, l))
            < ann_rank(env.annotations, a)
        {
            lookup(env.low, dd, l)
        } else {
            lookup(env.row, dd, l)
        };
        acc = cnt_sup(acc, c);
        i += 1;
    }
    acc
}

/// The count of an expression reads the count of its part `i` (`Room.cntF`): every element of a
/// list, both parts of `append`, `map`, `product` and `range`, the operand of the other list
/// operators, of a lookup, of a projection and of `lower` and `upper`, the default and the values
/// of a `choose`, and the fallback of a `given`.
fn needs_part(node: &Node, i: usize) -> bool {
    match node {
        Node::List(_, _)
        | Node::Append(_, _)
        | Node::Map(_, _)
        | Node::Product(_, _)
        | Node::Range(_, _) => true,
        Node::Filter(_, _)
        | Node::Sort(_, _, _)
        | Node::Top(_, _)
        | Node::Index(_)
        | Node::First(_)
        | Node::Last(_)
        | Node::Find(_, _)
        | Node::Lookup(_, _)
        | Node::Project(_, _, _, _)
        | Node::Lower(_)
        | Node::Upper(_)
        | Node::Given(_, _) => i == 0,
        Node::Choose(_, _, _) => i == 0 || (i >= 2 && (i / 2) * 2 == i),
        _ => false,
    }
}

/// The quantities of an occurrence read the count of its part `i` (`Room.Λ`, `Room.rd`, `Occ.kidW`,
/// `Occ.kidC`): every factor of a unit, the default and the values of a `choose`, and the operand of
/// a projection, of `first`, `last`, `find`, `lookup`, `unique` and `index`.
fn quantities_need_part(node: &Node, i: usize) -> bool {
    match node {
        Node::Unit(_) => true,
        Node::Choose(_, _, _) => i == 0 || (i >= 2 && (i / 2) * 2 == i),
        Node::Project(_, _, _, _)
        | Node::First(_)
        | Node::Last(_)
        | Node::Find(_, _)
        | Node::Lookup(_, _)
        | Node::Unique(_)
        | Node::Index(_) => i == 0,
        _ => false,
    }
}

/// The count of an expression from the counts of its parts (`Room.cntF` at one node): `kids[at + i]`
/// is the count of the part `i` where `needs_part` says so, the body of a `map` with its operand
/// pushed; `ops` are the operands of the enclosing list operators, the innermost last; `conc` is
/// whether the count is concrete.
fn node_count(
    env: Env,
    ops: &[Cnt],
    node: &Node,
    a: AnnRef,
    kids: &[Cnt],
    at: usize,
    conc: bool,
) -> Cnt {
    match node {
        Node::List(es, _) => {
            let mut s: u128 = 0;
            let mut e: u128 = 0;
            let mut f: u128 = 0;
            let mut i = 0;
            while i < es.len() {
                s = sat_add(s, kids[at + i].v);
                e = max(e, kids[at + i].v);
                f = max(f, kids[at + i].fa);
                i += 1;
            }
            Cnt {
                v: 1,
                ei: s,
                el: es.len() as u128,
                fa: 1,
                ee: e,
                fe: f,
            }
        }
        Node::Append(_, _) => Cnt {
            v: 1,
            ei: sat_add(kids[at].ei, kids[at + 1].ei),
            el: sat_add(kids[at].el, kids[at + 1].el),
            fa: sat_add(sat_add(kids[at].fa, kids[at + 1].fa), 1),
            ee: max(kids[at].ee, kids[at + 1].ee),
            fe: max(kids[at].fe, kids[at + 1].fe),
        },
        Node::Map(_, _) => {
            let al = len(env.annotations, part_or_default(env.annotations, a, 0));
            // the body at the unknown element, when the operand may change (`ElemFrom.map`): counted
            // abstractly, a part of its own in a concrete count
            let body_a = if conc { kids[at + 2] } else { kids[at + 1] };
            Cnt {
                v: 1,
                ei: max(sat_mul(al, kids[at + 1].v), body_a.v),
                el: al,
                fa: 1,
                ee: max(kids[at + 1].v, body_a.v),
                fe: max(kids[at + 1].fa, body_a.fa),
            }
        }
        Node::Product(_, _) => {
            let al = len(env.annotations, part_or_default(env.annotations, a, 0));
            // the body at each position of each list of the operand, or at the unknown element when
            // the operand may change: counted abstractly, a part of its own in a concrete count
            let body_a = if conc { kids[at + 2] } else { kids[at + 1] };
            Cnt {
                v: 1,
                ei: 0,
                el: 0,
                fa: sat_add(
                    1,
                    max(sat_mul(sat_mul(kids[at].v, al), kids[at + 1].fa), body_a.fa),
                ),
                ee: 0,
                fe: 0,
            }
        }
        Node::Filter(_, _) | Node::Sort(_, _, _) | Node::Top(_, _) | Node::Index(_) => Cnt {
            v: 1,
            ei: kids[at].ei,
            el: kids[at].el,
            fa: sat_add(kids[at].fa, 1),
            ee: kids[at].ee,
            fe: kids[at].fe,
        },
        Node::First(_) | Node::Last(_) | Node::Find(_, _) | Node::Lookup(_, _) => Cnt {
            v: sat_add(1, kids[at].ei),
            ei: 0,
            el: 0,
            fa: sat_add(1, sat_mul(kids[at].el, kids[at].fe)),
            ee: 0,
            fe: 0,
        },
        Node::Choose(_, bs, _) => {
            let mut c = kids[at];
            let mut i = 0;
            while i < bs.len() {
                c = cnt_add(c, kids[at + 2 * i + 2]);
                i += 1;
            }
            own(c)
        }
        Node::Name(l) => own(lookup(env.low, env.d, *l)),
        Node::Binder(j) => {
            let op = op_at(ops, *j);
            let x = if conc { op.ee } else { op.ei };
            let f = if conc { op.fe } else { sat_mul(op.el, op.fe) };
            Cnt {
                v: sat_add(1, x),
                ei: 0,
                el: 0,
                fa: sat_add(1, f),
                ee: 0,
                fe: 0,
            }
        }
        Node::Given(l, fb) => {
            let fallback = if fb.is_some() {
                cnt_add(kids[at], row_zero(env.program, env.d, *l))
            } else {
                cnt_zero()
            };
            let c = cnt_sup(
                cnt_sup(fallback, lookup(env.arg, env.d, *l)),
                supplied(env.program, env.rows, env.d, *l),
            );
            Cnt {
                v: max(c.v, 1),
                ei: c.ei,
                el: c.el,
                fa: sat_add(c.fa, 1),
                ee: c.ee,
                fe: c.fe,
            }
        }
        Node::Project(_, l, s, _) => own(cnt_sup(
            cnt_scale(kids[at].v, project_count(env, s, *l, a)),
            cnt_one(),
        )),
        Node::Range(_, _) => Cnt {
            v: 1,
            ei: 0,
            el: 0,
            fa: sat_add(sat_add(kids[at].fa, kids[at + 1].fa), 1),
            ee: 0,
            fe: 0,
        },
        Node::Lower(_) | Node::Upper(_) => Cnt {
            v: 1,
            ei: 0,
            el: 0,
            fa: sat_add(kids[at].fa, 1),
            ee: 0,
            fe: 0,
        },
        _ => Cnt {
            v: 1,
            ei: 0,
            el: 0,
            fa: 1,
            ee: 0,
            fe: 0,
        },
    }
}

/// A node of the walk of `count_of`: the expression, its evidence, where its parts start in the
/// list of parts and how many it has, the next part, where the counts of its parts start, and
/// whether the operand of its body is pushed.
#[derive(Clone, Copy)]
struct Part {
    expr: usize,
    ann: AnnRef,
    start: usize,
    count: usize,
    next: usize,
    vals: usize,
    pushed: bool,
    conc: bool,
}

/// The parts that `count_of` walks of an expression, counted abstractly or concretely (`conc`):
/// its parts, and the body of a `map` or a `product` again in a concrete count, counted abstractly
/// (the body at the unknown element).
fn count_parts(node: &Node, conc: bool) -> Vec<usize> {
    let mut ps = node_parts(node);
    if conc && counts_body(node) {
        let b = ps[1];
        ps.push(b);
    }
    ps
}

/// `Room.cntB`: the count of an expression with its evidence, abstract or concrete (`conc`), with
/// the operands of the enclosing list operators `base` (the innermost last). A part that the count
/// reads is counted with the part of the evidence at its position or the default tree, the body of
/// a `map` with its operand pushed (in a concrete count also abstractly, `count_parts`); a part it
/// does not read stands as zero.
fn count_of(env: Env, base: &[Cnt], expr: usize, ann: AnnRef, conc: bool) -> Cnt {
    let nodes = &env.program.exprs.nodes;
    let an = env.annotations;
    let mut ops: Vec<Cnt> = Vec::new();
    ops.extend_from_slice(base);
    let mut ids: Vec<usize> = Vec::new();
    let mut vals: Vec<Cnt> = Vec::new();
    let mut stack: Vec<Part> = Vec::new();
    let parts = count_parts(&nodes[expr], conc);
    ids.extend_from_slice(&parts);
    stack.push(Part {
        expr,
        ann,
        start: 0,
        count: parts.len(),
        next: 0,
        vals: 0,
        pushed: false,
        conc,
    });
    // the walk is the first `top` items of the stack; an item above is stale
    let mut top = 1;
    let mut result = cnt_zero();
    while top > 0 {
        let f = stack[top - 1];
        if f.next < f.count {
            let i = f.next;
            stack[top - 1].next = i + 1;
            let node = &nodes[f.expr];
            if needs_part(node, i) {
                if i == 1 && counts_body(node) {
                    ops.push(vals[f.vals]);
                    stack[top - 1].pushed = true;
                }
                // the body of a `map` or a `product` again, abstractly, with the evidence of the body
                let again = i == 2 && counts_body(node);
                let child = ids[f.start + i];
                let child_conc = f.conc && !again;
                let child_parts = count_parts(&nodes[child], child_conc);
                let g = Part {
                    expr: child,
                    ann: part_or_default(an, f.ann, if again { 1 } else { i }),
                    start: ids.len(),
                    count: child_parts.len(),
                    next: 0,
                    vals: vals.len(),
                    pushed: false,
                    conc: child_conc,
                };
                ids.extend_from_slice(&child_parts);
                if top < stack.len() {
                    stack[top] = g;
                } else {
                    stack.push(g);
                }
                top += 1;
            } else {
                vals.push(cnt_zero());
            }
        } else {
            top -= 1;
            if f.pushed {
                let n = ops.len();
                ops.resize(n - 1, cnt_zero());
            }
            let value = node_count(env, &ops, &nodes[f.expr], f.ann, &vals, f.vals, f.conc);
            vals.resize(f.vals, cnt_zero());
            ids.resize(f.start, 0);
            if top == 0 {
                result = value;
            } else {
                vals.push(value);
            }
        }
    }
    result
}

/// The most keys of a definition (`Room.κ`).
fn most_keys(program: &Program) -> u128 {
    let mut keys: u128 = 0;
    let mut d = 0;
    while d < program.definitions.len() {
        keys = max(keys, program.definitions[d].key.len() as u128);
        d += 1;
    }
    keys
}

/// The units of the program, the rows of its tables (`Room.U`).
fn units(program: &Program) -> u128 {
    let mut n: u128 = 0;
    let mut d = 0;
    while d < program.definitions.len() {
        n = sat_add(n, row_count(program, d) as u128);
        d += 1;
    }
    n
}

/// `Room.Λ`: the leaves of one search at a place of the occurrence, abstract or concrete; `kids` are
/// the counts of the parts where `quantities_need_part` says so, `value` the count of the expression.
fn leaves(env: Env, node: &Node, a: AnnRef, kids: &[Cnt], value: Cnt) -> u128 {
    match node {
        Node::And(_) | Node::Or(_) => 0,
        Node::Choose(_, bs, _) => {
            let mut s: u128 = 0;
            let mut i = 0;
            while i < bs.len() {
                s = sat_add(s, sat_add(4, kids[2 * i + 2].v));
                i += 1;
            }
            sat_add(sat_add(s, 3), kids[0].v)
        }
        Node::Unit(fs) => {
            let mut p: u128 = 1;
            let mut j = 0;
            while j < fs.len() {
                p = sat_mul(p, sat_add(1, kids[j].v));
                j += 1;
            }
            p
        }
        Node::Name(_) | Node::Binder(_) | Node::Given(_, _) => sat_add(1, value.v),
        Node::Project(_, l, s, _) => sat_add(
            1,
            sat_mul(kids[0].v, sat_add(1, project_count(env, s, *l, a).v)),
        ),
        Node::First(_) | Node::Last(_) => sat_add(2, value.v),
        _ => 1,
    }
}

/// `Room.rd`: the distinct places one run of the abstract step may read. At a `given`: the
/// argument or the fallback, or what reading a supplied value may read (`sup`, `Room.supRd` of its
/// member).
fn reads(
    annotations: &Annotations,
    keys: u128,
    node: &Node,
    a: AnnRef,
    kids: &[Cnt],
    sup: u128,
) -> u128 {
    let al = len(annotations, part_or_default(annotations, a, 0));
    match node {
        Node::Boolean(_)
        | Node::Number(_)
        | Node::Text(_)
        | Node::SelfInstance
        | Node::Apply(_, _, _)
        | Node::List(_, _) => 0,
        Node::Name(_) | Node::Binder(_) | Node::SizeOf(_, _) | Node::Map(_, _) => 1,
        Node::Given(_, _) => max(1, sup),
        Node::Project(_, _, _, _) => sat_add(1, kids[0].v),
        Node::Unit(fs) => {
            let mut s = fs.len() as u128;
            let mut j = 0;
            while j < fs.len() {
                s = sat_add(s, kids[j].v);
                j += 1;
            }
            s
        }
        Node::Prim(_, _)
        | Node::Violate(_, _, _)
        | Node::Range(_, _)
        | Node::Lower(_)
        | Node::Upper(_)
        | Node::Member(_, _)
        | Node::And(_)
        | Node::Or(_)
        | Node::Choose(_, _, _) => node_parts(node).len() as u128,
        Node::Append(_, _) | Node::Top(_, _) | Node::First(_) | Node::Last(_) => 2,
        Node::Filter(_, _)
        | Node::Sort(_, _, _)
        | Node::Sum(_, _, _)
        | Node::Product(_, _)
        | Node::Any(_, _)
        | Node::All(_, _) => sat_add(1, al),
        Node::Find(_, _) => sat_add(1, sat_mul(2, al)),
        Node::Unique(_) | Node::Index(_) => sat_add(1, sat_mul(al, sat_add(1, keys))),
        Node::Lookup(_, ks) => sat_add(1, ks.len() as u128),
    }
}

/// `Room.rd1`: the reads of `rd` per element of the operand of a list operator.
fn reads_per_element(keys: u128, node: &Node) -> u128 {
    match node {
        Node::Filter(_, _)
        | Node::Sort(_, _, _)
        | Node::Sum(_, _, _)
        | Node::Product(_, _)
        | Node::Any(_, _)
        | Node::All(_, _) => 1,
        Node::Find(_, _) => 2,
        Node::Unique(_) | Node::Index(_) => sat_add(1, keys),
        _ => 0,
    }
}

/// `Room.rd0`: the reads of `rd` that do not depend on the length of the operand.
fn reads_fixed(
    annotations: &Annotations,
    keys: u128,
    node: &Node,
    a: AnnRef,
    kids: &[Cnt],
    sup: u128,
) -> u128 {
    match node {
        Node::Filter(_, _)
        | Node::Sort(_, _, _)
        | Node::Sum(_, _, _)
        | Node::Product(_, _)
        | Node::Any(_, _)
        | Node::All(_, _)
        | Node::Find(_, _)
        | Node::Unique(_)
        | Node::Index(_) => 1,
        _ => reads(annotations, keys, node, a, kids, sup),
    }
}

/// `Room.rc`: the reads of one `step` call, the per element reads aside, from `rd0`.
fn call_reads(node: &Node, fixed: u128) -> u128 {
    match node {
        Node::Project(_, _, _, _) => 2,
        Node::Unit(fs) => sat_mul(2, fs.len() as u128),
        _ => fixed,
    }
}

/// `Room.shape`: the cells of making an application or a unit, with `ops` operands in scope.
fn shape(node: &Node, ops: u128) -> u128 {
    match node {
        Node::Apply(_, _, args) => sat_add(args.len() as u128, ops),
        Node::Unit(fs) => fs.len() as u128,
        _ => 0,
    }
}

/// For an enclosing list operator (`Room.Abs`): the places of the occurrence at the position `0`
/// of that operator, and the elements of its operand over those places together.
#[derive(Clone, Copy)]
struct Abs {
    a: u128,
    t: u128,
}

/// `Occ.absT`: the elements that the binder `j` is bound to over the places together; `abs` has the
/// innermost last.
fn abs_t(abs: &[Abs], j: usize) -> u128 {
    if j < abs.len() {
        abs[abs.len() - 1 - j].t
    } else {
        0
    }
}

/// What a walk of the occurrences reads: the counts of the members (`low`, `row`) and of the
/// arguments, `N`, whether the frames are those of a region (`reg`), the most keys, for the ids
/// that the places materialize, `1 + rrfaE` (`e1`), `memRF` by definition and label (`mem`) and
/// `memMax`, and the reads of a supplied value by definition and label (`sup`, `Room.supRd`).
#[derive(Clone, Copy)]
struct Walk<'a> {
    program: &'a Program,
    annotations: &'a Annotations,
    rows: u128,
    low: &'a [Vec<(usize, Cnt)>],
    row: &'a [Vec<(usize, Cnt)>],
    arg: &'a [Vec<(usize, Cnt)>],
    reg: bool,
    keys: u128,
    e1: u128,
    mem: &'a [Vec<(usize, u128)>],
    mem_max: u128,
    sup: &'a [Vec<(usize, u128)>],
}

/// What the walks of the occurrences fold: the greatest counts, length, parts and binders around
/// an application (`Room.maxOcc`),
/// the greatest reads of a run and of a record (`Room.rdmax`, `Room.rrmax`), the sums of the cells
/// (`Occ.cells`), of the cells of every run (`Occ.runs` times `Occ.cells`), of the reads of the
/// records (`Occ.rr`), of the materialized ids (`Occ.mat`) and of the frames, the greatest reads
/// and families of an element (`Room.rrfaE`), the counts of the arguments of the applications
/// (`Room.argCnt`), and the reads and families of the last root (`Room.memRF`).
struct Folds {
    vmax: u128,
    eimax: u128,
    elmax: u128,
    famax: u128,
    lmax: u128,
    partsmax: u128,
    binmax: u128,
    rdmax: u128,
    rrmax: u128,
    cells: u128,
    cells_runs: u128,
    rr: u128,
    mat: u128,
    places: u128,
    rrfa: u128,
    args: Table,
    root: u128,
    /// `1 + Occ.rrOne` of the last occurrence folded, and per occurrence of the walk of the
    /// program its expression with it (tests).
    #[cfg(test)]
    last_runs: u128,
    #[cfg(test)]
    runs: Vec<(usize, u128)>,
    /// Per occurrence of the walk of the program its expression with `v` of its concrete count
    /// (`Room.cntB` with `true` in `Occ.C`) (tests).
    #[cfg(test)]
    values: Vec<(usize, u128)>,
}

/// Folds with nothing folded, for `n` definitions.
fn new_folds(n: usize) -> Folds {
    Folds {
        vmax: 0,
        eimax: 0,
        elmax: 0,
        famax: 0,
        lmax: 0,
        partsmax: 0,
        binmax: 0,
        rdmax: 0,
        rrmax: 0,
        cells: 0,
        cells_runs: 0,
        rr: 0,
        mat: 0,
        places: 0,
        rrfa: 0,
        args: empty_table(n),
        root: 0,
        #[cfg(test)]
        last_runs: 0,
        #[cfg(test)]
        runs: Vec::new(),
        #[cfg(test)]
        values: Vec::new(),
    }
}

/// `memRF dd l`: its first entry, zero when it has none.
fn mem_of(mem: &[Vec<(usize, u128)>], d: usize, l: usize) -> u128 {
    let mut out = 0;
    let n = if d < mem.len() { mem[d].len() } else { 0 };
    let mut found = false;
    let mut i = 0;
    while !found && i < n {
        if mem[d][i].0 == l {
            out = mem[d][i].1;
            found = true;
        }
        i += 1;
    }
    out
}

/// An occurrence as its quantities read it (`Room.Occ`): the expression and its evidence, its
/// frames, the places at the position `0` of an enclosing list operator (`Occ.sa`), the abstract
/// frames, the abstract operands, the counts of its parts and of itself (abstract `W` and concrete
/// `C`), the number of its parts with evidence, and whether it is a producer of elements.
#[derive(Clone, Copy)]
struct Site<'a> {
    node: &'a Node,
    a: AnnRef,
    f: u128,
    sa: u128,
    abs: &'a [Abs],
    ops: &'a [Cnt],
    kw: &'a [Cnt],
    kc: &'a [Cnt],
    vw: Cnt,
    vc: Cnt,
    count: usize,
    prod: bool,
}

/// Folds the quantities of one occurrence into `out` (`Occ.cells`, `Occ.rr`, `Occ.rrOne`, `Occ.mat`,
/// the maxima), and returns its `rrOne` plus its families. `env` is the abstract environment of the
/// occurrence without its operands.
fn fold(w: Walk, env: Env, s: Site, out: &mut Folds) -> u128 {
    let an = w.annotations;
    let node = s.node;
    let f = s.f;
    let nops = s.ops.len() as u128;
    let al = part_or_default(an, s.a, 0);
    let len_a = len(an, s.a);
    let len_al = len(an, al);
    let total_al = ann_total(an, al) as u128;
    let r1 = reads_per_element(w.keys, node);
    // `Room.supRd` of the member of a `given`
    let sup = match node {
        Node::Given(l, _) => mem_of(w.sup, env.d, *l),
        _ => 0,
    };
    let fixed_w = reads_fixed(an, w.keys, node, s.a, s.kw, sup);
    let fixed_c = reads_fixed(an, w.keys, node, s.a, s.kc, sup);
    // `Occ.L`, `Occ.R`
    let big_l = if w.reg {
        sat_mul(f, len_al)
    } else {
        sat_add(total_al, f)
    };
    let big_r = if w.reg {
        sat_mul(f, len_a)
    } else {
        sat_add(ann_total(an, s.a) as u128, f)
    };
    // `Occ.rdC`, `Occ.rcC`, `Occ.rdW`, `Occ.rcW`
    let rd_c = sat_add(sat_mul(f, fixed_c), sat_mul(r1, big_l));
    let rc_c = sat_add(sat_mul(f, call_reads(node, fixed_c)), sat_mul(r1, big_l));
    let rd_w = sat_add(fixed_w, sat_mul(r1, len_al));
    let rc_w = sat_add(call_reads(node, fixed_w), sat_mul(r1, len_al));
    let s0 = sat_add(sat_add(16, shape(node, nops)), sat_mul(3, sat_add(4, nops)));
    let lam_c = leaves(env, node, s.a, s.kc, s.vc);
    let lam_w = leaves(env, node, s.a, s.kw, s.vw);
    let kw0 = if s.kw.is_empty() { cnt_zero() } else { s.kw[0] };
    let key_frames = match node {
        Node::Unique(_) | Node::Index(_) => sat_mul(f, sat_mul(kw0.ei, w.keys)),
        _ => 0,
    };
    // `Occ.cells`
    let concrete = sat_mul(
        lam_c,
        sat_add(sat_add(sat_mul(f, s0), sat_mul(4, rc_c)), sat_mul(4, big_r)),
    );
    let abstract_ = sat_mul(
        sat_mul(lam_w, s.sa),
        sat_add(sat_add(s0, sat_mul(4, rc_w)), sat_mul(4, len_a)),
    );
    let witnesses = sat_mul(
        sat_mul(3, sat_add(5, nops)),
        sat_add(rd_c, sat_mul(s.sa, rd_w)),
    );
    let rules = sat_add(sat_mul(sat_add(16, nops), f), key_frames);
    let cells = sat_add(sat_add(sat_add(concrete, abstract_), witnesses), rules);
    // `Occ.rrOne`
    let body = body_op(node).is_some();
    let extra_one = match node {
        Node::Binder(j) => op_at(s.ops, *j).el,
        Node::First(_) | Node::Last(_) | Node::Find(_, _) | Node::Lookup(_, _) => kw0.el,
        Node::Unique(_) | Node::Index(_) => sat_add(kw0.el, sat_mul(kw0.ei, w.keys)),
        _ => 0,
    };
    let rr_one = sat_add(sat_add(rd_w, extra_one), if body { 2 } else { 0 });
    #[cfg(test)]
    {
        out.last_runs = sat_add(1, rr_one);
    }
    if !w.reg {
        // `Occ.elS`: the element thunks of the operand over the places (a place may hold the
        // lists of several branches, so not one list's length)
        let el_s = sat_mul(f, kw0.el);
        // `Occ.rr`
        let extra = match node {
            Node::Binder(j) => abs_t(s.abs, *j),
            Node::First(_) | Node::Last(_) | Node::Find(_, _) | Node::Lookup(_, _) => el_s,
            Node::Unique(_) | Node::Index(_) => sat_add(el_s, sat_mul(f, sat_mul(kw0.ei, w.keys))),
            _ => 0,
        };
        let rr = sat_add(
            sat_add(sat_add(rd_c, sat_mul(s.sa, rd_w)), extra),
            if body { sat_mul(2, f) } else { 0 },
        );
        // `Occ.mat`
        let mat = match node {
            Node::Project(_, l, ds, _) => {
                let mut best: u128 = 0;
                let mut i = 0;
                while i < ds.len() {
                    best = max(best, mem_of(w.mem, ds[i], *l));
                    i += 1;
                }
                let kc0 = s.kc[0];
                sat_mul(
                    sat_add(sat_mul(f, kc0.v), sat_mul(s.sa, kw0.v)),
                    sat_add(1, best),
                )
            }
            Node::Binder(j) => sat_mul(abs_t(s.abs, *j), w.e1),
            Node::First(_) | Node::Last(_) | Node::Find(_, _) | Node::Lookup(_, _) => {
                sat_mul(el_s, w.e1)
            }
            Node::Unique(_) | Node::Index(_) => sat_add(
                sat_mul(el_s, w.e1),
                sat_mul(sat_mul(f, sat_mul(kw0.ei, w.keys)), sat_add(1, w.mem_max)),
            ),
            _ => 0,
        };
        out.rr = sat_add(out.rr, rr);
        out.mat = sat_add(out.mat, mat);
        if s.prod {
            out.rrfa = max(out.rrfa, sat_add(rr_one, s.vw.fa));
        }
        out.rdmax = max(out.rdmax, rd_w);
        out.rrmax = max(out.rrmax, rr_one);
        out.vmax = max(out.vmax, s.vw.v);
        out.eimax = max(out.eimax, s.vw.ei);
        out.elmax = max(out.elmax, s.vw.el);
        out.famax = max(out.famax, s.vw.fa);
        out.lmax = max(out.lmax, len_a);
        out.partsmax = max(out.partsmax, node_parts(node).len() as u128);
        // `Room.bmax`: the positions an application adds after it to the key of its instance
        let binders = match node {
            Node::Apply(_, _, _) => nops,
            _ => 0,
        };
        out.binmax = max(out.binmax, binders);
    }
    out.cells = sat_add(out.cells, cells);
    // the cells of every run of the step at a place (`Occ.runs`)
    out.cells_runs = sat_add(out.cells_runs, sat_mul(sat_add(1, rr_one), cells));
    out.places = sat_add(out.places, f);
    if let Node::Apply(g, _, args) = node {
        if *g < out.args.len() {
            let mut i = 0;
            while i < args.len() && i < s.count {
                sup_into(&mut out.args, *g, args[i].label, s.kw[i]);
                i += 1;
            }
        }
    }
    sat_add(rr_one, s.vw.fa)
}

/// The children of an occurrence (`Expr.children`), with the frames of a body in a region:
/// `F * (len al + 1)` (`Room.occWF` with `reg`).
fn kids_of(
    program: &Program,
    annotations: &Annotations,
    o: Occurrence,
    reg: bool,
) -> Vec<Occurrence> {
    let mut kids = children(program, annotations, o);
    if reg && pushes(annotations, &program.exprs.nodes[o.expr], o.ann) {
        let al = ann_part(annotations, o.ann, 0);
        kids[1].frames = sat_mul(o.frames, sat_add(len(annotations, al), 1));
    }
    kids
}

/// A node of the walk of `walk_root`: the occurrence, where its children start in the list of
/// children and how many it has, the next child, where the counts of its children start, whether
/// the operand of its body is pushed (and where the abstract frames before it are saved), and
/// whether it is a producer of elements.
#[derive(Clone, Copy)]
struct Visit {
    occ: Occurrence,
    kids: usize,
    count: usize,
    next: usize,
    vals: usize,
    pushed: bool,
    saved: usize,
    prod: bool,
}

/// The occurrences of a root of the definition `d` (`Room.occWF`), each with its abstract and
/// concrete counts (`Room.cnt`, `Room.cntB` with `true`) in its environments, folded into `out`;
/// `out.root` is the `rrOne` plus the families of the root.
fn walk_root(w: Walk, d: usize, root: Occurrence, out: &mut Folds) {
    let program = w.program;
    let an = w.annotations;
    let nodes = &program.exprs.nodes;
    let env = Env {
        program,
        annotations: an,
        rows: w.rows,
        d,
        low: w.low,
        row: w.row,
        arg: w.arg,
    };
    let mut ops_w: Vec<Cnt> = Vec::new();
    let mut ops_c: Vec<Cnt> = Vec::new();
    let mut abs: Vec<Abs> = Vec::new();
    let mut saved: Vec<Abs> = Vec::new();
    let mut kids: Vec<Occurrence> = Vec::new();
    let mut vals_w: Vec<Cnt> = Vec::new();
    let mut vals_c: Vec<Cnt> = Vec::new();
    let mut stack: Vec<Visit> = Vec::new();
    let first = kids_of(program, an, root, w.reg);
    kids.extend_from_slice(&first);
    stack.push(Visit {
        occ: root,
        kids: 0,
        count: first.len(),
        next: 0,
        vals: 0,
        pushed: false,
        saved: 0,
        prod: false,
    });
    // the walk is the first `top` items of the stack; an item above is stale
    let mut top = 1;
    while top > 0 {
        let v = stack[top - 1];
        let node = &nodes[v.occ.expr];
        if v.next < v.count {
            let i = v.next;
            stack[top - 1].next = i + 1;
            let body = pushes(an, node, v.occ.ann);
            if body && i == 1 {
                // the body: the operand pushed, the abstract frames of `occWF`
                ops_w.push(vals_w[v.vals]);
                ops_c.push(vals_c[v.vals]);
                stack[top - 1].pushed = true;
                stack[top - 1].saved = saved.len();
                saved.extend_from_slice(&abs);
                let al = ann_part(an, v.occ.ann, 0);
                let m = sat_add(len(an, al), 1);
                let mut j = 0;
                while j < abs.len() {
                    abs[j] = Abs {
                        a: sat_mul(abs[j].a, m),
                        t: sat_mul(abs[j].t, m),
                    };
                    j += 1;
                }
                let f = v.occ.frames;
                let t = sat_mul(f, vals_w[v.vals].el);
                abs.push(Abs { a: f, t });
            }
            let child = kids[v.kids + i];
            let prod = if body {
                i == 1 && is_map(node)
            } else {
                is_list(node)
            };
            let grand = kids_of(program, an, child, w.reg);
            let g = Visit {
                occ: child,
                kids: kids.len(),
                count: grand.len(),
                next: 0,
                vals: vals_w.len(),
                pushed: false,
                saved: 0,
                prod,
            };
            kids.extend_from_slice(&grand);
            if top < stack.len() {
                stack[top] = g;
            } else {
                stack.push(g);
            }
            top += 1;
        } else {
            top -= 1;
            if v.pushed {
                let k = saved.len() - v.saved;
                let mut j = 0;
                while j < k {
                    abs[j] = saved[v.saved + j];
                    j += 1;
                }
                abs.resize(k, Abs { a: 0, t: 0 });
                saved.resize(v.saved, Abs { a: 0, t: 0 });
                let n = ops_w.len();
                ops_w.resize(n - 1, cnt_zero());
                ops_c.resize(n - 1, cnt_zero());
            }
            // the counts of the parts: of the child where it is the same (`Room.kidCnt`, the body
            // of a `map` with its operand pushed), counted otherwise
            let a = v.occ.ann;
            let parts = node_parts(node);
            let pushed_here = pushes(an, node, a);
            let mut kw: Vec<Cnt> = Vec::new();
            let mut kc: Vec<Cnt> = Vec::new();
            let mut i = 0;
            while i < parts.len() {
                let map_body = counts_body(node) && i == 1;
                if i < v.count && (pushed_here || !map_body) {
                    kw.push(vals_w[v.vals + i]);
                    kc.push(vals_c[v.vals + i]);
                } else if needs_part(node, i) || quantities_need_part(node, i) {
                    let mut inner_w: Vec<Cnt> = Vec::new();
                    inner_w.extend_from_slice(&ops_w);
                    let mut inner_c: Vec<Cnt> = Vec::new();
                    inner_c.extend_from_slice(&ops_c);
                    if map_body {
                        inner_w.push(kw[0]);
                        inner_c.push(kc[0]);
                    }
                    let pa = part_or_default(an, a, i);
                    kw.push(count_of(env, &inner_w, parts[i], pa, false));
                    kc.push(count_of(env, &inner_c, parts[i], pa, true));
                } else {
                    kw.push(cnt_zero());
                    kc.push(cnt_zero());
                }
                i += 1;
            }
            let vw = node_count(env, &ops_w, node, a, &kw, 0, false);
            // a `map` or a `product`: its body at the unknown element too, counted abstractly with
            // the concrete operand pushed (`Room.cntF`)
            let vc = if counts_body(node) {
                let mut inner_c: Vec<Cnt> = Vec::new();
                inner_c.extend_from_slice(&ops_c);
                inner_c.push(kc[0]);
                let mut kx: Vec<Cnt> = Vec::new();
                kx.extend_from_slice(&kc);
                kx.push(count_of(
                    env,
                    &inner_c,
                    parts[1],
                    part_or_default(an, a, 1),
                    false,
                ));
                node_count(env, &ops_c, node, a, &kx, 0, true)
            } else {
                node_count(env, &ops_c, node, a, &kc, 0, true)
            };
            let mut sa: u128 = 0;
            let mut j = 0;
            while j < abs.len() {
                sa = sat_add(sa, abs[j].a);
                j += 1;
            }
            let site = Site {
                node,
                a,
                f: v.occ.frames,
                sa,
                abs: &abs,
                ops: &ops_w,
                kw: &kw,
                kc: &kc,
                vw,
                vc,
                count: v.count,
                prod: v.prod,
            };
            let rr_fa = fold(w, env, site, out);
            #[cfg(test)]
            if !w.reg {
                out.runs.push((v.occ.expr, out.last_runs));
                out.values.push((v.occ.expr, vc.v));
            }
            vals_w.resize(v.vals, cnt_zero());
            vals_c.resize(v.vals, cnt_zero());
            kids.resize(v.kids, v.occ);
            if top == 0 {
                out.root = rr_fa;
            } else {
                vals_w.push(vw);
                vals_c.push(vc);
            }
        }
    }
}

/// Walks the roots of every definition `p` with `frames[p]` frames (`Room.occW`), skipping the
/// definitions with no frames when `skip` (every quantity that `fold` sums of an occurrence with no
/// frames is zero in a region). `mem`, when given, is filled with `memRF` of the first member of
/// each label.
fn walk_all(
    w: Walk,
    frames: &[u128],
    skip: bool,
    mem: &mut Vec<Vec<(usize, u128)>>,
    out: &mut Folds,
) {
    let program = w.program;
    let members = member_table(program);
    let mut p = 0;
    while p < program.definitions.len() {
        let mut row: Vec<(usize, u128)> = Vec::new();
        if !skip || frames[p] > 0 {
            let roots = roots_of(program, w.annotations, p);
            let mut r = 0;
            while r < roots.len() {
                let root = Occurrence {
                    expr: roots[r].expr,
                    frames: frames[p],
                    in_body: false,
                    ann: roots[r].ann,
                };
                walk_root(w, p, root, out);
                if let Some(l) = roots[r].label {
                    if is_first_member(&members, p, l, r) {
                        row.push((l, out.root));
                    }
                }
                r += 1;
            }
        }
        mem.push(row);
        p += 1;
    }
}

/// A first member of a label of a definition (`Room.mc` counts it): the rank and the layer of its
/// evidence (`A.member d l`), its definition, its index and its label.
#[derive(Clone, Copy)]
struct Key {
    rank: usize,
    layer: usize,
    d: usize,
    member: usize,
    label: usize,
}

/// The first member of each label of each definition with its key, by definition and index.
fn member_keys(program: &Program, annotations: &Annotations) -> Vec<Key> {
    let members = member_table(program);
    let evidence = member_ann_table(annotations);
    let mut out = Vec::new();
    let mut d = 0;
    while d < program.definitions.len() {
        let mut i = 0;
        while i < program.definitions[d].members.len() {
            let label = program.definitions[d].members[i].label;
            if is_first_member(&members, d, label, i) {
                let a = root_annotation(annotations, &evidence, d, label);
                out.push(Key {
                    rank: ann_rank(annotations, a),
                    layer: ann_layer(annotations, a),
                    d,
                    member: i,
                    label,
                });
            }
            i += 1;
        }
        d += 1;
    }
    out
}

/// The least rank of a key above `last` (of any rank when `first`): whether there is one, and that
/// rank.
fn next_rank(keys: &[Key], last: usize, first: bool) -> (bool, usize) {
    let mut found = false;
    let mut best = 0;
    let mut i = 0;
    while i < keys.len() {
        let r = keys[i].rank;
        if (first || last < r) && (!found || r < best) {
            found = true;
            best = r;
        }
        i += 1;
    }
    (found, best)
}

/// The least layer of a key of the rank `rank` above `last` (of any layer when `first`): whether
/// there is one, and that layer.
fn next_layer(keys: &[Key], rank: usize, last: usize, first: bool) -> (bool, usize) {
    let mut found = false;
    let mut best = 0;
    let mut i = 0;
    while i < keys.len() {
        let y = keys[i].layer;
        if keys[i].rank == rank && (first || last < y) && (!found || y < best) {
            found = true;
            best = y;
        }
        i += 1;
    }
    (found, best)
}

/// A count of zero for each of `n` keys.
fn zero_counts(n: usize) -> Vec<Cnt> {
    let mut out = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        out.push(cnt_zero());
        i += 1;
    }
    out
}

/// Each definition contributes at most one key per declared member. Reserve
/// those slots once per table so growing a row never copies its counts.
fn member_slots(definitions: &[Definition]) -> Table {
    let mut out = Vec::with_capacity(definitions.len());
    let mut d = 0;
    while d < definitions.len() {
        out.push(Vec::with_capacity(definitions[d].members.len()));
        d += 1;
    }
    out
}

/// The table of the counts of the keys: the count `v[i]` in the entry of the label of `keys[i]` in
/// the row of its definition.
fn table_of(keys: &[Key], v: &[Cnt], definitions: &[Definition]) -> Table {
    let mut t = member_slots(definitions);
    let mut i = 0;
    while i < keys.len() {
        let k = keys[i];
        t[k.d].push((k.label, v[i]));
        i += 1;
    }
    t
}

/// Sets the count of each key of the rank `rank` to its entry in `from`.
fn take_rank(to: &mut [Cnt], from: &[Vec<(usize, Cnt)>], keys: &[Key], rank: usize) {
    let mut i = 0;
    while i < keys.len() {
        let k = keys[i];
        if k.rank == rank {
            to[i] = lookup(from, k.d, k.label);
        }
        i += 1;
    }
}

/// What one round of the counts of the members reads: the keys, the ranks of the round from the
/// lowest, the counts of the arguments of each of them (`Room.argCnt` of the members of a lower
/// rank), and the counts of the members of a rank below the last one (`fin`, with `N + 1` rows
/// left).
#[derive(Clone, Copy)]
struct Round<'a> {
    program: &'a Program,
    annotations: &'a Annotations,
    rows: u128,
    keys: &'a [Key],
    ranks: &'a [usize],
    args: &'a [Table],
    fin: &'a [Vec<(usize, Cnt)>],
}

/// The count of each key of the rank `ranks[q]` and the layer `layer` with the tables `low` and
/// `row` and the arguments of that rank, zero for every other key.
fn layer_counts(
    r: Round,
    q: usize,
    layer: usize,
    low: &[Vec<(usize, Cnt)>],
    row: &[Vec<(usize, Cnt)>],
) -> Vec<Cnt> {
    let none: Vec<Cnt> = Vec::new();
    let mut out = Vec::with_capacity(r.keys.len());
    let mut i = 0;
    while i < r.keys.len() {
        let k = r.keys[i];
        if k.rank == r.ranks[q] && k.layer == layer {
            let env = Env {
                program: r.program,
                annotations: r.annotations,
                rows: r.rows,
                d: k.d,
                low,
                row,
                arg: &r.args[q],
            };
            let expr = r.program.definitions[k.d].members[k.member].expr;
            let ann = member_ann(r.annotations, k.d, k.label);
            out.push(count_of(env, &none, expr, ann, false));
        } else {
            out.push(cnt_zero());
        }
        i += 1;
    }
    out
}

/// Sets the count in `low` and in `cur` of each key of the rank `rank` and the layer `layer` to
/// its count in `vals`.
fn put_layer(
    low: &mut [Cnt],
    cur: &mut [Cnt],
    vals: &[Cnt],
    keys: &[Key],
    rank: usize,
    layer: usize,
) {
    let mut i = 0;
    while i < keys.len() {
        let k = keys[i];
        if k.rank == rank && k.layer == layer {
            low[i] = vals[i];
            cur[i] = vals[i];
        }
        i += 1;
    }
}

/// The counts of the members of the ranks of the round with `n` rows left (`Room.mc n`): `prev`
/// holds those with `n - 1` rows left, and `first` is `n = 0`. A member is counted with `low` the
/// members of a lower rank with `N + 1` rows left (`fin`) and those of its rank and a lower layer
/// with `n` (the layers before it), `row` the members of a rank not above it with `n - 1` (none at
/// `n = 0`), and the arguments of its rank. The counts are kept by key, and made a table for each
/// layer.
fn level(r: Round, prev: &[Vec<(usize, Cnt)>], first: bool) -> Table {
    let definitions = &r.program.definitions;
    let mut cur = zero_counts(r.keys.len());
    let mut low = zero_counts(r.keys.len());
    let mut row = zero_counts(r.keys.len());
    let mut q = 0;
    while q < r.ranks.len() {
        let rank = r.ranks[q];
        if !first {
            take_rank(&mut row, prev, r.keys, rank);
        }
        let (mut more, mut layer) = next_layer(r.keys, rank, 0, true);
        // The preceding row is fixed for the rank. Only lower-layer counts change here.
        let row_t = table_of(r.keys, &row, definitions);
        while more {
            let low_t = table_of(r.keys, &low, definitions);
            let vals = layer_counts(r, q, layer, &low_t, &row_t);
            put_layer(&mut low, &mut cur, &vals, r.keys, rank, layer);
            let (m, y) = next_layer(r.keys, rank, layer, false);
            more = m;
            layer = y;
        }
        take_rank(&mut low, r.fin, r.keys, rank);
        q += 1;
    }
    table_of(r.keys, &cur, definitions)
}

/// `Room.argCnt M`: for each definition and label, the greatest count of an argument of that label
/// of an application of the definition, in every root, in the environment of its occurrence with the
/// members, the rows and the arguments read from `m`.
fn argument_counts(
    program: &Program,
    annotations: &Annotations,
    rows: u128,
    m: &[Vec<(usize, Cnt)>],
    sup: &[Vec<(usize, u128)>],
) -> Table {
    let n = program.definitions.len();
    let mem_none: Vec<Vec<(usize, u128)>> = Vec::new();
    let w = Walk {
        program,
        annotations,
        rows,
        low: m,
        row: m,
        arg: m,
        reg: false,
        keys: most_keys(program),
        e1: 0,
        mem: &mem_none,
        mem_max: 0,
        sup,
    };
    let mut folds = new_folds(n);
    let mut mem: Vec<Vec<(usize, u128)>> = Vec::new();
    walk_all(w, &zeros(n), false, &mut mem, &mut folds);
    folds.args
}

/// `Room.member`, `Room.mc (N + 1)` of every first member of a label, in the order of the measure
/// of `Room.mc` (see the header): one round for each rank of a member, from the lowest, that counts
/// the members of that rank and below with `0, 1, ...` rows left until a level gives the one before
/// it or the rows are `N + 1`. The arguments of a rank are counted once, from the members below it.
fn member_counts(
    program: &Program,
    annotations: &Annotations,
    rows: u128,
    sup: &[Vec<(usize, u128)>],
) -> Table {
    let n = program.definitions.len();
    let keys = member_keys(program, annotations);
    let mut fin = empty_table(n);
    let mut ranks: Vec<usize> = Vec::new();
    let mut args: Vec<Table> = Vec::new();
    let (mut more, mut rank) = next_rank(&keys, 0, true);
    while more {
        ranks.push(rank);
        args.push(argument_counts(program, annotations, rows, &fin, sup));
        let none = empty_table(n);
        let r = Round {
            program,
            annotations,
            rows,
            keys: &keys,
            ranks: &ranks,
            args: &args,
            fin: &fin,
        };
        let mut at = level(r, &none, true);
        let mut k: u128 = 0;
        let mut settled = false;
        while !settled && k < sat_add(rows, 1) {
            let next = level(r, &at, false);
            if same_table(&next, &at) {
                settled = true;
            } else {
                at = next;
                k += 1;
            }
        }
        fin = at;
        let (m, y) = next_rank(&keys, rank, false);
        more = m;
        rank = y;
    }
    fin
}

/// The given members of `p` that are lists of rows or of instances of one definition, each with
/// that definition (`Room.rowMembers`: a definition `g` has `rowMembers p g` entries).
fn row_members(program: &Program, p: usize) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < program.definitions[p].members.len() {
        push_row_member(program, p, i, &mut out);
        i += 1;
    }
    out
}

/// The definition of the rows of the member at the index `i` of `p`, pushed on `out` when it is a
/// given list of rows or of instances of one definition.
fn push_row_member(program: &Program, p: usize, i: usize, out: &mut Vec<usize>) {
    let m = &program.definitions[p].members[i];
    if is_given(&program.exprs.nodes[m.expr]) {
        match &m.ty {
            Ty::List(Elem::Row(g)) => out.push(*g),
            Ty::List(Elem::Inst(s)) => {
                if s.len() == 1 {
                    out.push(s[0]);
                }
            }
            _ => {}
        }
    }
}

/// The applications and the producers of elements in the roots of a definition in a region, each
/// with its frames per frame of the root (`Room.occD` with `reg`).
struct Shape {
    apps: Vec<(usize, u128)>,
    prods: Vec<u128>,
}

/// The `Shape` of the definition `p`.
fn shape_of(program: &Program, annotations: &Annotations, p: usize) -> Shape {
    let nodes = &program.exprs.nodes;
    let mut apps = Vec::new();
    let mut prods = Vec::new();
    let roots = roots_of(program, annotations, p);
    let mut stack: Vec<(Occurrence, bool)> = Vec::new();
    let mut r = 0;
    while r < roots.len() {
        stack.push((
            Occurrence {
                expr: roots[r].expr,
                frames: 1,
                in_body: false,
                ann: roots[r].ann,
            },
            false,
        ));
        r += 1;
    }
    // the walk is the first `top` items of the stack; an item above is stale
    let mut top = stack.len();
    while top > 0 {
        top -= 1;
        let (o, prod) = stack[top];
        let node = &nodes[o.expr];
        if let Node::Apply(g, _, _) = node {
            apps.push((*g, o.frames));
        }
        if prod {
            prods.push(o.frames);
        }
        let body = pushes(annotations, node, o.ann);
        let kids = kids_of(program, annotations, o, true);
        let mut i = 0;
        while i < kids.len() {
            let kid_prod = if body {
                i == 1 && is_map(node)
            } else {
                is_list(node)
            };
            if top < stack.len() {
                stack[top] = (kids[i], kid_prod);
            } else {
                stack.push((kids[i], kid_prod));
            }
            top += 1;
            i += 1;
        }
    }
    Shape { apps, prods }
}

/// Puts the greatest of `x` and the count of `g` at `g`, when `g` is a definition.
fn put_max(xs: &mut [u128], g: usize, x: u128) {
    if g < xs.len() {
        xs[g] = max(xs[g], x);
    }
}

/// Adds `x` to the count of `g`, when `g` is a definition.
fn put_add(xs: &mut [u128], g: usize, x: u128) {
    if g < xs.len() {
        xs[g] = sat_add(xs[g], x);
    }
}

/// Adds `x` to the count of each definition of `gs`.
fn put_add_all(xs: &mut [u128], gs: &[usize], x: u128) {
    let mut i = 0;
    while i < gs.len() {
        put_add(xs, gs[i], x);
        i += 1;
    }
}

/// `Room.rho`: the most rows on the key of an instance of each definition, at most `N`, by the fuel
/// `depthFuel` (`Room.rhoF`). `applies[p]` are the definitions that `p` applies, `rows_of[p]` those
/// of its row members.
fn row_depths(applies: &[Vec<usize>], rows_of: &[Vec<usize>], rows: u128) -> Vec<u128> {
    let n = applies.len();
    let fuel = sat_mul(sat_add(rows, 1), sat_add(n as u128, 1));
    let mut val = zeros(n);
    let mut k: u128 = 0;
    let mut stable = false;
    while !stable && k < fuel {
        let mut next = zeros(n);
        let mut p = 0;
        while p < n {
            let mut i = 0;
            while i < applies[p].len() {
                put_max(&mut next, applies[p][i], val[p]);
                i += 1;
            }
            let mut i = 0;
            while i < rows_of[p].len() {
                put_max(
                    &mut next,
                    rows_of[p][i],
                    min(sat_add(val[p], 1), sat_add(rows, 1)),
                );
                i += 1;
            }
            p += 1;
        }
        stable = same_counts(&next, &val);
        val = next;
        k += 1;
    }
    let mut out = Vec::new();
    let mut d = 0;
    while d < n {
        out.push(min(rows, val[d]));
        d += 1;
    }
    out
}

/// `Room.regionFrames` (with `rows`, fuel `depthFuel`) or `Room.ownFrames` (without, fuel the
/// definitions and one): the frames of each definition in the region of one root of `dd`.
fn region_frames(
    shapes: &[Shape],
    rows_of: &[Vec<usize>],
    dd: usize,
    fuel: u128,
    with_rows: bool,
) -> Vec<u128> {
    let n = shapes.len();
    let mut val = zeros(n);
    let mut k: u128 = 0;
    let mut stable = false;
    while !stable && k < fuel {
        let mut next = zeros(n);
        next[dd] = 1;
        let mut p = 0;
        while p < n {
            let mut i = 0;
            while i < shapes[p].apps.len() {
                let (g, wt) = shapes[p].apps[i];
                put_add(&mut next, g, sat_mul(val[p], wt));
                i += 1;
            }
            if with_rows {
                put_add_all(&mut next, &rows_of[p], val[p]);
            }
            p += 1;
        }
        stable = same_counts(&next, &val);
        val = next;
        k += 1;
    }
    val
}

/// `Room.sized`: the places that check the size of a unit with `frames[d]` frames for `d`.
fn sized(program: &Program, frames: &[u128]) -> u128 {
    let mut s: u128 = 0;
    let mut d = 0;
    while d < program.definitions.len() {
        s = sat_add(s, sat_mul(frames[d], row_count(program, d) as u128));
        d += 1;
    }
    s
}

/// `Room.tableBytes`: the slots of a table of `e` entries.
fn table_bytes(e: u128) -> u128 {
    sat_mul(sat_add(sat_mul(4, e), 32), B_USIZE)
}

/// `Room.Kd`: the parts of a key with `r` rows.
fn key_parts(r: u128, definitions: u128) -> u128 {
    sat_add(sat_mul(2, r), sat_mul(sat_add(r, 1), definitions))
}

/// `Room.Kb`: the parts of a key with `r` rows below a root, `binders` the most binders around an
/// application: each application on it adds after it one position per binder of its frame.
fn key_parts_below(r: u128, definitions: u128, binders: u128) -> u128 {
    sat_add(
        key_parts(r, definitions),
        sat_mul(sat_add(r, 1), sat_mul(definitions, binders)),
    )
}

/// The members with a `given` (`Room.Mg`), and whether one of them holds amounts (the second part
/// of `Room.AmountGiven`).
fn given_members(program: &Program) -> (u128, bool) {
    let mut n: u128 = 0;
    let mut amounts = false;
    let mut d = 0;
    while d < program.definitions.len() {
        let mut i = 0;
        while i < program.definitions[d].members.len() {
            let (k, holds) = given_member(program, d, i);
            n = sat_add(n, k);
            amounts = amounts || holds;
            i += 1;
        }
        d += 1;
    }
    (n, amounts)
}

/// The member at the index `i` of `d`: one when it is a `given`, and whether it is a `given` that
/// holds amounts.
fn given_member(program: &Program, d: usize, i: usize) -> (u128, bool) {
    let m = &program.definitions[d].members[i];
    if is_given(&program.exprs.nodes[m.expr]) {
        (1, amount_dimension(&m.ty).is_some())
    } else {
        (0, false)
    }
}

/// The applications in the occurrences of a definition (`Room.appsOf`), and the definitions they
/// apply.
fn applied_of(program: &Program, occs: &[Occurrence]) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < occs.len() {
        if let Node::Apply(g, _, _) = &program.exprs.nodes[occs[i].expr] {
            out.push(*g);
        }
        i += 1;
    }
    out
}

/// The greatest of a list of counts.
fn greatest(xs: &[u128]) -> u128 {
    let mut m: u128 = 0;
    let mut i = 0;
    while i < xs.len() {
        m = max(m, xs[i]);
        i += 1;
    }
    m
}

/// The sum of a list of counts.
fn total(xs: &[u128]) -> u128 {
    let mut s: u128 = 0;
    let mut i = 0;
    while i < xs.len() {
        s = sat_add(s, xs[i]);
        i += 1;
    }
    s
}

/// What the regions of the roots met give (`Room.Hpath`, `Room.Hren`, `Room.Sw`, `Room.entMax`,
/// the second part of `Room.Hglob`, and the instances of the own regions of the roots met, for its
/// third part).
struct Regions {
    hpath: u128,
    hren: u128,
    sw: u128,
    ent_max: u128,
    rel: u128,
    given: u128,
}

/// The regions of the roots of each definition that the query may meet.
fn regions(w: Walk, frames: &[u128], occs: &[Vec<Occurrence>], rho: &[u128]) -> Regions {
    let program = w.program;
    let an = w.annotations;
    let n = program.definitions.len();
    let dn = n as u128;
    let mut shapes: Vec<Shape> = Vec::new();
    let mut rows_of: Vec<Vec<usize>> = Vec::new();
    let mut places: Vec<u128> = Vec::new();
    let mut p = 0;
    while p < n {
        shapes.push(shape_of(program, an, p));
        rows_of.push(row_members(program, p));
        // `Room.rootPlaces`
        places.push(sat_add(
            sat_add(
                program.definitions[p].members.len() as u128,
                row_count(program, p) as u128,
            ),
            applied_of(program, &occs[p]).len() as u128,
        ));
        p += 1;
    }
    // `Room.rootsMet`
    let mut met = zeros(n);
    let mut p = 0;
    while p < n {
        put_add_all(&mut met, &rows_of[p], frames[p]);
        p += 1;
    }
    let depth_fuel = sat_mul(sat_add(w.rows, 1), sat_add(dn, 1));
    let mut out = Regions {
        hpath: 0,
        hren: 0,
        sw: 0,
        ent_max: 0,
        rel: 0,
        given: 0,
    };
    let mut dd = 0;
    while dd < n {
        let roots_met = sat_mul(CM, met[dd]);
        if roots_met > 0 {
            let kd = key_parts(rho[dd], dn);
            // `Room.regC`
            let rf = region_frames(&shapes, &rows_of, dd, depth_fuel, true);
            let mut folds = new_folds(n);
            let mut mem: Vec<Vec<(usize, u128)>> = Vec::new();
            // `Room.regC` walks the region with `occW P A N true`
            walk_all(Walk { reg: true, ..w }, &rf, true, &mut mem, &mut folds);
            let reg_sized = sized(program, &rf);
            let reg_b = sat_add(folds.places, sat_mul(2, reg_sized));
            let reg_c = sat_add(sat_add(folds.cells, sat_mul(reg_sized, CELLS_SIZE)), reg_b);
            // `Room.entR`
            let own = region_frames(&shapes, &rows_of, dd, sat_add(dn, 1), false);
            let mut ent: u128 = 0;
            let mut d = 0;
            while d < n {
                ent = sat_add(ent, sat_mul(own[d], places[d]));
                let mut i = 0;
                while i < shapes[d].prods.len() {
                    ent = sat_add(ent, sat_mul(own[d], shapes[d].prods[i]));
                    i += 1;
                }
                d += 1;
            }
            out.ent_max = max(out.ent_max, sat_mul(CM, ent));
            out.hpath = sat_add(out.hpath, sat_mul(roots_met, sat_add(sat_mul(3, kd), 4)));
            out.hren = sat_add(out.hren, sat_mul(sat_mul(3, roots_met), reg_c));
            out.sw = sat_add(out.sw, roots_met);
            // the keys of an edge of the closure from any root on the key of a root to it: per
            // root met, at most `rho + 1` of them (the empty key and each root on its key), each
            // of at most `kd` parts (`Machine::route` interns the path of an edge, which may cross
            // several regions, with its prefixes)
            out.rel = sat_add(
                out.rel,
                sat_mul(roots_met, sat_mul(sat_add(rho[dd], 1), kd)),
            );
            // the instances of the own region of a root met (`Room.ownFrames`), whose keys below
            // the root `Machine::visit_given` interns at a `given` of the node of the root
            out.given = sat_add(out.given, sat_mul(roots_met, total(&own)));
        }
        dd += 1;
    }
    out
}

/// What the last `query_room` of the thread counted (tests): the parts of the longest key of a
/// site (`Room.Kd` of `Room.rhoMax`), the parts of the longest key the renamer renames, the
/// ids of the place table (`Room.Pid`), the ids of a set of a record (`recSet`), the
/// steps of a global walk (`Room.Gst`), the cells of the keys from a root to a root below it
/// (the second sum of `Room.Hglob`), and the cells of the keys below the innermost root of each
/// place (the third sum of `Room.Hglob`).
#[cfg(test)]
#[derive(Clone, Copy)]
pub(crate) struct RoomSeen {
    pub(crate) site_parts: u128,
    pub(crate) key_parts: u128,
    pub(crate) pid: u128,
    pub(crate) rec_set: u128,
    pub(crate) rrmax: u128,
    pub(crate) rdmax: u128,
    pub(crate) steps: u128,
    pub(crate) rel: u128,
    pub(crate) given: u128,
}

#[cfg(test)]
thread_local! {
    static SEEN: std::cell::Cell<Option<RoomSeen>> = const { std::cell::Cell::new(None) };
}

/// What the last `query_room` of the thread counted (tests).
#[cfg(test)]
pub(crate) fn last_room_seen() -> RoomSeen {
    SEEN.with(|s| s.get())
        .expect("BUG: query_room ran on the thread before its counts are read")
}

/// `Program.queryRoom A N` (saturated at `CAP`): `occs[p]` are the occurrences of the definition `p`
/// with no frames, `frames` those of `frames_of_all` (`Program.framesOf`), `rows` is `N`.
pub fn query_room(
    program: &Program,
    annotations: &Annotations,
    occs: &[Vec<Occurrence>],
    frames: &[u128],
    rows: usize,
) -> u128 {
    query_room_with(program, annotations, occs, frames, rows, None, false)
}

/// One pass over the already collected occurrences obtains the local shape
/// and list bounds for the machine. Body slots are local to a definition.
fn run_bounds(
    program: &Program,
    annotations: &Annotations,
    occs: &[Vec<Occurrence>],
) -> (u128, u128) {
    let mut shape = 0;
    let mut lists = 0;
    let mut d = 0;
    while d < occs.len() {
        let mut i = 0;
        while i < occs[d].len() {
            let occ = &occs[d][i];
            let node = &program.exprs.nodes[occ.expr];
            shape = max(shape, crate::plan::bound::operand_count(node) as u128);
            lists = max(lists, ann_length(annotations, occ.ann) as u128);
            i += 1;
        }
        shape = max(shape, crate::plan::bound::bodies(program, &occs[d]) as u128);
        d += 1;
    }
    (shape, lists)
}

/// `RunRates.ofBounds` pays for each completed place and its pending
/// dependency. Replay visits each completed place at most once.
fn total_and_explanation(
    program: &Program,
    annotations: &Annotations,
    occs: &[Vec<Occurrence>],
    bound: u128,
    initial: u64,
    request_cost: u64,
    must: u128,
) -> u128 {
    let (shape, lists) = run_bounds(program, annotations, occs);
    let supplied = request_cost as u128;
    let push = sat_add(16, min(1 << 29, sat_add(supplied, sat_mul(2, shape))));
    let step = sat_add(
        sat_add(16, sat_mul(4, max(bound, lists))),
        sat_mul(2, shape),
    );
    let entry = sat_add(push, step);
    let members = program.definitions[program.root].members.len() as u128;
    let roots = sat_add(1, members);
    let start = sat_add(initial as u128, roots);
    let run = sat_add(sat_mul(sat_add(entry, 3), bound), supplied);
    let replay = sat_add(sat_mul(step, bound), supplied);
    // A caller may retain the keys of every root. Each output path and
    // all its prefixes are already in the starting heap or the accepting
    // run's allocation. Repeated calls intern the same prefixes.
    let retained = sat_mul(members, must);
    sat_add(sat_add(sat_add(start, run), replay), retained)
}

/// The static and request-specific estimates use the same walks and vector sizes.
/// A named unit reads at most one place per path segment and its size.
/// Each factor pays eight cells per segment plus another twenty-four,
/// including repeated occurrences in lists and range endpoints.
fn request_reads(
    mut reads: Vec<Vec<(usize, u128)>>,
    input: Option<(u64, u64)>,
) -> Vec<Vec<(usize, u128)>> {
    if let Some((_, cost)) = input {
        let cap = (cost / 8) as u128;
        let mut d = 0;
        while d < reads.len() {
            let mut i = 0;
            while i < reads[d].len() {
                reads[d][i].1 = min(reads[d][i].1, cap);
                i += 1;
            }
            d += 1;
        }
    }
    reads
}

pub(super) fn query_room_with(
    program: &Program,
    annotations: &Annotations,
    occs: &[Vec<Occurrence>],
    frames: &[u128],
    rows: usize,
    input: Option<(u64, u64)>,
    isolated: bool,
) -> u128 {
    let n = program.definitions.len();
    let dn = n as u128;
    let big_n = rows as u128;
    let keys = most_keys(program);
    // the reads of the supplied values (`Room.supRd`)
    let (applies, rows_of) = definition_edges(program, occs);
    let sites = site_frames(&applies, &rows_of, frames, big_n);
    let sup = supplied_reads(program, annotations, occs, &sites);
    let sup = if isolated {
        request_reads(sup, input)
    } else {
        sup
    };
    let members = member_counts(program, annotations, big_n, &sup);
    let args = argument_counts(program, annotations, big_n, &members, &sup);
    let mem_none: Vec<Vec<(usize, u128)>> = Vec::new();
    // the reads and families of the members and the elements (`Room.memRF`, `Room.rrfaE`)
    let first = Walk {
        program,
        annotations,
        rows: big_n,
        low: &members,
        row: &members,
        arg: &args,
        reg: false,
        keys,
        e1: 0,
        mem: &mem_none,
        mem_max: 0,
        sup: &sup,
    };
    let mut folds1 = new_folds(n);
    let mut mem: Vec<Vec<(usize, u128)>> = Vec::new();
    walk_all(first, frames, false, &mut mem, &mut folds1);
    let mut mem_max: u128 = 0;
    let mut d = 0;
    while d < n {
        let mut i = 0;
        while i < mem[d].len() {
            mem_max = max(mem_max, mem[d][i].1);
            i += 1;
        }
        d += 1;
    }
    // the occurrences of the program (`Room.occs`)
    let w = Walk {
        program,
        annotations,
        rows: big_n,
        low: &members,
        row: &members,
        arg: &args,
        reg: false,
        keys,
        e1: sat_add(1, folds1.rrfa),
        mem: &mem,
        mem_max,
        sup: &sup,
    };
    let mut folds = new_folds(n);
    let mut mem2: Vec<Vec<(usize, u128)>> = Vec::new();
    walk_all(w, frames, false, &mut mem2, &mut folds);
    let bound = program_bound(program, occs, frames);
    let dc = sat_mul(CM, bound);
    let hq0 = sat_mul(
        CM,
        sat_add(
            folds.cells_runs,
            sat_mul(sized(program, frames), sat_mul(RUNS_SIZE, CELLS_SIZE)),
        ),
    );
    // the rows on keys (`Room.rho`, `Room.rhoMax`, `Room.rhoU`)
    let rho = row_depths(&applies, &rows_of, big_n);
    let mut rho_max: u128 = 0;
    let mut rho_u: u128 = 0;
    let mut d = 0;
    while d < n {
        rho_max = max(rho_max, rho[d]);
        if row_count(program, d) > 0 {
            rho_u = max(rho_u, rho[d]);
        }
        d += 1;
    }
    let reg = regions(w, frames, occs, &rho);
    // the global walk (`Room.Ins`, `Room.Gst`, `Room.Hglob`)
    let mut ins: u128 = 0;
    let mut gst: u128 = 0;
    let mut hglob: u128 = 0;
    let mut d = 0;
    while d < n {
        let f = sat_mul(CM, frames[d]);
        ins = sat_add(ins, frames[d]);
        let children = sat_add(
            applies[d].len() as u128,
            sat_mul(rows_of[d].len() as u128, sat_add(big_n, 1)),
        );
        gst = sat_add(gst, sat_mul(frames[d], children));
        let per = sat_add(
            sat_add(3, program.definitions[d].members.len() as u128),
            sat_mul(2, applies[d].len() as u128),
        );
        hglob = sat_add(hglob, sat_mul(f, per));
        d += 1;
    }
    ins = sat_mul(CM, ins);
    gst = sat_mul(CM, gst);
    hglob = sat_add(hglob, reg.rel);
    // the keys below the root of a node at its `given`s (`Machine::visit_given`): per root met, per
    // instance of its own region, its application and at most `bmax` positions after it (the
    // third sum of `Room.Hglob`)
    let given = sat_mul(sat_add(1, folds.binmax), reg.given);
    hglob = sat_add(hglob, given);
    // the request (`Room.Hsup`, `Room.Hureq`, `Room.Rreq`)
    let (mg, amount_member) = given_members(program);
    let unit_count = units(program);
    let amount_given = unit_count > 0 && amount_member;
    let (request, factors) = match input {
        Some((_, cost)) => (cost as u128, cost as u128 / 24),
        None => (REQ_CAP, FACTORS),
    };
    let hsup = if mg > 0 { request } else { 0 };
    let ku = key_parts(rho_u, dn);
    let hureq = if amount_given {
        sat_mul(
            factors,
            sat_add(
                sat_mul(sat_add(rho_u, 1), sat_add(ku, 4)),
                sat_mul(4, sat_add(ku, 1)),
            ),
        )
    } else {
        0
    };
    let rreq = if amount_given {
        sat_mul(factors, sat_mul(sat_add(rho_u, 2), sat_add(ku, 1)))
    } else {
        0
    };
    // the ids, the reads, the closure (`Room.Pid`, `Room.SumRR`, `Room.meets`, `Room.edgesC`)
    let rr_static = sat_mul(CM, folds.rr);
    let pid = sat_add(
        sat_add(dc, sat_mul(CM, sat_add(folds.rr, folds.mat))),
        sat_mul(3, rreq),
    );
    let sum_rr = sat_add(rr_static, rreq);
    let meets = sat_add(dc, sat_mul(reg.ent_max, dc));
    let edges = sat_add(
        sat_add(sat_add(sum_rr, sat_mul(reg.ent_max, rr_static)), reg.sw),
        1,
    );
    // the parts of the longest key of a site (`Room.Kd` of `Room.rhoMax`), which a walk reads
    let ks = key_parts(rho_max, dn);
    // the parts of the longest key below a root (`Room.Kb` of `Room.bmax` and `Room.rhoMax`)
    let kk = key_parts_below(rho_max, dn, folds.binmax);
    // the cells of the renamer (`Room.Hren` entries of its memo): per entry, the cell renamed and, for
    // a key, the parts of the two roots of the swap and of the key renamed, at most `kk` each
    let hren_cells = sat_mul(reg.hren, sat_add(1, sat_mul(3, kk)));
    // the heap (`Room.Hq`, `Room.H0`)
    let hq = sat_add(
        sat_add(
            sat_add(sat_add(sat_add(hq0, hsup), hureq), reg.hpath),
            hren_cells,
        ),
        hglob,
    );
    let base = match input {
        Some((initial, cost)) => {
            // The accepting world has an empty request.
            let must = sat_add(sat_add(sat_add(hq0, reg.hpath), hren_cells), hglob);
            // Isolated must calls retain only the paths of returned keys.
            let retained = if isolated {
                min(must, sat_mul(dc, sat_add(kk, 1)))
            } else {
                must
            };
            total_and_explanation(program, annotations, occs, bound, initial, cost, retained)
        }
        None => sat_add((1 << 41) + (1 << 32) + 1, sat_mul(K_HEAP, bound)),
    };
    let h0 = sat_add(base, sat_mul(2, sat_mul(bound, bound)));
    let v = sat_add(h0, hq);
    // A synthetic size reads its declared row in both the step and the finished record.
    let size_reads = min(1, unit_count);
    let rdm = max(folds.rdmax, size_reads);
    let vm = folds.vmax;
    let rrm = max(folds.rrmax, size_reads);
    let nodes = sat_add(1, sat_mul(2, dc));
    let rec_set = max(max(rrm, folds.elmax), max(folds.famax, vm));
    #[cfg(test)]
    SEEN.with(|s| {
        s.set(Some(RoomSeen {
            site_parts: ks,
            key_parts: kk,
            pid,
            rec_set,
            rrmax: rrm,
            rdmax: rdm,
            steps: gst,
            rel: reg.rel,
            given,
        }))
    });
    let xs: [u128; 43] = [
        // the heap
        sat_mul(v, B_CELL),
        table_bytes(v),
        sat_mul(v, B_OPT_USIZE),
        // a search
        sat_mul(rdm, B_PLACE),
        sat_mul(sat_mul(rdm, sat_add(3, vm)), B_OUTCOME),
        sat_mul(sat_add(rdm, 1), B_ENTRY),
        table_bytes(sat_add(rdm, 1)),
        // the witnesses, a strict fold, keyed values
        sat_mul(sat_add(3, vm), B_OUTCOME),
        sat_mul(folds.partsmax, B_PLACE),
        sat_mul(sat_mul(folds.lmax, sat_add(1, keys)), B_OUTCOME),
        // the renamer
        sat_mul(reg.hren, B_KEY_ENTRY),
        table_bytes(reg.hren),
        // the place table and the world per id
        sat_mul(pid, B_RECORD),
        sat_mul(pid, B_PLACE),
        sat_mul(pid, B_VEC),
        table_bytes(pid),
        sat_mul(rho_max, B_SWAP),
        // a walk
        sat_mul(sat_add(rho_max, 1), B_REACHED),
        table_bytes(sat_add(sat_mul(2, ks), 2)),
        table_bytes(sat_mul(sat_add(rho_max, 1), sat_add(sat_mul(2, ks), 2))),
        // the sets of a record
        table_bytes(rec_set),
        // the closure
        sat_mul(nodes, B_CONTEXT),
        sat_mul(nodes, B_ID_SET),
        sat_mul(dc, B_KEY_ENTRY),
        table_bytes(dc),
        sat_mul(meets, B_GIVEN_AT),
        sat_mul(meets, B_PLACE),
        sat_mul(edges, B_EDGE),
        sat_mul(edges, B_KEY_ENTRY),
        table_bytes(edges),
        // the musts
        sat_mul(dc, B_KEY_SET),
        sat_mul(sat_add(dc, rr_static), B_PLACE),
        // the global sets and a global walk
        sat_mul(mg, B_ID_SET),
        sat_mul(reg.sw, B_CLASS_EDGE),
        sat_mul(ins, B_USIZE),
        sat_mul(ins, B_ID_SET),
        sat_mul(gst, B_GLOBAL_STEP),
        sat_mul(ins, B_KEY_ENTRY),
        table_bytes(ins),
        sat_mul(dc, B_PLACE),
        // the Hermite normal form
        sat_mul(unit_count, B_VEC),
        sat_mul(program.measures.len() as u128, B_INTEGER),
        sat_mul(ROOM_LIMBS as u128, B_LIMB),
    ];
    greatest(&xs)
}

/// Application occurrences and given row members retain their multiplicities. Two labels
/// leading to the same definition create different instance paths.
fn definition_edges(
    program: &Program,
    occs: &[Vec<Occurrence>],
) -> (Vec<Vec<usize>>, Vec<Vec<usize>>) {
    let n = program.definitions.len();
    let mut applies: Vec<Vec<usize>> = Vec::new();
    let mut rows_of: Vec<Vec<usize>> = Vec::new();
    let mut p = 0;
    while p < n {
        applies.push(applied_of(program, &occs[p]));
        rows_of.push(row_members(program, p));
        p += 1;
    }
    (applies, rows_of)
}

/// Add one child for each outgoing edge of every parent instance.
fn extend_sites(edges: &[Vec<usize>], parents: &[u128], base: &[u128]) -> Vec<u128> {
    let mut next = base.to_vec();
    let mut p = 0;
    while p < edges.len() {
        put_add_all(&mut next, &edges[p], parents[p]);
        p += 1;
    }
    next
}

/// All site applications below the new rows. A chain of applications visits each
/// definition at most once in an accepted program.
fn site_applications(applies: &[Vec<usize>], seeds: &[u128]) -> Vec<u128> {
    let mut val = zeros(applies.len());
    let mut k: u128 = 0;
    let fuel = applies.len() as u128;
    let mut stable = false;
    while !stable && k < fuel {
        let next = extend_sites(applies, &val, seeds);
        stable = same_counts(&next, &val);
        val = next;
        k += 1;
    }
    val
}

/// Instances at paths with at most one more unknown row. The path before its last
/// zero determines the list, and only applications can follow it. A request never
/// supplies a positive row below a zero. The concrete sites are counted separately.
fn site_row_layer(
    applies: &[Vec<usize>],
    rows_of: &[Vec<usize>],
    frames: &[u128],
    prev: &[u128],
) -> Vec<u128> {
    let seeds = extend_sites(rows_of, prev, &zeros(frames.len()));
    let mut next = site_applications(applies, &seeds);
    let mut d = 0;
    while d < frames.len() {
        next[d] = sat_add(frames[d], next[d]);
        d += 1;
    }
    next
}

/// `Room.siteFrames`: the distinct instances a supplied factor may visit before
/// canonicalization. Each position zero consumes one row of the path limit.
fn site_frames(
    applies: &[Vec<usize>],
    rows_of: &[Vec<usize>],
    frames: &[u128],
    rows: u128,
) -> Vec<u128> {
    let mut val = frames.to_vec();
    let mut k: u128 = 0;
    let mut stable = false;
    while !stable && k < rows {
        let next = site_row_layer(applies, rows_of, frames, &val);
        stable = same_counts(&next, &val);
        val = next;
        k += 1;
    }
    val
}

/// `Room.pathPlaces`: the places that the paths of supplied amounts may read, for every instance of
/// every definition (`Room.siteFrames`): the place of each of its applications (`Room.appsOf`) and
/// the list of each of its row members (`Room.rowLists`).
fn path_places(program: &Program, occs: &[Vec<Occurrence>], frames: &[u128]) -> u128 {
    let mut s: u128 = 0;
    let mut q = 0;
    while q < program.definitions.len() {
        let per = sat_add(
            applied_of(program, &occs[q]).len() as u128,
            row_members(program, q).len() as u128,
        );
        s = sat_add(s, sat_mul(frames[q], per));
        q += 1;
    }
    s
}

/// `Room.unitPlaces`: the size places of the units that an amount of the shape of the member `l`
/// of `d` may name (`Hnf.nameableUnits`, the units of `unit_vectors`), one for every instance of
/// the definition of each (`Room.siteFrames`).
fn unit_places(ctx: Ctx, frames: &[u128], d: usize, l: usize) -> u128 {
    let units = unit_candidates(ctx, d, l);
    let mut s: u128 = 0;
    let mut i = 0;
    while i < units.len() {
        s = sat_add(s, frames[units[i].0]);
        i += 1;
    }
    s
}

/// The member at the index `i` of `d`: its label, and the places that reading a supplied value of
/// its type may read (`Room.supRd`, with `paths` the `Room.pathPlaces`).
fn member_reads(ctx: Ctx, frames: &[u128], paths: u128, d: usize, i: usize) -> (usize, u128) {
    let m = &ctx.program.definitions[d].members[i];
    let mut s: u128 = 0;
    if amount_dimension(&m.ty).is_some() {
        s = sat_add(unit_places(ctx, frames, d, m.label), paths);
    }
    (m.label, s)
}

/// `Room.supRd` by definition and label: for each member of each definition, in order, its label
/// and the places that reading a supplied value of its type may read (`reads_top`): for a member
/// that holds amounts, the size of every unit an amount may name in every instance, and the
/// places on the paths (`unit_places`, `path_places`); none for another.
fn supplied_reads(
    program: &Program,
    annotations: &Annotations,
    occs: &[Vec<Occurrence>],
    frames: &[u128],
) -> Vec<Vec<(usize, u128)>> {
    let tables = tables_of(program, annotations);
    let request = Request::new();
    let ctx = Ctx {
        program,
        annotations,
        tables: &tables,
        request: &request,
    };
    let paths = path_places(program, occs, frames);
    let mut out: Vec<Vec<(usize, u128)>> = Vec::new();
    let mut d = 0;
    while d < program.definitions.len() {
        let mut row: Vec<(usize, u128)> = Vec::new();
        let mut i = 0;
        while i < program.definitions[d].members.len() {
            row.push(member_reads(ctx, frames, paths, d, i));
            i += 1;
        }
        out.push(row);
        d += 1;
    }
    out
}

#[cfg(test)]
fn test_supplied_reads(
    program: &Program,
    annotations: &Annotations,
    occs: &[Vec<Occurrence>],
    frames: &[u128],
    rows: usize,
) -> Vec<Vec<(usize, u128)>> {
    let (applies, rows_of) = definition_edges(program, occs);
    let sites = site_frames(&applies, &rows_of, frames, rows as u128);
    supplied_reads(program, annotations, occs, &sites)
}

/// `1 + Occ.rrOne` of every occurrence of the program with its expression, for the tests of the
/// query: the runs of the abstract step at a place of the occurrence.
#[cfg(test)]
pub(crate) fn run_factors(
    program: &Program,
    annotations: &Annotations,
    occs: &[Vec<Occurrence>],
    frames: &[u128],
    rows: usize,
) -> Vec<(usize, u128)> {
    test_folds(program, annotations, occs, frames, rows).runs
}

/// `v` of the concrete count of every occurrence of the program with its expression, for the tests
/// of the query: the values the record of a place of the occurrence at a concrete frame may hold.
#[cfg(test)]
pub(crate) fn concrete_values(
    program: &Program,
    annotations: &Annotations,
    occs: &[Vec<Occurrence>],
    frames: &[u128],
    rows: usize,
) -> Vec<(usize, u128)> {
    test_folds(program, annotations, occs, frames, rows).values
}

/// `fa` of the count of every member (`Room.member`), for the tests of the query: the families the
/// record of a member place may hold.
#[cfg(test)]
pub(crate) fn member_families(
    program: &Program,
    annotations: &Annotations,
    occs: &[Vec<Occurrence>],
    frames: &[u128],
    rows: usize,
) -> Vec<Vec<(usize, u128)>> {
    let sup = test_supplied_reads(program, annotations, occs, frames, rows);
    let members = member_counts(program, annotations, rows as u128, &sup);
    let mut out = Vec::new();
    let mut d = 0;
    while d < members.len() {
        let mut row = Vec::new();
        let mut i = 0;
        while i < members[d].len() {
            row.push((members[d][i].0, members[d][i].1.fa));
            i += 1;
        }
        out.push(row);
        d += 1;
    }
    out
}

/// The folds of the walk of the program outside the regions (tests).
#[cfg(test)]
fn test_folds(
    program: &Program,
    annotations: &Annotations,
    occs: &[Vec<Occurrence>],
    frames: &[u128],
    rows: usize,
) -> Folds {
    let big_n = rows as u128;
    let sup = test_supplied_reads(program, annotations, occs, frames, rows);
    let members = member_counts(program, annotations, big_n, &sup);
    let args = argument_counts(program, annotations, big_n, &members, &sup);
    let mem_none: Vec<Vec<(usize, u128)>> = Vec::new();
    let w = Walk {
        program,
        annotations,
        rows: big_n,
        low: &members,
        row: &members,
        arg: &args,
        reg: false,
        keys: most_keys(program),
        e1: 0,
        mem: &mem_none,
        mem_max: 0,
        sup: &sup,
    };
    let mut folds = new_folds(program.definitions.len());
    let mut mem: Vec<Vec<(usize, u128)>> = Vec::new();
    walk_all(w, frames, false, &mut mem, &mut folds);
    folds
}

/// `Room.rd` of a `given` of the member `l` of `d` (`reads`), for the tests of the query.
#[cfg(test)]
pub(crate) fn given_reads(
    program: &Program,
    annotations: &Annotations,
    occs: &[Vec<Occurrence>],
    frames: &[u128],
    rows: usize,
    d: usize,
    l: usize,
) -> u128 {
    let sup = test_supplied_reads(program, annotations, occs, frames, rows);
    let node = Node::Given(l, None);
    reads(
        annotations,
        0,
        &node,
        AnnRef::Default,
        &[],
        mem_of(&sup, d, l),
    )
}

/// The member at the index `i` of `d` is the first with its label, holds amounts, and its unit
/// vectors make `member` meet an integer of more than `ROOM_LIMBS` limbs.
fn unit_span_fails(ctx: Ctx, d: usize, i: usize) -> bool {
    let mut fails = false;
    let m = &ctx.program.definitions[d].members[i];
    if ctx.is_first_member(d, m.label, i) {
        if let Some(dim) = amount_dimension(&m.ty) {
            let u = unit_vectors(ctx, d, m.label, dim);
            fails = !member_room(&u.vectors, &u.target);
        }
    }
    fails
}

/// The members, by definition and label, whose unit vectors make `member` meet an integer of more
/// than `ROOM_LIMBS` limbs (`Program.HnfRoom` fails exactly there): the first member of each label
/// that holds amounts, its vectors those of `nameable_units` (`graph::unit_vectors`).
pub fn unit_span_failures(program: &Program, annotations: &Annotations) -> Vec<(usize, usize)> {
    let tables = tables_of(program, annotations);
    let request = Request::new();
    let ctx = Ctx {
        program,
        annotations,
        tables: &tables,
        request: &request,
    };
    let mut out = Vec::new();
    let mut d = 0;
    while d < program.definitions.len() {
        let mut i = 0;
        while i < program.definitions[d].members.len() {
            if unit_span_fails(ctx, d, i) {
                out.push((d, program.definitions[d].members[i].label));
            }
            i += 1;
        }
        d += 1;
    }
    out
}

#[cfg(test)]
mod tests;
