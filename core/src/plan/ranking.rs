//! The ranking premises (`Ranking.lean`): `Ranked`, decided on the expression and its evidence in
//! parallel with a stack.
//!
//! `Ranked` is an inductive relation, but the form of the expression says which rule applies
//! (`Expr.Plain` has the forms that no other rule is of), so the rules are checked one by one. Three
//! rules ask the least type of an operand:
//!
//! * `unit`: the sets `ss` of definitions the instances of the factors are of are those of the
//!   least type of a factor (`inst s` is `s`, `row d` is `{d}`);
//! * `body`: the element type `E` with `Typed Γ l (list E)` is an existential in the Lean, decided
//!   at the least one, because what the rule asks of it is easier the smaller it is (a smaller type
//!   types more expressions): the element of the least type of the operand (of the rows of a table
//!   with keys: `inst s`);
//! * `keyed`: the set `s` of the elements of the operand is that of its least element type, found as
//!   for `body`.
//!
//! An operand that has no least type of those forms has no typing in the Lean either, by principal
//! types (`typing.rs`), so the rules fail.

use crate::ir::annotations::Annotations;
use crate::ir::program::{Argument, Factor, Node, Program};
use crate::ir::syntax::{Elem, Ty};
use crate::plan::measures::member_ty;
use crate::plan::occurrences::{body_op, node_parts};
use crate::plan::scope::{copy_scope, push_scope};
use crate::plan::types::{clone_elem, inst_defs};
use crate::plan::typing::{least_type, typed_as, Scope};
use crate::plan::{ann_layer, ann_part, ann_parts_len, ann_rank, member_ann, unit_rank, AnnRef};

/// An expression with its evidence, its scope and the ranks and layers of the operands of the
/// list operators around it, the nearest first.
pub(super) struct Item {
    pub(super) expr: usize,
    pub(super) ann: AnnRef,
    pub(super) scope: Scope,
    pub(super) ops: Vec<(usize, usize)>,
}

/// `Ann.Below a b`: of a lower rank, or of an equal rank and a lower layer.
fn below(annotations: &Annotations, a: AnnRef, b: AnnRef) -> bool {
    ann_rank(annotations, a) < ann_rank(annotations, b)
        || (ann_rank(annotations, a) == ann_rank(annotations, b)
            && ann_layer(annotations, a) < ann_layer(annotations, b))
}

/// The element type of a list that an operand is used as: the least `E` with `Typed Γ l (list E)`,
/// from the least type of the operand (`list E`, or the rows `inst s` of `keyed s ps`).
pub(super) fn list_element(least: Option<Ty>) -> Option<Elem> {
    match least {
        Some(Ty::List(e)) => Some(e),
        Some(Ty::Keyed(s, _)) => Some(Elem::Inst(s)),
        _ => None,
    }
}

/// The definitions that an instance of the least type is of, when it is an instance type.
pub(super) fn instance_set(least: Option<Ty>) -> Option<Vec<usize>> {
    match least {
        Some(Ty::Elem(e)) => inst_defs(&e),
        _ => None,
    }
}

/// `Expr.Plain`: the forms whose ranking has no rule of its own.
fn plain(node: &Node) -> bool {
    !matches!(
        node,
        Node::Name(_)
            | Node::Binder(_)
            | Node::Project(_, _, _, _)
            | Node::Apply(_, _, _)
            | Node::Unit(_)
            | Node::Given(_, _)
            | Node::Map(_, _)
            | Node::Filter(_, _)
            | Node::Sort(_, _, _)
            | Node::Find(_, _)
            | Node::Any(_, _)
            | Node::All(_, _)
            | Node::Sum(_, _, _)
            | Node::Product(_, _)
            | Node::Unique(_)
            | Node::Index(_)
    )
}

/// A copy of the ranks and layers of the operands.
pub(super) fn copy_ops(ops: &[(usize, usize)]) -> Vec<(usize, usize)> {
    let mut copy = Vec::new();
    let mut i = 0;
    while i < ops.len() {
        copy.push(ops[i]);
        i += 1;
    }
    copy
}

/// A copy of an item.
pub(super) fn copy_item(item: &Item) -> Item {
    Item {
        expr: item.expr,
        ann: item.ann,
        scope: copy_scope(&item.scope),
        ops: copy_ops(&item.ops),
    }
}

/// The expression `expr` with the evidence `ann`, in the scope and with the operands of `item`,
/// is to be ranked too.
fn push_part(stack: &mut Vec<Item>, item: &Item, expr: usize, ann: AnnRef) {
    stack.push(Item {
        expr,
        ann,
        scope: copy_scope(&item.scope),
        ops: copy_ops(&item.ops),
    });
}

/// The rank and the layer of the operand `al`, then the ranks and layers of `ops`.
pub(super) fn cons_op(
    annotations: &Annotations,
    al: AnnRef,
    ops: &[(usize, usize)],
) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    out.push((ann_rank(annotations, al), ann_layer(annotations, al)));
    let mut k = 0;
    while k < ops.len() {
        out.push(ops[k]);
        k += 1;
    }
    out
}

/// The evidence of every part is below that of the expression, and the parts are ranked: pushes
/// the parts. Fails when the evidence has not the parts of the expression (`hl`, `hb`).
fn push_parts_below(
    annotations: &Annotations,
    item: &Item,
    parts: &[usize],
    stack: &mut Vec<Item>,
) -> bool {
    if parts.len() != ann_parts_len(annotations, item.ann) {
        return false;
    }
    let mut i = 0;
    while i < parts.len() {
        let part = ann_part(annotations, item.ann, i);
        if !below(annotations, part, item.ann) {
            return false;
        }
        push_part(stack, item, parts[i], part);
        i += 1;
    }
    true
}

/// The rule `project`: for every definition `s[i]` the operand may be an instance of, the member
/// has a lower rank, or, when the operand is a row of the definition, a rank that is not higher.
/// `target` is the operand and the label.
fn project_ranks_ok(
    program: &Program,
    annotations: &Annotations,
    item: &Item,
    target: (usize, usize),
    s: &[usize],
) -> bool {
    let rank_of_item = ann_rank(annotations, item.ann);
    let mut i = 0;
    while i < s.len() {
        let rank = ann_rank(annotations, member_ann(annotations, s[i], target.1));
        let lower = rank < rank_of_item;
        let row = rank <= rank_of_item
            && typed_as(program, &item.scope, target.0, &Ty::Elem(Elem::Row(s[i])));
        if !(lower || row) {
            return false;
        }
        i += 1;
    }
    true
}

/// Every definition of `ss` has a unit `u` of the measure `m` of a rank below `rank`.
fn unit_set_below(
    annotations: &Annotations,
    ss: &[usize],
    m: usize,
    u: usize,
    rank: usize,
) -> bool {
    let mut k = 0;
    while k < ss.len() {
        if unit_rank(annotations, ss[k], m, u) >= rank {
            return false;
        }
        k += 1;
    }
    true
}

/// The rule `unit`: the units of the factors, in the definitions their instances are of, have a
/// lower rank than the unit expression.
fn unit_ranks_ok(program: &Program, annotations: &Annotations, item: &Item, fs: &[Factor]) -> bool {
    let rank = ann_rank(annotations, item.ann);
    let mut i = 0;
    while i < fs.len() {
        match instance_set(least_type(program, &item.scope, fs[i].instance)) {
            Some(ss) => {
                if !unit_set_below(annotations, &ss, fs[i].measure, fs[i].unit, rank) {
                    return false;
                }
            }
            None => return false,
        }
        i += 1;
    }
    true
}

/// The keys of the definition `d`, if the program has it, have a member of a rank below `rank`.
fn keys_below(program: &Program, annotations: &Annotations, d: usize, rank: usize) -> bool {
    if d >= program.definitions.len() {
        return true;
    }
    let mut k = 0;
    while k < program.definitions[d].key.len() {
        let key = program.definitions[d].key[k];
        if ann_rank(annotations, member_ann(annotations, d, key)) >= rank {
            return false;
        }
        k += 1;
    }
    true
}

/// The rule `keyed`: the keys of every definition of `s` have a rank below `rank`.
fn key_ranks_ok(program: &Program, annotations: &Annotations, s: &[usize], rank: usize) -> bool {
    let mut i = 0;
    while i < s.len() {
        if !keys_below(program, annotations, s[i], rank) {
            return false;
        }
        i += 1;
    }
    true
}

/// The rule `apply`: the evidence of every argument is below that of the application and has a
/// rank below the member it binds; the arguments are ranked too (pushed).
fn apply_ranks_ok(
    annotations: &Annotations,
    item: &Item,
    f: usize,
    args: &[Argument],
    stack: &mut Vec<Item>,
) -> bool {
    let a = item.ann;
    if args.len() != ann_parts_len(annotations, a) {
        return false;
    }
    let mut ok = true;
    let mut i = 0;
    while ok && i < args.len() {
        let part = ann_part(annotations, a, i);
        let member_rank = ann_rank(annotations, member_ann(annotations, f, args[i].label));
        ok = below(annotations, part, a) && ann_rank(annotations, part) < member_rank;
        push_part(stack, item, args[i].expr, part);
        i += 1;
    }
    ok
}

/// The rule `body`: a list operator with an operand `l` and a body `b`. The operand has a list
/// type, the body a type in the scope with a binder of the element type, and both are ranked.
fn check_body(
    program: &Program,
    annotations: &Annotations,
    item: &Item,
    l: usize,
    b: usize,
    stack: &mut Vec<Item>,
) -> bool {
    let a = item.ann;
    if ann_parts_len(annotations, a) != 2 {
        return false;
    }
    let al = ann_part(annotations, a, 0);
    let ab = ann_part(annotations, a, 1);
    if !below(annotations, al, a) || !below(annotations, ab, a) {
        return false;
    }
    let elem = match list_element(least_type(program, &item.scope, l)) {
        Some(e) => e,
        None => return false,
    };
    let inner = push_scope(&item.scope, Ty::Elem(clone_elem(&elem)));
    if least_type(program, &inner, b).is_none() {
        return false;
    }
    push_part(stack, item, l, al);
    stack.push(Item {
        expr: b,
        ann: ab,
        scope: inner,
        ops: cons_op(annotations, al, &item.ops),
    });
    true
}

/// The rule `keyed`: the operand of `unique` or `index`.
fn check_keyed(
    program: &Program,
    annotations: &Annotations,
    item: &Item,
    x: usize,
    parts: &[usize],
    stack: &mut Vec<Item>,
) -> bool {
    if ann_parts_len(annotations, item.ann) != 1
        || !push_parts_below(annotations, item, parts, stack)
    {
        return false;
    }
    let least = least_type(program, &item.scope, x);
    let s = match list_element(least) {
        Some(e) => inst_defs(&e),
        None => None,
    };
    match s {
        Some(s) => key_ranks_ok(program, annotations, &s, ann_rank(annotations, item.ann)),
        None => false,
    }
}

/// The rule `given`: the fallback, if there is one, has a lower rank.
fn check_given(
    program: &Program,
    annotations: &Annotations,
    item: &Item,
    l: usize,
    fb: Option<usize>,
    stack: &mut Vec<Item>,
) -> bool {
    let expected = if fb.is_some() { 1 } else { 0 };
    if member_ty(program, item.scope.definition, l).is_none()
        || ann_parts_len(annotations, item.ann) != expected
    {
        return false;
    }
    match fb {
        Some(f) => {
            let part = ann_part(annotations, item.ann, 0);
            if ann_rank(annotations, part) >= ann_rank(annotations, item.ann) {
                return false;
            }
            push_part(stack, item, f, part);
            true
        }
        None => true,
    }
}

/// The rules of the forms that have one of their own and are no list operator.
fn check_other(
    program: &Program,
    annotations: &Annotations,
    item: &Item,
    node: &Node,
    parts: &[usize],
    stack: &mut Vec<Item>,
) -> bool {
    let count = ann_parts_len(annotations, item.ann);
    match node {
        Node::Name(l) => {
            count == 0
                && below(
                    annotations,
                    member_ann(annotations, item.scope.definition, *l),
                    item.ann,
                )
        }
        Node::Binder(k) => {
            count == 0
                && (*k >= item.ops.len()
                    || !(ann_rank(annotations, item.ann) < item.ops[*k].0
                        || (ann_rank(annotations, item.ann) == item.ops[*k].0
                            && ann_layer(annotations, item.ann) < item.ops[*k].1)))
        }
        Node::Project(e, l, s, _) => {
            if count != 1 || !push_parts_below(annotations, item, parts, stack) {
                return false;
            }
            project_ranks_ok(program, annotations, item, (*e, *l), s)
        }
        Node::Apply(f, _, args) => apply_ranks_ok(annotations, item, *f, args, stack),
        Node::Unit(fs) => {
            if !push_parts_below(annotations, item, parts, stack) {
                return false;
            }
            unit_ranks_ok(program, annotations, item, fs)
        }
        Node::Given(l, fb) => check_given(program, annotations, item, *l, *fb, stack),
        Node::Unique(x) => check_keyed(program, annotations, item, *x, parts, stack),
        Node::Index(x) => check_keyed(program, annotations, item, *x, parts, stack),
        _ => panic!("BUG: a form with no ranking rule"),
    }
}

/// One rule of `Ranked` for an item. The items that must be ranked too are pushed.
pub(super) fn check(
    program: &Program,
    annotations: &Annotations,
    item: &Item,
    stack: &mut Vec<Item>,
) -> bool {
    let node = &program.exprs.nodes[item.expr];
    let parts = node_parts(node);
    if plain(node) {
        return push_parts_below(annotations, item, &parts, stack);
    }
    match body_op(node) {
        Some((l, b)) => check_body(program, annotations, item, l, b, stack),
        None => check_other(program, annotations, item, node, &parts, stack),
    }
}

/// `Ranked P A ⟨d, []⟩ [] e a`: the evidence is a ranking of the expression of a member or of a
/// size of the definition `d`.
pub fn ranked(
    program: &Program,
    annotations: &Annotations,
    d: usize,
    expr: usize,
    a: AnnRef,
) -> bool {
    let mut stack = Vec::new();
    stack.push(Item {
        expr,
        ann: a,
        scope: Scope {
            definition: d,
            binders: Vec::new(),
        },
        ops: Vec::new(),
    });
    let mut next = 0;
    while next < stack.len() {
        let item = copy_item(&stack[next]);
        next += 1;
        if !check(program, annotations, &item, &mut stack) {
            return false;
        }
    }
    true
}
