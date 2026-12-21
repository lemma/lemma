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

use crate::eval::storage::Stop;
use crate::eval::table::KeyTable;
use crate::ir::annotations::Annotations;
use crate::ir::program::{Argument, Factor, Node, Program};
use crate::ir::syntax::{Elem, Ty};
use crate::plan::occurrences::{body_op, part, part_len, root_annotation};
use crate::plan::reports::ReportBuffer;
use crate::plan::types::{inst_defs, InstanceDefs};
use crate::plan::typing::{check_type, Scope};
use crate::plan::{ann_layer, ann_part, ann_parts_len, ann_rank, unit_rank, AnnRef};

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
pub(super) fn instance_set(least: Option<Ty>) -> Option<InstanceDefs> {
    match least {
        Some(Ty::Elem(e)) => inst_defs(e),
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

/// Copy the enclosing rank and layer pairs, nearest first.
pub(super) fn copy_ops(
    mut copy: Vec<(usize, usize)>,
    ops: &[(usize, usize)],
    operand: Option<(usize, usize)>,
) -> Vec<(usize, usize)> {
    if let Some(pair) = operand {
        copy.push(pair);
    }
    let mut i = 0;
    while i < ops.len() {
        copy.push(ops[i]);
        i += 1;
    }
    copy
}

/// Transfer the owned scope and operands out of a consumed queue slot.
fn take_item(item: &mut Item) -> Item {
    let mut current = Item {
        expr: item.expr,
        ann: item.ann,
        scope: Scope {
            definition: item.scope.definition,
            binders: Vec::new(),
        },
        ops: Vec::new(),
    };
    core::mem::swap(item, &mut current);
    current
}

/// The expression `expr` with the evidence `ann`, in the scope and with the operands of `item`,
/// is to be ranked too.
fn push_part<M: ReportBuffer>(
    host: &mut M,
    stack: Vec<Item>,
    item: &Item,
    expr: usize,
    ann: AnnRef,
) -> Result<Vec<Item>, Stop> {
    let scope = host.child_scope(&item.scope, None)?;
    let ops = host.rank_ops(&item.ops, None)?;
    host.rank_item(
        stack,
        Item {
            expr,
            ann,
            scope,
            ops,
        },
    )
}

/// The evidence of every part is below that of the expression, and the parts are ranked: pushes
/// the parts. Fails when the evidence has not the parts of the expression (`hl`, `hb`).
fn push_parts_below<M: ReportBuffer>(
    host: &mut M,
    annotations: &Annotations,
    item: &Item,
    node: &Node,
    mut stack: Vec<Item>,
) -> Result<(bool, Vec<Item>), Stop> {
    let count = part_len(node);
    if count != ann_parts_len(annotations, item.ann) {
        return Ok((false, stack));
    }
    let mut i = 0;
    let mut valid = true;
    while valid && i < count {
        let ann = ann_part(annotations, item.ann, i);
        valid = below(annotations, ann, item.ann);
        if valid {
            stack = push_part(host, stack, item, part(node, i), ann)?;
        }
        i += 1;
    }
    Ok((valid, stack))
}

/// The rule `project`: for every definition `s[i]` the operand may be an instance of, the member
/// has a lower rank, or, when the operand is a row of the definition, a rank that is not higher.
/// `target` is the operand and the label.
fn project_ranks_ok<M: ReportBuffer>(
    host: &mut M,
    indexes: (&KeyTable, &KeyTable),
    program: &Program,
    annotations: &Annotations,
    item: &Item,
    target: (usize, usize),
    s: &[usize],
) -> Result<bool, Stop> {
    let (members, roots) = indexes;
    let rank_of_item = ann_rank(annotations, item.ann);
    let mut i = 0;
    while i < s.len() {
        let rank = ann_rank(
            annotations,
            root_annotation(annotations, roots, s[i], target.1),
        );
        if rank > rank_of_item {
            return Ok(false);
        }
        if rank == rank_of_item {
            let least = host.infer(members, program, &item.scope, None, target.0)?;
            let typed = match least {
                Some(ty) => check_type(
                    program,
                    item.scope.definition,
                    &ty,
                    &Ty::Elem(Elem::Row(s[i])),
                ),
                None => false,
            };
            if !typed {
                return Ok(false);
            }
        }
        i += 1;
    }
    Ok(true)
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
fn unit_ranks_ok<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    program: &Program,
    annotations: &Annotations,
    item: &Item,
    fs: &[Factor],
) -> Result<bool, Stop> {
    let rank = ann_rank(annotations, item.ann);
    let mut i = 0;
    while i < fs.len() {
        match instance_set(host.infer(members, program, &item.scope, None, fs[i].instance)?) {
            Some(ss) => {
                if !unit_set_below(annotations, ss.as_slice(), fs[i].measure, fs[i].unit, rank) {
                    return Ok(false);
                }
            }
            None => return Ok(false),
        }
        i += 1;
    }
    Ok(true)
}

/// The keys of the definition `d`, if the program has it, have a member of a rank below `rank`.
fn keys_below(
    roots: &KeyTable,
    program: &Program,
    annotations: &Annotations,
    d: usize,
    rank: usize,
) -> bool {
    if d >= program.definitions.len() {
        return true;
    }
    let mut k = 0;
    while k < program.definitions[d].key.len() {
        let key = program.definitions[d].key[k];
        if ann_rank(annotations, root_annotation(annotations, roots, d, key)) >= rank {
            return false;
        }
        k += 1;
    }
    true
}

/// The rule `keyed`: the keys of every definition of `s` have a rank below `rank`.
fn key_ranks_ok(
    roots: &KeyTable,
    program: &Program,
    annotations: &Annotations,
    s: &[usize],
    rank: usize,
) -> bool {
    let mut i = 0;
    while i < s.len() {
        if !keys_below(roots, program, annotations, s[i], rank) {
            return false;
        }
        i += 1;
    }
    true
}

/// The rule `apply`: the evidence of every argument is below that of the application and has a
/// rank below the member it binds; the arguments are ranked too (pushed).
fn apply_ranks_ok<M: ReportBuffer>(
    host: &mut M,
    roots: &KeyTable,
    annotations: &Annotations,
    item: &Item,
    f: usize,
    args: &[Argument],
    mut stack: Vec<Item>,
) -> Result<(bool, Vec<Item>), Stop> {
    let a = item.ann;
    if args.len() != ann_parts_len(annotations, a) {
        return Ok((false, stack));
    }
    let mut ok = true;
    let mut i = 0;
    while ok && i < args.len() {
        let part = ann_part(annotations, a, i);
        let member_rank = ann_rank(
            annotations,
            root_annotation(annotations, roots, f, args[i].label),
        );
        ok = below(annotations, part, a) && ann_rank(annotations, part) < member_rank;
        stack = push_part(host, stack, item, args[i].expr, part)?;
        i += 1;
    }
    Ok((ok, stack))
}

/// The rule `body`: a list operator with an operand `l` and a body `b`. The operand has a list
/// type, the body a type in the scope with a binder of the element type, and both are ranked.
fn check_body<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    program: &Program,
    annotations: &Annotations,
    item: &Item,
    parts: (usize, usize),
    stack: Vec<Item>,
) -> Result<(bool, Vec<Item>), Stop> {
    let (l, b) = parts;
    let a = item.ann;
    if ann_parts_len(annotations, a) != 2 {
        return Ok((false, stack));
    }
    let al = ann_part(annotations, a, 0);
    let ab = ann_part(annotations, a, 1);
    if !below(annotations, al, a) || !below(annotations, ab, a) {
        return Ok((false, stack));
    }
    let elem = match list_element(host.infer(members, program, &item.scope, None, l)?) {
        Some(e) => e,
        None => return Ok((false, stack)),
    };
    let inner = host.child_scope(&item.scope, Some(Ty::Elem(elem)))?;
    if host.infer(members, program, &inner, None, b)?.is_none() {
        return Ok((false, stack));
    }
    let stack = push_part(host, stack, item, l, al)?;
    let ops = host.rank_ops(
        &item.ops,
        Some((ann_rank(annotations, al), ann_layer(annotations, al))),
    )?;
    let stack = host.rank_item(
        stack,
        Item {
            expr: b,
            ann: ab,
            scope: inner,
            ops,
        },
    )?;
    Ok((true, stack))
}

/// The rule `keyed`: the operand of `unique` or `index`.
fn check_keyed<M: ReportBuffer>(
    host: &mut M,
    indexes: (&KeyTable, &KeyTable),
    program: &Program,
    annotations: &Annotations,
    item: &Item,
    source: (usize, &Node),
    stack: Vec<Item>,
) -> Result<(bool, Vec<Item>), Stop> {
    let (x, node) = source;
    if ann_parts_len(annotations, item.ann) != 1 {
        return Ok((false, stack));
    }
    let (valid, stack) = push_parts_below(host, annotations, item, node, stack)?;
    if !valid {
        return Ok((false, stack));
    }
    let least = host.infer(indexes.0, program, &item.scope, None, x)?;
    let s = match list_element(least) {
        Some(e) => inst_defs(e),
        None => None,
    };
    let valid = match s {
        Some(s) => key_ranks_ok(
            indexes.1,
            program,
            annotations,
            s.as_slice(),
            ann_rank(annotations, item.ann),
        ),
        None => false,
    };
    Ok((valid, stack))
}

/// The rule `given`: the fallback, if there is one, has a lower rank.
fn check_given<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    annotations: &Annotations,
    item: &Item,
    l: usize,
    fb: Option<usize>,
    stack: Vec<Item>,
) -> Result<(bool, Vec<Item>), Stop> {
    let expected = if fb.is_some() { 1 } else { 0 };
    if members.get((item.scope.definition, l, 0)).is_none()
        || ann_parts_len(annotations, item.ann) != expected
    {
        return Ok((false, stack));
    }
    match fb {
        Some(f) => {
            let part = ann_part(annotations, item.ann, 0);
            if ann_rank(annotations, part) >= ann_rank(annotations, item.ann) {
                return Ok((false, stack));
            }
            let stack = push_part(host, stack, item, f, part)?;
            Ok((true, stack))
        }
        None => Ok((true, stack)),
    }
}

/// The rules of the forms that have one of their own and are no list operator.
fn check_other<M: ReportBuffer>(
    host: &mut M,
    indexes: (&KeyTable, &KeyTable),
    program: &Program,
    annotations: &Annotations,
    item: &Item,
    node: &Node,
    stack: Vec<Item>,
) -> Result<(bool, Vec<Item>), Stop> {
    let (members, roots) = indexes;
    let count = ann_parts_len(annotations, item.ann);
    match node {
        Node::Name(l) => Ok((
            count == 0
                && below(
                    annotations,
                    root_annotation(annotations, roots, item.scope.definition, *l),
                    item.ann,
                ),
            stack,
        )),
        Node::Binder(k) => Ok((
            count == 0
                && (*k >= item.ops.len()
                    || !(ann_rank(annotations, item.ann) < item.ops[*k].0
                        || (ann_rank(annotations, item.ann) == item.ops[*k].0
                            && ann_layer(annotations, item.ann) < item.ops[*k].1))),
            stack,
        )),
        Node::Project(e, l, s, _) => {
            if count != 1 {
                return Ok((false, stack));
            }
            let (valid, stack) = push_parts_below(host, annotations, item, node, stack)?;
            if !valid {
                return Ok((false, stack));
            }
            let valid = project_ranks_ok(host, indexes, program, annotations, item, (*e, *l), s)?;
            Ok((valid, stack))
        }
        Node::Apply(f, _, args) => apply_ranks_ok(host, roots, annotations, item, *f, args, stack),
        Node::Unit(fs) => {
            let (valid, stack) = push_parts_below(host, annotations, item, node, stack)?;
            if !valid {
                return Ok((false, stack));
            }
            let valid = unit_ranks_ok(host, members, program, annotations, item, fs)?;
            Ok((valid, stack))
        }
        Node::Given(l, fb) => check_given(host, members, annotations, item, *l, *fb, stack),
        Node::Unique(x) | Node::Index(x) => {
            check_keyed(host, indexes, program, annotations, item, (*x, node), stack)
        }
        _ => panic!("BUG: a form with no ranking rule"),
    }
}

fn check<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    roots: &KeyTable,
    program: &Program,
    annotations: &Annotations,
    item: &Item,
    stack: Vec<Item>,
) -> Result<(bool, Vec<Item>), Stop> {
    let node = &program.exprs.nodes[item.expr];
    if plain(node) {
        return push_parts_below(host, annotations, item, node, stack);
    }
    match body_op(node) {
        Some((l, b)) => check_body(host, members, program, annotations, item, (l, b), stack),
        None => check_other(
            host,
            (members, roots),
            program,
            annotations,
            item,
            node,
            stack,
        ),
    }
}

/// Check the borrowed root first. Only its descendants occupy queue slots.
pub(super) fn ranked_from<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    roots: &KeyTable,
    program: &Program,
    annotations: &Annotations,
    root: &Item,
) -> Result<bool, Stop> {
    let (mut valid, mut stack) =
        check(host, members, roots, program, annotations, root, Vec::new())?;
    let mut next = 0;
    while valid && next < stack.len() {
        let item = take_item(&mut stack[next]);
        next += 1;
        (valid, stack) = check(host, members, roots, program, annotations, &item, stack)?;
    }
    Ok(valid)
}

/// `Ranked P A ⟨d, []⟩ [] e a`: the evidence is a ranking of the expression of a member or of a
/// size of the definition `d`.
pub(super) fn ranked<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    roots: &KeyTable,
    program: &Program,
    annotations: &Annotations,
    site: (usize, usize, AnnRef),
) -> Result<bool, Stop> {
    let (d, expr, a) = site;
    let root = Item {
        expr,
        ann: a,
        scope: Scope {
            definition: d,
            binders: Vec::new(),
        },
        ops: Vec::new(),
    };
    ranked_from(host, members, roots, program, annotations, &root)
}
