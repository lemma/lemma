//! The reasons of the kind `Ranking` (`Reports.lean`: `Spot.Fails .ranking`, `Spot.Secondary`,
//! `Ranked.FailsAt`, `Ranked.SecondaryAt`): at the spot of a member or of the size of a unit, the
//! path of every innermost sub-expression where the evidence is no ranking, and for the size of a
//! unit whether its rank is not below that of the unit.
//!
//! The walk is that of `Program.RankStep`: the parts of an expression with the parts of its
//! evidence, and the body of a list operator in the scope of the least element type of the
//! operand (`Typed.LeastElem`), with the rank and the layer of the operand pushed to the operands.
//! A path is listed by an explicit stack of the nodes of the tree, so a sub-expression of the table
//! that occurs at several paths gives a report for each. The ranking at a node is decided by the
//! items of `ranking.rs`.

use crate::ir::annotations::Annotations;
use crate::ir::program::{Node, Program};
use crate::ir::syntax::Ty;
use crate::plan::bound::{counts, LARGEST};
use crate::plan::measures::{find_member, member_ty};
use crate::plan::occurrences::{body_op, node_parts, Occurrence};
use crate::plan::ranking::{check, cons_op, copy_item, copy_ops, instance_set, list_element, Item};
use crate::plan::reports::{Reason, Rejection, Report, Spot};
use crate::plan::scope::{copy_scope, fits, push_scope};
use crate::plan::types::{clone_elem, inst_defs};
use crate::plan::typing::{least_type, Scope};
use crate::plan::typing_reasons::{matching_rows, rows_fit};
use crate::plan::{ann_part, ann_parts_len, ann_rank, member_ann, size_ann, unit_rank, AnnRef};

/// A node of the walk: the item (the expression, its evidence, its scope and the operands around
/// it), its path from the root, and whether `Program.NameStep` reaches it (the evidence of the root
/// fits the expression; the walk of the ranking enters the body of a list operator only where the
/// operand has a least element type, as the walk of the names does).
struct Walked {
    item: Item,
    path: Vec<usize>,
    named: bool,
}

/// An innermost failure: the path and whether it is secondary.
struct Found {
    path: Vec<usize>,
    secondary: bool,
}

/// A copy of a path.
fn copy_path(path: &[usize]) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < path.len() {
        out.push(path[i]);
        i += 1;
    }
    out
}

/// A copy of a node of the walk.
fn copy_walked(w: &Walked) -> Walked {
    Walked {
        item: copy_item(&w.item),
        path: copy_path(&w.path),
        named: w.named,
    }
}

/// Whether two paths are equal.
fn same_path(a: &[usize], b: &[usize]) -> bool {
    let mut same = a.len() == b.len();
    let mut i = 0;
    while same && i < a.len() {
        same = a[i] == b[i];
        i += 1;
    }
    same
}

/// `Ranked P A c.1 c.2 e a` for the item: the evidence is a ranking of the expression in its
/// scope and with the operands around it (the loop of `ranking::ranked`, from any item).
fn ranked_from(program: &Program, annotations: &Annotations, item: Item) -> bool {
    let mut stack = Vec::new();
    stack.push(item);
    let mut next = 0;
    let mut ok = true;
    while ok && next < stack.len() {
        let current = copy_item(&stack[next]);
        next += 1;
        ok = check(program, annotations, &current, &mut stack);
    }
    ok
}

/// The steps of `Program.RankStep` from a node: the parts that the expression and the evidence
/// both have; the body of a list operator only when the operand has a least element type.
fn children(program: &Program, annotations: &Annotations, w: &Walked) -> Vec<Walked> {
    let node = &program.exprs.nodes[w.item.expr];
    let parts = node_parts(node);
    let count = ann_parts_len(annotations, w.item.ann);
    let body = body_op(node);
    let mut out = Vec::new();
    let mut i = 0;
    while i < parts.len() && i < count {
        let ann = ann_part(annotations, w.item.ann, i);
        let mut path = copy_path(&w.path);
        path.push(i);
        let mut in_body = false;
        let mut operand = 0;
        if let Some((l, _)) = body {
            if i == 1 {
                in_body = true;
                operand = l;
            }
        }
        if in_body {
            let al = ann_part(annotations, w.item.ann, 0);
            let least = least_type(program, &w.item.scope, operand);
            if let Some(elem) = list_element(least) {
                out.push(Walked {
                    item: Item {
                        expr: parts[i],
                        ann,
                        scope: push_scope(&w.item.scope, Ty::Elem(clone_elem(&elem))),
                        ops: cons_op(annotations, al, &w.item.ops),
                    },
                    path,
                    named: w.named,
                });
            }
        } else {
            out.push(Walked {
                item: Item {
                    expr: parts[i],
                    ann,
                    scope: copy_scope(&w.item.scope),
                    ops: copy_ops(&w.item.ops),
                },
                path,
                named: w.named,
            });
        }
        i += 1;
    }
    out
}

/// `Ranked.Unsupported` of the node: a typing that the rule of its form asks does not hold.
fn unsupported(program: &Program, annotations: &Annotations, w: &Walked) -> bool {
    let item = &w.item;
    let node = &program.exprs.nodes[item.expr];
    match node {
        Node::Project(x, l, s, _) => {
            let rank = ann_rank(annotations, item.ann);
            let mut not_below = false;
            let mut i = 0;
            while i < s.len() {
                if ann_rank(annotations, member_ann(annotations, s[i], *l)) >= rank {
                    not_below = true;
                }
                i += 1;
            }
            not_below && least_type(program, &item.scope, *x).is_none()
        }
        Node::Unit(fs) => {
            let mut found = false;
            let mut i = 0;
            while !found && i < fs.len() {
                found = instance_set(least_type(program, &item.scope, fs[i].instance)).is_none();
                i += 1;
            }
            found
        }
        Node::Unique(x) => keyed_unsupported(program, item, *x),
        Node::Index(x) => keyed_unsupported(program, item, *x),
        _ => match body_op(node) {
            Some((l, b)) => match list_element(least_type(program, &item.scope, l)) {
                Some(elem) => {
                    let inner = push_scope(&item.scope, Ty::Elem(clone_elem(&elem)));
                    least_type(program, &inner, b).is_none()
                }
                None => true,
            },
            None => false,
        },
    }
}

/// The operand of a `unique` or an `index` is no list of instances or rows.
fn keyed_unsupported(program: &Program, item: &Item, x: usize) -> bool {
    match list_element(least_type(program, &item.scope, x)) {
        Some(e) => inst_defs(&e).is_none(),
        None => true,
    }
}

/// `Ranked.SecondaryAt` at the innermost node: `Ranked.Unsupported`, or the evidence has not the
/// shape of the expression, or a `given` whose member is missing (`Program.NameBreaks`), the walk of
/// the names reaching the node.
fn secondary(program: &Program, annotations: &Annotations, w: &Walked) -> bool {
    let node = &program.exprs.nodes[w.item.expr];
    if ann_parts_len(annotations, w.item.ann) != node_parts(node).len() {
        return true;
    }
    if unsupported(program, annotations, w) {
        return true;
    }
    match node {
        Node::Given(l, _) => w.named && member_ty(program, w.item.scope.definition, *l).is_none(),
        _ => false,
    }
}

/// `Ranked.FailsAt` for every path: the innermost nodes where the evidence is no ranking, each
/// with `Ranked.SecondaryAt`. Nothing when the evidence is a ranking at the root.
fn rank_paths(
    program: &Program,
    annotations: &Annotations,
    d: usize,
    expr: usize,
    a: AnnRef,
) -> Vec<Found> {
    let mut found = Vec::new();
    let root = Walked {
        item: Item {
            expr,
            ann: a,
            scope: Scope {
                definition: d,
                binders: Vec::new(),
            },
            ops: Vec::new(),
        },
        path: Vec::new(),
        named: fits(program, annotations, expr, a),
    };
    if ranked_from(program, annotations, copy_item(&root.item)) {
        return found;
    }
    let mut stack = Vec::new();
    stack.push(root);
    let mut next = 0;
    while next < stack.len() {
        let w = copy_walked(&stack[next]);
        next += 1;
        let kids = children(program, annotations, &w);
        let mut all = true;
        let mut k = 0;
        while all && k < kids.len() {
            all = ranked_from(program, annotations, copy_item(&kids[k].item));
            k += 1;
        }
        if all && !ranked_from(program, annotations, copy_item(&w.item)) {
            found.push(Found {
                path: copy_path(&w.path),
                secondary: secondary(program, annotations, &w),
            });
        }
        let mut k = 0;
        while k < kids.len() {
            stack.push(copy_walked(&kids[k]));
            k += 1;
        }
    }
    found
}

/// Whether `found` has a failure at the path.
fn has_path(found: &[Found], path: &[usize]) -> bool {
    let mut has = false;
    let mut i = 0;
    while !has && i < found.len() {
        has = same_path(&found[i].path, path);
        i += 1;
    }
    has
}

/// The failure `f` is in `found`: with the flag or-ed when its path is there already, else added.
fn add_one(found: Vec<Found>, f: &Found) -> Vec<Found> {
    let has = has_path(&found, &f.path);
    let mut out = Vec::new();
    let mut i = 0;
    while i < found.len() {
        let same = same_path(&found[i].path, &f.path);
        out.push(Found {
            path: copy_path(&found[i].path),
            secondary: found[i].secondary || (same && f.secondary),
        });
        i += 1;
    }
    if !has {
        out.push(Found {
            path: copy_path(&f.path),
            secondary: f.secondary,
        });
    }
    out
}

/// The failures of `more` are in `found`, with the flag or-ed when a path is there already.
fn add_found(found: Vec<Found>, more: &[Found]) -> Vec<Found> {
    let mut found = found;
    let mut j = 0;
    while j < more.len() {
        found = add_one(found, &more[j]);
        j += 1;
    }
    found
}

/// `Program.TooManyOccurrences`: more than `LARGEST` occurrences of expressions and scopes in the
/// whole program, or of list operators with a body (`occs[d]` are those of the definition `d` with
/// no frames).
fn too_many_occurrences(program: &Program, occs: &[Vec<Occurrence>]) -> bool {
    let (expressions, scopes) = counts(program, occs);
    expressions > LARGEST as u128 || scopes > LARGEST as u128
}

/// The reports of the failures at paths, appended to `out`.
fn push_found(spot: Spot, found: &[Found], mut out: Vec<Report>) -> Vec<Report> {
    let mut i = 0;
    while i < found.len() {
        out.push(Report {
            spot,
            rejection: Rejection::Ranking,
            reason: Reason::Rank(copy_path(&found[i].path)),
            secondary: found[i].secondary,
        });
        i += 1;
    }
    out
}

/// The reasons of the ranking of the expression of the member `label` of the definition `d`.
pub(super) fn member_reasons(
    program: &Program,
    annotations: &Annotations,
    occs: &[Vec<Occurrence>],
    d: usize,
    label: usize,
    out: Vec<Report>,
) -> Vec<Report> {
    let mi = match find_member(&program.definitions[d], label) {
        Some(i) => i,
        None => return out,
    };
    if too_many_occurrences(program, occs) {
        return out;
    }
    let a = member_ann(annotations, d, label);
    let expr = program.definitions[d].members[mi].expr;
    if !fits(program, annotations, expr, a) {
        return out;
    }
    let found = rank_paths(program, annotations, d, expr, a);
    push_found(Spot::Member(d, label), &found, out)
}

/// The reasons of the ranking of the size of the unit `u` of the table of the measure `m` of the
/// definition `d`: the failures of every row with the name, and the rank of the size not below that
/// of the unit.
pub(super) fn size_reasons_of(
    program: &Program,
    annotations: &Annotations,
    occs: &[Vec<Occurrence>],
    spot: (usize, usize, usize),
    mut out: Vec<Report>,
) -> Vec<Report> {
    let (d, m, u) = spot;
    let a = size_ann(annotations, d, m, u);
    let rows = matching_rows(program, d, m, u);
    let paths =
        !too_many_occurrences(program, occs) && rows_fit(program, annotations, d, m, u, &rows);
    let mut found: Vec<Found> = Vec::new();
    let mut any = false;
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        if program.definitions[d].tables[t].measure == m {
            let mut r = 0;
            while r < program.definitions[d].tables[t].rows.len() {
                if program.definitions[d].tables[t].rows[r].name == u {
                    any = true;
                    if paths {
                        let size = program.definitions[d].tables[t].rows[r].size;
                        let here = rank_paths(program, annotations, d, size, a);
                        found = add_found(found, &here);
                    }
                }
                r += 1;
            }
        }
        t += 1;
    }
    if any && ann_rank(annotations, a) >= unit_rank(annotations, d, m, u) {
        out.push(Report {
            spot: Spot::Size(d, m, u),
            rejection: Rejection::Ranking,
            reason: Reason::UnitRank,
            secondary: false,
        });
    }
    push_found(Spot::Size(d, m, u), &found, out)
}
