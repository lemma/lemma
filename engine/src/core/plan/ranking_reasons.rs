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

use crate::eval::storage::Stop;
use crate::eval::table::KeyTable;
use crate::ir::annotations::Annotations;
use crate::ir::program::{Node, Program};
use crate::ir::syntax::{same_ids, Ty};
use crate::plan::occurrences::{body_op, part, part_len, root_annotation};
use crate::plan::ranking::{instance_set, list_element, ranked_from, Item};
use crate::plan::reports::{Reason, Rejection, Report, ReportBuffer, Spot};
use crate::plan::scope::member_fits;
use crate::plan::scope_reasons::sizes_fit;
use crate::plan::types::is_instance;
use crate::plan::typing::Scope;
use crate::plan::typing_reasons::next_row;
use crate::plan::{ann_layer, ann_part, ann_parts_len, ann_rank, size_ann, unit_rank, AnnRef};

/// A node of the walk: the item (the expression, its evidence, its scope and the operands around
/// it), its path from the root, and whether `Program.NameStep` reaches it (the evidence of the root
/// fits the expression; the walk of the ranking enters the body of a list operator only where the
/// operand has a least element type, as the walk of the names does).
pub(crate) struct Walked {
    item: Item,
    path: Vec<usize>,
    named: bool,
}

/// An innermost failure: the path and whether it is secondary.
pub(crate) struct Found {
    path: Vec<usize>,
    secondary: bool,
}

/// Consume a queue entry once, leaving its slot free of owned buffers.
fn take_walked(w: &mut Walked) -> Walked {
    let mut node = Walked {
        item: Item {
            expr: w.item.expr,
            ann: w.item.ann,
            scope: Scope {
                definition: w.item.scope.definition,
                binders: Vec::new(),
            },
            ops: Vec::new(),
        },
        path: Vec::new(),
        named: w.named,
    };
    core::mem::swap(&mut node, w);
    node
}

/// A child inherits the surrounding operands and may introduce its own.
struct Child {
    expr: usize,
    ann: AnnRef,
    binder: Option<Ty>,
    operand: Option<(usize, usize)>,
}

/// A list body has a rank step only when its operand has a least element type.
fn child_item<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    program: &Program,
    annotations: &Annotations,
    item: &Item,
    parts: (&Node, Option<(usize, usize)>),
    i: usize,
) -> Result<Option<Child>, Stop> {
    let (node, body) = parts;
    let ann = ann_part(annotations, item.ann, i);
    if let Some((operand, _)) = body {
        if i == 1 {
            let al = ann_part(annotations, item.ann, 0);
            let least = host.infer(members, program, &item.scope, None, operand)?;
            if let Some(elem) = list_element(least) {
                return Ok(Some(Child {
                    expr: part(node, i),
                    ann,
                    binder: Some(Ty::Elem(elem)),
                    operand: Some((ann_rank(annotations, al), ann_layer(annotations, al))),
                }));
            }
            return Ok(None);
        }
    }
    Ok(Some(Child {
        expr: part(node, i),
        ann,
        binder: None,
        operand: None,
    }))
}

fn enqueue_child<M: ReportBuffer>(
    host: &mut M,
    stack: &mut Vec<Walked>,
    w: &Walked,
    i: usize,
    child: Option<Child>,
) -> Result<(), Stop> {
    if let Some(kid) = child {
        let item = Item {
            expr: kid.expr,
            ann: kid.ann,
            scope: host.child_scope(&w.item.scope, kid.binder)?,
            ops: host.rank_ops(&w.item.ops, kid.operand)?,
        };
        let path = host.child_path(&w.path, i)?;
        host.rank_position(
            stack,
            Walked {
                item,
                path,
                named: w.named,
            },
        )?;
    }
    Ok(())
}

/// Append the rank steps in part order. The new suffix is also the set
/// of children whose rankings determine whether this failure is innermost.
fn children<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    stack: &mut Vec<Walked>,
    program: &Program,
    annotations: &Annotations,
    w: &Walked,
) -> Result<(), Stop> {
    let node = &program.exprs.nodes[w.item.expr];
    let length = part_len(node);
    let count = ann_parts_len(annotations, w.item.ann);
    let body = body_op(node);
    let mut i = 0;
    while i < length && i < count {
        let child = child_item(
            host,
            members,
            program,
            annotations,
            &w.item,
            (node, body),
            i,
        )?;
        enqueue_child(host, stack, w, i, child)?;
        i += 1;
    }
    Ok(())
}

/// `Ranked.Unsupported` of the node: a typing that the rule of its form asks does not hold.
fn unsupported<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    roots: &KeyTable,
    program: &Program,
    annotations: &Annotations,
    w: &Walked,
) -> Result<bool, Stop> {
    let item = &w.item;
    let node = &program.exprs.nodes[item.expr];
    Ok(match node {
        Node::Project(x, l, s, _) => {
            let rank = ann_rank(annotations, item.ann);
            let mut not_below = false;
            let mut i = 0;
            while i < s.len() {
                if ann_rank(annotations, root_annotation(annotations, roots, s[i], *l)) >= rank {
                    not_below = true;
                }
                i += 1;
            }
            not_below
                && host
                    .infer(members, program, &item.scope, None, *x)?
                    .is_none()
        }
        Node::Unit(fs) => {
            let mut found = false;
            let mut i = 0;
            while !found && i < fs.len() {
                let least = host.infer(members, program, &item.scope, None, fs[i].instance)?;
                found = instance_set(least).is_none();
                i += 1;
            }
            found
        }
        Node::Unique(x) => return keyed_unsupported(host, members, program, item, *x),
        Node::Index(x) => return keyed_unsupported(host, members, program, item, *x),
        _ => match body_op(node) {
            Some((l, b)) => {
                match list_element(host.infer(members, program, &item.scope, None, l)?) {
                    Some(elem) => {
                        let head = Ty::Elem(elem);
                        host.infer(members, program, &item.scope, Some(&head), b)?
                            .is_none()
                    }
                    None => true,
                }
            }
            None => false,
        },
    })
}

/// The operand of a `unique` or an `index` is no list of instances or rows.
fn keyed_unsupported<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    program: &Program,
    item: &Item,
    x: usize,
) -> Result<bool, Stop> {
    Ok(
        match list_element(host.infer(members, program, &item.scope, None, x)?) {
            Some(e) => !is_instance(&e),
            None => true,
        },
    )
}

/// `Ranked.SecondaryAt` at the innermost node: `Ranked.Unsupported`, or the evidence has not the
/// shape of the expression, or a `given` whose member is missing (`Program.NameBreaks`), the walk of
/// the names reaching the node.
fn secondary<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    roots: &KeyTable,
    program: &Program,
    annotations: &Annotations,
    w: &Walked,
) -> Result<bool, Stop> {
    let node = &program.exprs.nodes[w.item.expr];
    if ann_parts_len(annotations, w.item.ann) != part_len(node) {
        return Ok(true);
    }
    if unsupported(host, members, roots, program, annotations, w)? {
        return Ok(true);
    }
    Ok(match node {
        Node::Given(l, _) => w.named && members.get((w.item.scope.definition, *l, 0)).is_none(),
        _ => false,
    })
}

fn ranked_children<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    roots: &KeyTable,
    program: &Program,
    annotations: &Annotations,
    stack: &[Walked],
    mut k: usize,
) -> Result<bool, Stop> {
    let mut all = true;
    while all && k < stack.len() {
        all = ranked_from(host, members, roots, program, annotations, &stack[k].item)?;
        k += 1;
    }
    Ok(all)
}

fn visit_rank<M: ReportBuffer>(
    members: &KeyTable,
    roots: &KeyTable,
    program: &Program,
    annotations: &Annotations,
    stack: &mut Vec<Walked>,
    next: usize,
    output: (&mut M, &mut Vec<Found>),
) -> Result<(), Stop> {
    let (host, found) = output;
    let w = take_walked(&mut stack[next]);
    let k = stack.len();
    children(host, members, stack, program, annotations, &w)?;
    let all = ranked_children(host, members, roots, program, annotations, stack, k)?;
    if all && !ranked_from(host, members, roots, program, annotations, &w.item)? {
        let secondary = secondary(host, members, roots, program, annotations, &w)?;
        host.rank_failure(
            found,
            Found {
                path: w.path,
                secondary,
            },
        )?;
    }
    Ok(())
}

fn discover_rank<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    roots: &KeyTable,
    program: &Program,
    annotations: &Annotations,
    root: Walked,
) -> Result<Vec<Found>, Stop> {
    let mut found = Vec::new();
    let mut stack = Vec::new();
    host.rank_position(&mut stack, root)?;
    let mut next = 0;
    while next < stack.len() {
        visit_rank(
            members,
            roots,
            program,
            annotations,
            &mut stack,
            next,
            (host, &mut found),
        )?;
        next += 1;
    }
    Ok(found)
}

/// `Ranked.FailsAt` for every path: the innermost nodes where the evidence is no ranking, each
/// with `Ranked.SecondaryAt`. Callers check that the member or every matching
/// unit row fits its evidence before entering the walk.
fn rank_paths<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    roots: &KeyTable,
    program: &Program,
    annotations: &Annotations,
    site: (usize, usize, AnnRef),
) -> Result<Vec<Found>, Stop> {
    let (d, expr, a) = site;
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
        named: true,
    };
    if ranked_from(host, members, roots, program, annotations, &root.item)? {
        return Ok(Vec::new());
    }
    discover_rank(host, members, roots, program, annotations, root)
}

/// The failure `f` is in `found`: with the flag or-ed when its path is there already, else added.
fn add_one<M: ReportBuffer>(
    host: &mut M,
    mut found: Vec<Found>,
    f: Found,
) -> Result<Vec<Found>, Stop> {
    let mut has = false;
    let mut i = 0;
    while i < found.len() {
        if same_ids(&found[i].path, &f.path) {
            has = true;
            found[i].secondary |= f.secondary;
        }
        i += 1;
    }
    if !has {
        host.rank_failure(&mut found, f)?;
    }
    Ok(found)
}

/// The failures of `more` are in `found`, with the flag or-ed when a path is there already.
fn add_found<M: ReportBuffer>(
    host: &mut M,
    mut found: Vec<Found>,
    mut more: Vec<Found>,
) -> Result<Vec<Found>, Stop> {
    let mut j = 0;
    while j < more.len() {
        let mut path = Vec::new();
        core::mem::swap(&mut path, &mut more[j].path);
        found = add_one(
            host,
            found,
            Found {
                path,
                secondary: more[j].secondary,
            },
        )?;
        j += 1;
    }
    Ok(found)
}

/// The reports of the failures at paths, appended to `out`.
fn push_found<M: ReportBuffer>(
    spot: Spot,
    found: &[Found],
    mut out: Vec<Report>,
    host: &mut M,
) -> Result<Vec<Report>, Stop> {
    let mut i = 0;
    while i < found.len() {
        let path = host.path(&found[i].path)?;
        host.report(
            &mut out,
            Report {
                spot,
                rejection: Rejection::Ranking,
                reason: Reason::Rank(path),
                secondary: found[i].secondary,
            },
        )?;
        i += 1;
    }
    Ok(out)
}

/// The reasons of the ranking of the expression of the member `label` of the definition `d`.
pub(super) fn member_reasons<M: ReportBuffer>(
    shared: &super::Shared,
    program: &Program,
    annotations: &Annotations,
    d: usize,
    label: usize,
    out: Vec<Report>,
    host: &mut M,
) -> Result<Vec<Report>, Stop> {
    let mi = match shared.members.get((d, label, 0)) {
        Some(i) => i,
        None => return Ok(out),
    };
    let a = root_annotation(annotations, &shared.roots, d, label);
    let expr = program.definitions[d].members[mi].expr;
    if !member_fits(program, annotations, shared, d, mi) {
        return Ok(out);
    }
    let found = rank_paths(
        host,
        &shared.members,
        &shared.roots,
        program,
        annotations,
        (d, expr, a),
    )?;
    push_found(Spot::Member(d, label), &found, out, host)
}

fn rank_rows<M: ReportBuffer>(
    host: &mut M,
    members: &KeyTable,
    roots: &KeyTable,
    program: &Program,
    annotations: &Annotations,
    spot: (usize, usize, usize),
    evidence: (AnnRef, bool),
) -> Result<(Vec<Found>, bool), Stop> {
    let (d, m, u) = spot;
    let (a, paths) = evidence;
    let mut found = Vec::new();
    let mut any = false;
    let mut cursor = (0, 0);
    while let Some((t, r)) = next_row(program, d, (m, u), cursor) {
        any = true;
        if paths {
            let size = program.definitions[d].tables[t].rows[r].size;
            let here = rank_paths(host, members, roots, program, annotations, (d, size, a))?;
            found = add_found(host, found, here)?;
        }
        cursor = (t, r + 1);
    }
    Ok((found, any))
}

/// The reasons of the ranking of the size of the unit `u` of the table of the measure `m` of the
/// definition `d`: the failures of every row with the name, and the rank of the size not below that
/// of the unit.
pub(super) fn size_reasons_of<M: ReportBuffer>(
    shared: &super::Shared,
    program: &Program,
    annotations: &Annotations,
    spot: (usize, usize, usize),
    output: (&mut M, Vec<Report>),
) -> Result<Vec<Report>, Stop> {
    let (host, mut out) = output;
    let (d, m, u) = spot;
    let a = size_ann(annotations, d, m, u);
    let paths = sizes_fit(program, annotations, spot, shared);
    let (found, any) = rank_rows(
        host,
        &shared.members,
        &shared.roots,
        program,
        annotations,
        spot,
        (a, paths),
    )?;
    if any && ann_rank(annotations, a) >= unit_rank(annotations, d, m, u) {
        host.report(
            &mut out,
            Report {
                spot: Spot::Size(d, m, u),
                rejection: Rejection::Ranking,
                reason: Reason::UnitRank,
                secondary: false,
            },
        )?;
    }
    push_found(Spot::Size(d, m, u), &found, out, host)
}

#[cfg(test)]
mod tests {
    use super::{add_found, push_found, Found, Reason, Rejection, Report, Spot, Stop};
    use crate::plan::tests::Reservations;
    #[test]
    fn ranking_classification_stops_at_each_denied_inference_request() {
        use super::{AnnRef, Item, Node, Scope, Walked};
        use crate::ir::program::Factor;
        use crate::ir::syntax::{Elem, Ty};

        let (mut program, annotations) = crate::plan::tests::base();
        let given = program.definitions[0].members[0].expr;
        let instance = program.exprs.intern(Node::SelfInstance);
        let factor = |instance| Factor {
            instance,
            measure: 0,
            unit: 0,
            exponent: 1,
        };
        let list = program.exprs.intern(Node::List(Vec::new(), Elem::Number));
        let binder = program.exprs.intern(Node::Binder(0));
        let single = &[16, 1, 1, 1, 1][..];
        let cases = [
            (Node::Unique(given), single, true),
            (Node::Index(given), single, true),
            (
                Node::Project(given, 0, vec![0], Ty::Elem(Elem::Number)),
                single,
                false,
            ),
            (
                Node::Project(given, 0, Vec::new(), Ty::Elem(Elem::Number)),
                &[][..],
                false,
            ),
            (Node::Map(given, given), single, true),
            (
                Node::Map(list, binder),
                &[16, 1, 1, 1, 1, 16, 1, 1, 1, 1, 1][..],
                false,
            ),
            (
                Node::Unit(vec![factor(instance), factor(given), factor(instance)]),
                &[16, 1, 1, 1, 1, 1, 1, 16, 1, 1, 1, 1][..],
                true,
            ),
        ];
        for (node, writes, expected) in cases {
            let expr = program.exprs.intern(node);
            let root = Walked {
                item: Item {
                    expr,
                    ann: AnnRef::Node(0),
                    scope: Scope {
                        definition: 0,
                        binders: Vec::new(),
                    },
                    ops: Vec::new(),
                },
                path: vec![4],
                named: true,
            };
            let shared = crate::plan::Shared::new(&program, &annotations);
            for grants in 0..=writes.len() {
                let mut host = Reservations {
                    sizes: Vec::new(),
                    grants,
                };
                let result = super::unsupported(
                    &mut host,
                    &shared.members,
                    &shared.roots,
                    &program,
                    &annotations,
                    &root,
                );
                if grants < writes.len() {
                    assert!(matches!(result, Err(Stop::Refused)));
                    assert_eq!(host.sizes, writes[..=grants]);
                } else {
                    assert_eq!(host.sizes, writes);
                    assert_eq!(result.unwrap(), expected);
                }
            }
        }
    }

    #[test]
    fn ranking_skips_the_body_path_when_the_operand_is_a_number() {
        use super::{AnnRef, Item, Node, Scope, Walked};
        let (mut program, annotations) = crate::plan::tests::base();
        let number = program.definitions[0].members[0].expr;
        let expr = program.exprs.intern(Node::Map(number, number));
        let root = Walked {
            item: Item {
                expr,
                ann: AnnRef::Node(3),
                scope: Scope {
                    definition: 0,
                    binders: Vec::new(),
                },
                ops: Vec::new(),
            },
            path: vec![4],
            named: true,
        };
        let shared = crate::plan::Shared::new(&program, &annotations);
        let writes = [2, 1, 16, 1, 1, 1, 1];
        for grants in 0..=writes.len() {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let mut queue = Vec::new();
            let result = super::children(
                &mut host,
                &shared.members,
                &mut queue,
                &program,
                &annotations,
                &root,
            );
            if grants < writes.len() {
                assert!(matches!(result, Err(Stop::Refused)));
                assert_eq!(host.sizes, writes[..=grants]);
            } else {
                result.unwrap();
                assert_eq!(host.sizes, writes);
            }
            assert_eq!(queue.len(), usize::from(grants >= 2));
            if grants >= 2 {
                assert_eq!(queue[0].path, [4, 0]);
            }
            assert_eq!(root.path, [4]);
        }
    }

    #[test]
    fn ranking_reserves_each_childs_operands_before_its_path_and_slot() {
        use super::{AnnRef, Item, Node, Scope, Walked};
        use crate::ir::syntax::{Elem, Ty};

        let (mut program, annotations) = crate::plan::tests::base();
        program.definitions[0].members[0].ty = Ty::List(Elem::Number);
        let list = program.definitions[0].members[0].expr;
        let expr = program.exprs.intern(Node::Map(list, list));
        let root = Walked {
            item: Item {
                expr,
                ann: AnnRef::Node(3),
                scope: Scope {
                    definition: 0,
                    binders: vec![Ty::Elem(Elem::Number)],
                },
                ops: vec![(7, 3)],
            },
            path: vec![4],
            named: true,
        };
        let shared = crate::plan::Shared::new(&program, &annotations);
        let writes = [1, 1, 2, 1, 16, 1, 1, 1, 1, 1, 2, 2, 2, 2];
        for grants in 0..=writes.len() {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let mut queue = Vec::new();
            let result = super::children(
                &mut host,
                &shared.members,
                &mut queue,
                &program,
                &annotations,
                &root,
            );
            if grants < writes.len() {
                assert!(matches!(result, Err(Stop::Refused)));
                assert_eq!(host.sizes, writes[..=grants]);
            } else {
                result.unwrap();
                assert_eq!(host.sizes, writes);
                assert_eq!(queue[1].item.ops, [(1, 0), (7, 3)]);
                assert_eq!(queue[1].path, [4, 1]);
            }
            assert_eq!(
                queue.len(),
                usize::from(grants >= 4) + usize::from(grants == writes.len())
            );
            if grants >= 4 {
                assert_eq!(queue[0].item.ops, [(7, 3)]);
                assert_eq!(queue[0].path, [4, 0]);
            }
            assert_eq!(root.item.ops, [(7, 3)]);
        }
    }

    #[test]
    fn ranking_a_list_checks_the_body_scope_and_operand_before_the_queue_slot() {
        use super::{AnnRef, Node};
        use crate::ir::syntax::Elem;
        let (mut program, mut annotations) = crate::plan::tests::base();
        let list = program.exprs.intern(Node::List(Vec::new(), Elem::Number));
        let binder = program.exprs.intern(Node::Binder(0));
        let expr = program.exprs.intern(Node::Map(list, binder));
        annotations.nodes[3].parts = vec![2, 1];
        let shared = crate::plan::Shared::new(&program, &annotations);
        let operand = [16, 1, 1, 1, 1];
        let scope = [1];
        let body = [16, 1, 1, 1, 1, 1];
        let children = [1, 1, 2];
        let writes = [operand.as_slice(), &scope, &body, &children].concat();
        for grants in 0..=writes.len() {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let result = super::rank_paths(
                &mut host,
                &shared.members,
                &shared.roots,
                &program,
                &annotations,
                (0, expr, AnnRef::Node(3)),
            );
            if grants < writes.len() {
                assert!(matches!(result, Err(Stop::Refused)));
                assert_eq!(host.sizes, writes[..=grants]);
            } else {
                assert_eq!(host.sizes, writes);
                assert!(result.unwrap().is_empty());
            }
        }
    }

    #[test]
    fn ranking_discovery_stops_before_a_denied_queue_or_failure_slot() {
        use crate::plan::{AnnRef, Shared};
        let (program, mut annotations) = crate::plan::tests::base();
        annotations.nodes[1].rank = 0;
        let shared = Shared::new(&program, &annotations);
        let expr = program.definitions[0].members[1].expr;
        // Check both operands before allocating paths for the rejected sum.
        let writes = [1, 2, 1, 1, 2, 1, 3, 1];
        for grants in 0..=writes.len() {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let result = super::rank_paths(
                &mut host,
                &shared.members,
                &shared.roots,
                &program,
                &annotations,
                (0, expr, AnnRef::Node(3)),
            );
            if grants < writes.len() {
                assert!(matches!(result, Err(Stop::Refused)));
                assert_eq!(host.sizes, writes[..=grants]);
            } else {
                let found = result.unwrap();
                assert_eq!(host.sizes, writes);
                assert_eq!(found.len(), 1);
                assert_eq!(found[0].path, [0]);
                assert!(!found[0].secondary);
            }
        }
    }

    #[test]
    fn ranking_reports_stop_at_the_first_denied_growth() {
        let failures = [
            Found {
                path: vec![1, 0],
                secondary: true,
            },
            Found {
                path: vec![2],
                secondary: false,
            },
        ];
        for grants in 0..=4 {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let result = push_found(Spot::Member(0, 7), &failures, Vec::new(), &mut host);
            assert_eq!(host.sizes, [2, 1, 1, 2][..(grants + 1).min(4)]);
            if grants < 4 {
                assert!(matches!(result, Err(Stop::Refused)));
            } else {
                assert!(matches!(result.unwrap().as_slice(), [
                    Report { spot: Spot::Member(0, 7), rejection: Rejection::Ranking,
                        reason: Reason::Rank(first), secondary: true },
                    Report { spot: Spot::Member(0, 7), rejection: Rejection::Ranking,
                        reason: Reason::Rank(second), secondary: false },
                ] if first == &[1, 0] && second == &[2]));
            }
        }
    }

    #[test]
    fn ranking_row_merge_requests_only_new_paths_and_stops_on_refusal() {
        for grants in 0..=2 {
            let mut host = Reservations {
                sizes: Vec::new(),
                grants,
            };
            let failures =
                [(0, false), (0, true), (1, false), (0, false)].map(|(index, secondary)| Found {
                    path: vec![index],
                    secondary,
                });
            let result = add_found(&mut host, Vec::new(), failures.into());
            if grants < 2 {
                assert!(matches!(result, Err(Stop::Refused)));
                assert_eq!(host.sizes, [1, 2][..=grants]);
            } else {
                let merged = result.unwrap();
                assert_eq!(host.sizes, [1, 2]);
                assert_eq!(merged.len(), 2);
                assert_eq!(merged[0].path, [0]);
                assert!(merged[0].secondary);
                assert_eq!(merged[1].path, [1]);
                assert!(!merged[1].secondary);
            }
        }
    }

    #[test]
    fn ranking_duplicates_keep_the_original_paths_and_merge_secondary_flags() {
        let found = vec![
            Found {
                path: vec![0, 1],
                secondary: false,
            },
            Found {
                path: vec![1],
                secondary: true,
            },
        ];
        let outer = found.as_ptr();
        let first = found[0].path.as_ptr();
        let second = found[1].path.as_ptr();
        let mut host = Reservations {
            sizes: Vec::new(),
            grants: 0,
        };
        let merged = add_found(
            &mut host,
            found,
            vec![
                Found {
                    path: vec![1],
                    secondary: false,
                },
                Found {
                    path: vec![0, 1],
                    secondary: true,
                },
            ],
        )
        .unwrap();
        assert_eq!(host.sizes, Vec::<usize>::new());
        assert_eq!(merged.len(), 2);
        assert_eq!(merged.as_ptr(), outer);
        assert_eq!(merged[0].path.as_ptr(), first);
        assert_eq!(merged[1].path.as_ptr(), second);
        assert_eq!(merged[0].path, [0, 1]);
        assert_eq!(merged[1].path, [1]);
        assert!(merged[0].secondary);
        assert!(merged[1].secondary);
        let last = vec![0];
        let last_ptr = last.as_ptr();
        host.grants = 1;
        let extended = add_found(
            &mut host,
            merged,
            vec![Found {
                path: last,
                secondary: false,
            }],
        )
        .unwrap();
        assert_eq!(extended[2].path.as_ptr(), last_ptr);
        assert_eq!(extended.len(), 3);
        assert_eq!(extended[0].path.as_ptr(), first);
        assert_eq!(extended[1].path.as_ptr(), second);
        assert_eq!(extended[2].path, [0]);
        assert!(!extended[2].secondary);
    }
}
