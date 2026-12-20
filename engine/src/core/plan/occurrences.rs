//! The parts and the occurrences of an expression (`Evidence.lean`: `Expr.parts`,
//! `Expr.bodyOp?`, `Expr.children`, `Expr.occ`), and the applications of a program
//! (`Program.applications`, `Lengths.lean`).
//!
//! An expression is a node of the table and an occurrence is by position: the evidence has a tree
//! for each occurrence, which a node of the table does not tell apart. The walk is a depth-first
//! walk with a stack, parts in the order of `Expr.parts`, as `Expr.occFuel` lists them.

use crate::eval::context::member_ann_table;
use crate::eval::storage::{append, reserve, Stop, Storage};
use crate::eval::table::KeyTable;
use crate::ir::annotations::Annotations;
use crate::ir::program::{Argument, Branch, Definition, Node, Program};
use crate::plan::{ann_part, ann_parts_len, size_ann, AnnRef};

fn pair_part(a: usize, b: usize, i: usize) -> Option<usize> {
    match i {
        0 => Some(a),
        1 => Some(b),
        _ => None,
    }
}

fn listed_part(ids: &[usize], i: usize) -> Option<usize> {
    if i < ids.len() {
        Some(ids[i])
    } else {
        None
    }
}

/// The default is first, followed by each condition and its value.
fn branch_part(default: usize, branches: &[Branch], i: usize) -> Option<usize> {
    if i == 0 {
        return Some(default);
    }
    let j = (i - 1) / 2;
    if j >= branches.len() {
        None
    } else if i % 2 == 1 {
        Some(branches[j].condition)
    } else {
        Some(branches[j].value)
    }
}

/// The operand at a position in `Expr.parts`, including on unvalidated nodes.
fn part_at(node: &Node, i: usize) -> Option<usize> {
    match node {
        Node::Given(_, fallback) if i == 0 => *fallback,
        Node::Project(e, _, _, _)
        | Node::Lower(e)
        | Node::Upper(e)
        | Node::First(e)
        | Node::Last(e)
        | Node::Unique(e)
        | Node::Index(e)
            if i == 0 =>
        {
            Some(*e)
        }
        Node::Apply(_, _, args) if i < args.len() => Some(args[i].expr),
        Node::Unit(fs) if i < fs.len() => Some(fs[i].instance),
        Node::Prim(_, es)
        | Node::Violate(_, es, _)
        | Node::And(es)
        | Node::Or(es)
        | Node::List(es, _) => listed_part(es, i),
        Node::Range(a, b)
        | Node::Member(a, b)
        | Node::Append(a, b)
        | Node::Map(a, b)
        | Node::Filter(a, b)
        | Node::Sort(a, b, _)
        | Node::Find(a, b)
        | Node::Any(a, b)
        | Node::All(a, b)
        | Node::Sum(a, b, _)
        | Node::Product(a, b)
        | Node::Top(a, b) => pair_part(*a, *b, i),
        Node::Choose(d, bs, _) => branch_part(*d, bs, i),
        Node::Lookup(t, _) if i == 0 => Some(*t),
        Node::Lookup(_, ks) => listed_part(ks, i - 1),
        _ => None,
    }
}

/// Number of immediate operands, including on nodes awaiting validation.
pub fn part_len(node: &Node) -> usize {
    let mut count = 0;
    while part_at(node, count).is_some() {
        count += 1;
    }
    count
}

/// Operand at a checked position in the expression.
pub fn part(node: &Node, i: usize) -> usize {
    match part_at(node, i) {
        Some(id) => id,
        None => panic!("BUG: operand index outside expression"),
    }
}

/// `Expr.parts`: the ids of the immediate parts of an expression, in order.
pub fn node_parts(node: &Node) -> Vec<usize> {
    let mut parts = Vec::new();
    while let Some(part) = part_at(node, parts.len()) {
        parts.push(part);
    }
    parts
}

/// `Expr.bodyOp?`: the operand and the body of a list operator with a body.
pub fn body_op(node: &Node) -> Option<(usize, usize)> {
    match node {
        Node::Map(l, b) => Some((*l, *b)),
        Node::Filter(l, b) => Some((*l, *b)),
        Node::Sort(l, b, _) => Some((*l, *b)),
        Node::Find(l, b) => Some((*l, *b)),
        Node::Any(l, b) => Some((*l, *b)),
        Node::All(l, b) => Some((*l, *b)),
        Node::Sum(l, b, _) => Some((*l, *b)),
        Node::Product(l, b) => Some((*l, *b)),
        _ => None,
    }
}

/// An occurrence (`Expr × Bool × Ann`): the expression, whether it is in the body of a list
/// operator, and its evidence.
#[derive(Clone, Copy)]
pub struct Occurrence {
    pub expr: usize,
    pub in_body: bool,
    pub ann: AnnRef,
}

/// The caller visits positions in the annotation. Only operands with
/// corresponding evidence are children. A body operator has two operands.
fn child_at(
    node: &Node,
    annotations: &Annotations,
    o: Occurrence,
    count: usize,
    i: usize,
) -> Option<Occurrence> {
    if let Some(expr) = part_at(node, i) {
        return Some(Occurrence {
            expr,
            in_body: o.in_body || (i == 1 && count == 2 && body_op(node).is_some()),
            ann: ann_part(annotations, o.ann, i),
        });
    }
    None
}

/// The children in expression order, paired with their evidence.
pub fn children(program: &Program, annotations: &Annotations, o: Occurrence) -> Vec<Occurrence> {
    let node = &program.exprs.nodes[o.expr];
    let count = ann_parts_len(annotations, o.ann);
    let mut out = Vec::new();
    let mut i = 0;
    while i < count {
        if let Some(child) = child_at(node, annotations, o, count, i) {
            out.push(child);
        }
        i += 1;
    }
    out
}

/// `Expr.occ`: every occurrence of an expression and of its parts, in the order of `Expr.occFuel`
/// (the occurrence, then those of its parts in order), with `frames` the frames of the scope of
/// the expression.
pub fn occurrences(
    program: &Program,
    annotations: &Annotations,
    expr: usize,
    ann: AnnRef,
) -> Vec<Occurrence> {
    let mut out = Vec::new();
    match walk(program, annotations, expr, ann, &mut out, &mut Direct) {
        Ok(()) => out,
        Err(_) => panic!("BUG: direct occurrence writes cannot refuse storage"),
    }
}

fn push_children<M: RootBuffer>(
    node: &Node,
    annotations: &Annotations,
    o: Occurrence,
    stack: &mut Vec<Occurrence>,
    mut top: usize,
    host: &mut M,
) -> Result<usize, Stop> {
    let count = ann_parts_len(annotations, o.ann);
    let mut i = count;
    while i > 0 {
        i -= 1;
        if let Some(child) = child_at(node, annotations, o, count, i) {
            if top < stack.len() {
                stack[top] = child;
            } else {
                host.write(stack, child)?;
            }
            top += 1;
        }
    }
    Ok(top)
}

fn walk<M: RootBuffer>(
    program: &Program,
    annotations: &Annotations,
    expr: usize,
    ann: AnnRef,
    out: &mut Vec<Occurrence>,
    host: &mut M,
) -> Result<(), Stop> {
    let mut stack = Vec::new();
    host.write(
        &mut stack,
        Occurrence {
            expr,
            in_body: false,
            ann,
        },
    )?;
    walk_stack(program, annotations, out, host, stack)
}

fn walk_stack<M: RootBuffer>(
    program: &Program,
    annotations: &Annotations,
    out: &mut Vec<Occurrence>,
    host: &mut M,
    mut stack: Vec<Occurrence>,
) -> Result<(), Stop> {
    // the stack is the first `top` items; an item above is stale and is overwritten by a push
    let mut top = 1;
    while top > 0 {
        top -= 1;
        let o = stack[top];
        host.write(out, o)?;
        let node = &program.exprs.nodes[o.expr];
        top = push_children(node, annotations, o, &mut stack, top, host)?;
    }
    Ok(())
}

/// A root expression of a definition with its evidence, and the member it is the expression of
/// (none for the size of a unit) (`Definition.rootsOf`).
#[derive(Clone, Copy)]
pub struct Root {
    pub label: Option<usize>,
    pub expr: usize,
    pub ann: AnnRef,
}

/// The roots that the sizes of the rows of one table of a definition are.
fn table_roots(
    program: &Program,
    annotations: &Annotations,
    d: usize,
    t: usize,
    out: &mut Vec<Root>,
) {
    let measure = program.definitions[d].tables[t].measure;
    let mut r = 0;
    while r < program.definitions[d].tables[t].rows.len() {
        let name = program.definitions[d].tables[t].rows[r].name;
        out.push(Root {
            label: None,
            expr: program.definitions[d].tables[t].rows[r].size,
            ann: size_ann(annotations, d, measure, name),
        });
        r += 1;
    }
}

/// The same first annotation and default as `member_ann`, for a walk over
/// all members. The table stores positions, even for sparse labels.
pub(super) fn root_annotation(
    annotations: &Annotations,
    index: &KeyTable,
    d: usize,
    label: usize,
) -> AnnRef {
    match index.get((d, label, 0)) {
        Some(i) => AnnRef::Node(annotations.members[i].root),
        None => AnnRef::Default,
    }
}

/// `Definition.rootsOf`: the expression of each member, then the size of each unit of each table.
pub fn roots_of(program: &Program, annotations: &Annotations, d: usize) -> Vec<Root> {
    indexed_roots(
        program,
        annotations,
        d,
        &member_ann_table(annotations),
        Vec::new(),
    )
}

fn indexed_roots(
    program: &Program,
    annotations: &Annotations,
    d: usize,
    index: &KeyTable,
    mut out: Vec<Root>,
) -> Vec<Root> {
    let mut i = 0;
    while i < program.definitions[d].members.len() {
        let label = program.definitions[d].members[i].label;
        out.push(Root {
            label: Some(label),
            expr: program.definitions[d].members[i].expr,
            ann: root_annotation(annotations, index, d, label),
        });
        i += 1;
    }
    let mut t = 0;
    while t < program.definitions[d].tables.len() {
        table_roots(program, annotations, d, t, &mut out);
        t += 1;
    }
    out
}

/// `Definition.occs`: every occurrence in a definition with the number of frames `frames`.
pub fn definition_occurrences(
    program: &Program,
    annotations: &Annotations,
    d: usize,
) -> Vec<Occurrence> {
    let index = member_ann_table(annotations);
    match indexed_occurrences(program, annotations, d, &index, Vec::new(), &mut Direct) {
        Ok(out) => out,
        Err(_) => panic!("BUG: direct occurrence writes cannot refuse storage"),
    }
}

fn indexed_occurrences<M: RootBuffer>(
    program: &Program,
    annotations: &Annotations,
    d: usize,
    index: &KeyTable,
    storage: Vec<Root>,
    host: &mut M,
) -> Result<Vec<Occurrence>, Stop> {
    let roots = indexed_roots(program, annotations, d, index, storage);
    let mut out = Vec::new();
    let mut i = 0;
    while i < roots.len() {
        walk(
            program,
            annotations,
            roots[i].expr,
            roots[i].ann,
            &mut out,
            host,
        )?;
        i += 1;
    }
    Ok(out)
}

/// The walk starts each definition with an empty root vector. A checked host
/// must grant all member and unit-row slots before the walk writes to it.
pub(super) trait RootBuffer {
    fn write(&mut self, out: &mut Vec<Occurrence>, value: Occurrence) -> Result<(), Stop>;
    fn roots(&mut self, definition: &Definition) -> Result<Vec<Root>, Stop>;
}

pub(super) struct Direct;

impl RootBuffer for Direct {
    fn write(&mut self, out: &mut Vec<Occurrence>, value: Occurrence) -> Result<(), Stop> {
        out.push(value);
        Ok(())
    }

    fn roots(&mut self, _: &Definition) -> Result<Vec<Root>, Stop> {
        Ok(Vec::new())
    }
}

impl<M: Storage> RootBuffer for M {
    fn write(&mut self, out: &mut Vec<Occurrence>, value: Occurrence) -> Result<(), Stop> {
        append(self, out, value)?;
        Ok(())
    }

    fn roots(&mut self, definition: &Definition) -> Result<Vec<Root>, Stop> {
        let n = super::room::count_rows(definition.members.len(), &definition.tables)?;
        let mut roots = Vec::new();
        reserve(self, &mut roots, n)?;
        Ok(roots)
    }
}

pub(super) fn collect<M: RootBuffer>(
    program: &Program,
    annotations: &Annotations,
    index: &KeyTable,
    mut occs: Vec<Vec<Occurrence>>,
    host: &mut M,
) -> Result<Vec<Vec<Occurrence>>, Stop> {
    let mut d = 0;
    while d < program.definitions.len() {
        let storage = host.roots(&program.definitions[d])?;
        occs.push(indexed_occurrences(
            program,
            annotations,
            d,
            index,
            storage,
            host,
        )?);
        d += 1;
    }
    Ok(occs)
}

pub(super) fn all_occurrences(
    program: &Program,
    annotations: &Annotations,
) -> Vec<Vec<Occurrence>> {
    let index = member_ann_table(annotations);
    match collect(program, annotations, &index, Vec::new(), &mut Direct) {
        Ok(occs) => occs,
        Err(_) => panic!("BUG: direct root buffers cannot refuse storage"),
    }
}

/// An application in the expressions of a program (an element of `Program.applications`): the
/// definition it occurs in, the definition applied, its node (the name and the arguments are
/// those of the node), whether it is in the body of a list operator, and its evidence.
#[derive(Clone, Copy)]
pub struct Application {
    pub definition: usize,
    pub applied: usize,
    pub expr: usize,
    pub in_body: bool,
    pub ann: AnnRef,
}

/// The definition that an expression applies, if it is an application.
fn applied_definition(program: &Program, e: usize) -> Option<usize> {
    let mut out = None;
    if let Node::Apply(f, _, _) = &program.exprs.nodes[e] {
        out = Some(*f);
    }
    out
}

/// `Program.applications`: for each definition in order, the applications among its occurrences
/// with no frames.
pub fn applications(program: &Program, annotations: &Annotations) -> Vec<Application> {
    applications_of(program, &all_occurrences(program, annotations), Vec::new())
}

/// Count only the application entries needed by the shared facts.
pub(super) fn application_count(program: &Program, occs: &[Vec<Occurrence>]) -> usize {
    let mut count = 0;
    let mut d = 0;
    while d < program.definitions.len() {
        let occ = &occs[d];
        let mut i = 0;
        while i < occ.len() {
            if applied_definition(program, occ[i].expr).is_some() {
                count += 1;
            }
            i += 1;
        }
        d += 1;
    }
    count
}

pub(super) fn applications_of(
    program: &Program,
    occs: &[Vec<Occurrence>],
    mut out: Vec<Application>,
) -> Vec<Application> {
    let mut d = 0;
    while d < program.definitions.len() {
        let occ = &occs[d];
        let mut i = 0;
        while i < occ.len() {
            if let Some(f) = applied_definition(program, occ[i].expr) {
                out.push(Application {
                    definition: d,
                    applied: f,
                    expr: occ[i].expr,
                    in_body: occ[i].in_body,
                    ann: occ[i].ann,
                });
            }
            i += 1;
        }
        d += 1;
    }
    out
}

/// The labels of the arguments of an application.
pub(super) fn labels_of_arguments(args: &[Argument], mut out: Vec<usize>) -> Vec<usize> {
    let mut i = 0;
    while i < args.len() {
        out.push(args[i].label);
        i += 1;
    }
    out
}

/// The labels of the members that an application binds.
pub fn argument_labels(program: &Program, application: &Application) -> Vec<usize> {
    labels_of_arguments(arguments_of(program, application), Vec::new())
}

pub(super) fn arguments_of<'a>(program: &'a Program, application: &Application) -> &'a [Argument] {
    match &program.exprs.nodes[application.expr] {
        Node::Apply(_, _, args) => args,
        _ => panic!("BUG: an application is not an application node"),
    }
}

#[cfg(test)]
mod tests;
