//! The parts and the occurrences of an expression (`Evidence.lean`: `Expr.parts`,
//! `Expr.bodyOp?`, `Expr.children`, `Expr.occ`), and the applications of a program
//! (`Program.applications`, `Lengths.lean`).
//!
//! An expression is a node of the table and an occurrence is by position: the evidence has a tree
//! for each occurrence, which a node of the table does not tell apart. The walk is a depth-first
//! walk with a stack, parts in the order of `Expr.parts`, as `Expr.occFuel` lists them.

use crate::eval::context::member_ann_table;
use crate::eval::table::KeyTable;
use crate::ir::annotations::Annotations;
use crate::ir::program::{Argument, Branch, Factor, Node, Program};
use crate::plan::bound::sat_add;
use crate::plan::{ann_part, ann_parts_len, ann_total, size_ann, AnnRef};

/// The list of one id.
fn one(a: usize) -> Vec<usize> {
    let mut out = Vec::new();
    out.extend_from_slice(&[a]);
    out
}

/// The list of two ids.
fn two(a: usize, b: usize) -> Vec<usize> {
    let mut out = Vec::new();
    out.extend_from_slice(&[a, b]);
    out
}

/// The expressions of the arguments of an application.
fn argument_parts(args: &[Argument]) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < args.len() {
        out.push(args[i].expr);
        i += 1;
    }
    out
}

/// The instance expressions of the factors of a unit.
fn factor_parts(fs: &[Factor]) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < fs.len() {
        out.push(fs[i].instance);
        i += 1;
    }
    out
}

/// The default and then the condition and the value of each branch of a `choose`.
fn choose_parts(d: usize, bs: &[Branch]) -> Vec<usize> {
    let mut out = one(d);
    let mut i = 0;
    while i < bs.len() {
        out.push(bs[i].condition);
        out.push(bs[i].value);
        i += 1;
    }
    out
}

/// The table and then the keys of a lookup.
fn lookup_parts(t: usize, ks: &[usize]) -> Vec<usize> {
    let mut out = one(t);
    let mut i = 0;
    while i < ks.len() {
        out.push(ks[i]);
        i += 1;
    }
    out
}

/// `Expr.parts`: the ids of the immediate parts of an expression, in order.
pub fn node_parts(node: &Node) -> Vec<usize> {
    match node {
        Node::Given(_, Some(f)) => one(*f),
        Node::Given(_, None) => Vec::new(),
        Node::Project(e, _, _, _) => one(*e),
        Node::Apply(_, _, args) => argument_parts(args),
        Node::Unit(fs) => factor_parts(fs),
        Node::Prim(_, es) => es.to_vec(),
        Node::Violate(_, es, _) => es.to_vec(),
        Node::Range(a, b) => two(*a, *b),
        Node::Lower(e) => one(*e),
        Node::Upper(e) => one(*e),
        Node::Member(x, r) => two(*x, *r),
        Node::And(es) => es.to_vec(),
        Node::Or(es) => es.to_vec(),
        Node::Choose(d, bs, _) => choose_parts(*d, bs),
        Node::List(es, _) => es.to_vec(),
        Node::Append(a, b) => two(*a, *b),
        Node::Map(l, b) => two(*l, *b),
        Node::Filter(l, c) => two(*l, *c),
        Node::Sort(l, k, _) => two(*l, *k),
        Node::Find(l, c) => two(*l, *c),
        Node::Any(l, c) => two(*l, *c),
        Node::All(l, c) => two(*l, *c),
        Node::Sum(l, b, _) => two(*l, *b),
        Node::Product(l, b) => two(*l, *b),
        Node::Top(l, c) => two(*l, *c),
        Node::First(l) => one(*l),
        Node::Last(l) => one(*l),
        Node::Unique(l) => one(*l),
        Node::Index(l) => one(*l),
        Node::Lookup(t, ks) => lookup_parts(*t, ks),
        _ => Vec::new(),
    }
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

/// An occurrence (`Expr × Nat × Bool × Ann`): the expression, the number of frames of its scope
/// (a count, saturated at `CAP`), whether it is in the body of a list operator, and its evidence.
#[derive(Clone, Copy)]
pub struct Occurrence {
    pub expr: usize,
    pub frames: u128,
    pub in_body: bool,
    pub ann: AnnRef,
}

/// `Expr.children`: the parts of an occurrence with their evidence, the frames and whether they
/// are in the body of a list operator. A body has as many frames as the operand has elements in
/// all the frames of the scope together, its total, and one more for each frame of the scope. A
/// part that the evidence has no tree for is not one (the `zip` of the Lean stops at the shorter
/// list).
pub fn children(program: &Program, annotations: &Annotations, o: Occurrence) -> Vec<Occurrence> {
    let parts = node_parts(&program.exprs.nodes[o.expr]);
    let is_body = body_op(&program.exprs.nodes[o.expr]).is_some();
    let count = ann_parts_len(annotations, o.ann);
    let mut out = Vec::new();
    if is_body && parts.len() == 2 && count == 2 {
        let al = ann_part(annotations, o.ann, 0);
        let ab = ann_part(annotations, o.ann, 1);
        out.push(Occurrence {
            expr: parts[0],
            frames: o.frames,
            in_body: o.in_body,
            ann: al,
        });
        out.push(Occurrence {
            expr: parts[1],
            frames: sat_add(ann_total(annotations, al) as u128, o.frames),
            in_body: true,
            ann: ab,
        });
    } else {
        let mut i = 0;
        while i < parts.len() && i < count {
            out.push(Occurrence {
                expr: parts[i],
                frames: o.frames,
                in_body: o.in_body,
                ann: ann_part(annotations, o.ann, i),
            });
            i += 1;
        }
    }
    out
}

/// `Expr.occ`: every occurrence of an expression and of its parts, in the order of `Expr.occFuel`
/// (the occurrence, then those of its parts in order), with `frames` the frames of the scope of
/// the expression.
pub fn occurrences(
    program: &Program,
    annotations: &Annotations,
    frames: u128,
    expr: usize,
    ann: AnnRef,
) -> Vec<Occurrence> {
    let mut out = Vec::new();
    let mut stack = Vec::new();
    stack.push(Occurrence {
        expr,
        frames,
        in_body: false,
        ann,
    });
    // the stack is the first `top` items; an item above is stale and is overwritten by a push
    let mut top = 1;
    while top > 0 {
        top -= 1;
        let o = stack[top];
        out.push(o);
        let kids = children(program, annotations, o);
        let mut i = kids.len();
        while i > 0 {
            i -= 1;
            if top < stack.len() {
                stack[top] = kids[i];
            } else {
                stack.push(kids[i]);
            }
            top += 1;
        }
    }
    out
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
    let index = member_ann_table(annotations);
    let mut out = Vec::new();
    let mut i = 0;
    while i < program.definitions[d].members.len() {
        let label = program.definitions[d].members[i].label;
        out.push(Root {
            label: Some(label),
            expr: program.definitions[d].members[i].expr,
            ann: root_annotation(annotations, &index, d, label),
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
    frames: u128,
) -> Vec<Occurrence> {
    let roots = roots_of(program, annotations, d);
    let mut out = Vec::new();
    let mut i = 0;
    while i < roots.len() {
        let occ = occurrences(program, annotations, frames, roots[i].expr, roots[i].ann);
        let mut k = 0;
        while k < occ.len() {
            out.push(occ[k]);
            k += 1;
        }
        i += 1;
    }
    out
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
    let mut out = Vec::new();
    let mut d = 0;
    while d < program.definitions.len() {
        let occ = definition_occurrences(program, annotations, d, 0);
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
fn labels_of_arguments(args: &[Argument]) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < args.len() {
        out.push(args[i].label);
        i += 1;
    }
    out
}

/// The labels of the members that an application binds.
pub fn argument_labels(program: &Program, application: &Application) -> Vec<usize> {
    match &program.exprs.nodes[application.expr] {
        Node::Apply(_, _, args) => labels_of_arguments(args),
        _ => panic!("BUG: an application is not an application node"),
    }
}

#[cfg(test)]
mod tests;
