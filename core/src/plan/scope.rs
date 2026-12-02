//! The scope premises (`Static.lean`, `Reports.lean`): `Program.ScopeOk`, `Program.NameOk`,
//! `Program.Resolves` with `Program.InScope`, `Ann.Fits`, the names of the applications of a
//! definition, and `Program.Acyclic`.

use crate::ir::annotations::Annotations;
use crate::ir::program::{Argument, Factor, Node, Program};
use crate::ir::syntax::Ty;
use crate::plan::measures::{find_member, find_size, member_ty};
use crate::plan::occurrences::{body_op, node_parts, Application, Occurrence};
use crate::plan::ranking::{instance_set, list_element};
use crate::plan::types::clone_ty;
use crate::plan::typing::{least_type, Scope};
use crate::plan::{ann_part, ann_parts_len, AnnRef};

/// The scope that `s` is, with a binder more (`Scope.push`).
pub fn push_scope(s: &Scope, t: Ty) -> Scope {
    let mut binders = Vec::new();
    binders.push(t);
    let mut i = 0;
    while i < s.binders.len() {
        binders.push(clone_ty(&s.binders[i]));
        i += 1;
    }
    Scope {
        definition: s.definition,
        binders,
    }
}

/// A scope equal to `s`.
pub fn copy_scope(s: &Scope) -> Scope {
    let mut binders = Vec::new();
    let mut i = 0;
    while i < s.binders.len() {
        binders.push(clone_ty(&s.binders[i]));
        i += 1;
    }
    Scope {
        definition: s.definition,
        binders,
    }
}

/// `Ann.Fits a e`: the evidence is a tree of the shape of the expression.
pub fn fits(program: &Program, annotations: &Annotations, expr: usize, a: AnnRef) -> bool {
    let mut stack = Vec::new();
    stack.push((expr, a));
    let mut next = 0;
    while next < stack.len() {
        let (e, ae) = stack[next];
        next += 1;
        let parts = node_parts(&program.exprs.nodes[e]);
        if parts.len() != ann_parts_len(annotations, ae) {
            return false;
        }
        let mut i = 0;
        while i < parts.len() {
            stack.push((parts[i], ann_part(annotations, ae, i)));
            i += 1;
        }
    }
    true
}

/// Whether the label of the argument `i` is the label of an earlier argument.
fn label_before(args: &[Argument], i: usize) -> bool {
    let mut j = 0;
    while j < i {
        if args[j].label == args[i].label {
            return true;
        }
        j += 1;
    }
    false
}

/// The arguments of an application bind distinct labels.
pub fn labels_distinct(args: &[Argument]) -> bool {
    let mut i = 0;
    while i < args.len() {
        if label_before(args, i) {
            return false;
        }
        i += 1;
    }
    true
}

/// Every argument binds a member of the definition `f` whose expression is a `given`.
pub fn arguments_given(program: &Program, f: usize, args: &[Argument]) -> bool {
    let mut i = 0;
    while i < args.len() {
        match find_member(&program.definitions[f], args[i].label) {
            Some(k) => {
                if !matches!(
                    program.exprs.nodes[program.definitions[f].members[k].expr],
                    Node::Given(_, _)
                ) {
                    return false;
                }
            }
            None => return false,
        }
        i += 1;
    }
    true
}

/// Every definition of `ss` has a size for the unit `u` of the measure `m`.
fn sizes_exist(program: &Program, ss: &[usize], m: usize, u: usize) -> bool {
    let mut k = 0;
    while k < ss.len() {
        if ss[k] >= program.definitions.len()
            || find_size(&program.definitions[ss[k]], m, u).is_none()
        {
            return false;
        }
        k += 1;
    }
    true
}

/// The factor of a unit names a measure of the program and, when its instance has a least type
/// with definitions `ss` (`inst ss`, or `row d` with `ss = {d}`), a unit that the table of the
/// measure has in every definition of `ss`.
fn factor_ok(program: &Program, scope: &Scope, f: &Factor) -> bool {
    if f.measure >= program.measures.len() {
        return false;
    }
    match instance_set(least_type(program, scope, f.instance)) {
        Some(ss) => sizes_exist(program, &ss, f.measure, f.unit),
        None => true,
    }
}

/// Every factor of a unit is `factor_ok`.
fn factors_ok(program: &Program, scope: &Scope, fs: &[Factor]) -> bool {
    let mut i = 0;
    while i < fs.len() {
        if !factor_ok(program, scope, &fs[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// The member `l` exists in every definition of `s`.
fn project_ok(program: &Program, l: usize, s: &[usize]) -> bool {
    let mut i = 0;
    while i < s.len() {
        if member_ty(program, s[i], l).is_none() {
            return false;
        }
        i += 1;
    }
    true
}

/// `Program.NameOk P Γ e`: the names of one expression resolve in the scope.
pub fn name_ok(program: &Program, scope: &Scope, node: &Node) -> bool {
    match node {
        Node::Given(l, _) => member_ty(program, scope.definition, *l).is_some(),
        Node::Name(l) => member_ty(program, scope.definition, *l).is_some(),
        Node::Binder(j) => *j < scope.binders.len(),
        Node::Project(_, l, s, _) => project_ok(program, *l, s),
        Node::Apply(f, _, args) => {
            *f < program.definitions.len()
                && labels_distinct(args)
                && arguments_given(program, *f, args)
        }
        Node::Unit(fs) => factors_ok(program, scope, fs),
        _ => true,
    }
}

/// `Program.Resolves P ⟨d, []⟩ e`: the names of every occurrence of the expression resolve in its
/// scope. The scopes are those of `Program.InScope`: a part has the scope of its expression, and
/// the body of a list operator that of the operator with a binder of the least element type of the
/// operand (`Typed.LeastElem`; an operand with no least element type has no scope for its body, and
/// what is premised of that body holds vacuously).
pub fn resolves(program: &Program, d: usize, expr: usize) -> bool {
    let mut stack = Vec::new();
    stack.push((
        expr,
        Scope {
            definition: d,
            binders: Vec::new(),
        },
    ));
    let mut next = 0;
    while next < stack.len() {
        let e = stack[next].0;
        let scope = copy_scope(&stack[next].1);
        next += 1;
        let node = &program.exprs.nodes[e];
        if !name_ok(program, &scope, node) {
            return false;
        }
        match body_op(node) {
            Some((l, b)) => {
                if let Some(elem) = list_element(least_type(program, &scope, l)) {
                    stack.push((b, push_scope(&scope, Ty::Elem(elem))));
                }
                stack.push((l, scope));
            }
            None => {
                let parts = node_parts(node);
                let mut i = 0;
                while i < parts.len() {
                    stack.push((parts[i], copy_scope(&scope)));
                    i += 1;
                }
            }
        }
    }
    true
}

/// `Program.Closed P f args`: the application binds every member of `f` whose expression is a
/// `given`.
pub fn closed(program: &Program, f: usize, args: &[Argument]) -> bool {
    let def = &program.definitions[f];
    let mut i = 0;
    while i < def.members.len() {
        if let Node::Given(_, _) = program.exprs.nodes[def.members[i].expr] {
            let mut bound = false;
            let mut j = 0;
            while j < args.len() {
                if args[j].label == def.members[i].label {
                    bound = true;
                }
                j += 1;
            }
            if !bound {
                return false;
            }
        }
        i += 1;
    }
    true
}

/// `Program.ScopeOk P d e a` (`Reports.lean`): the evidence fits, the names resolve, and every
/// application in `occs` (the occurrences of the expression with the evidence) is of a definition
/// of the program and, in the body of a list operator, closed.
pub fn scope_ok(
    program: &Program,
    annotations: &Annotations,
    d: usize,
    expr: usize,
    a: AnnRef,
    occs: &[Occurrence],
) -> bool {
    if !fits(program, annotations, expr, a) || !resolves(program, d, expr) {
        return false;
    }
    let mut i = 0;
    while i < occs.len() {
        if let Node::Apply(f, _, args) = &program.exprs.nodes[occs[i].expr] {
            if *f >= program.definitions.len() {
                return false;
            }
            if occs[i].in_body && !closed(program, *f, args) {
                return false;
            }
        }
        i += 1;
    }
    true
}

/// Whether an earlier name is the name `i`.
fn name_before(names: &[usize], i: usize) -> bool {
    let mut j = 0;
    while j < i {
        if names[j] == names[i] {
            return true;
        }
        j += 1;
    }
    false
}

/// `(D.names A d).Nodup`: the names of the applications among the occurrences of a definition are
/// distinct.
pub fn names_distinct(program: &Program, occs: &[Occurrence]) -> bool {
    let mut names = Vec::new();
    let mut i = 0;
    while i < occs.len() {
        if let Node::Apply(_, n, _) = &program.exprs.nodes[occs[i].expr] {
            names.push(*n);
        }
        i += 1;
    }
    let mut i = 0;
    while i < names.len() {
        if name_before(&names, i) {
            return false;
        }
        i += 1;
    }
    true
}

/// Marks the successors of the definition `x` that are not seen, and pushes them: the marks and
/// the stack after.
fn visit_successors(
    successors: &[Vec<usize>],
    x: usize,
    mut seen: Vec<bool>,
    mut stack: Vec<usize>,
) -> (Vec<bool>, Vec<usize>) {
    let mut k = 0;
    while k < successors[x].len() {
        let y = successors[x][k];
        if !seen[y] {
            seen[y] = true;
            stack.push(y);
        }
        k += 1;
    }
    (seen, stack)
}

/// `Program.Acyclic`: no definition applies itself, directly or through others. A definition that
/// is not in the program applies nothing, so it is on no cycle. The definitions that a definition
/// applies, directly or through others, are marked when they are first reached, so that the stack
/// holds a definition once.
pub fn acyclic(program: &Program, apps: &[Application]) -> bool {
    let n = program.definitions.len();
    let mut successors: Vec<Vec<usize>> = Vec::new();
    let mut d = 0;
    while d < n {
        successors.push(Vec::new());
        d += 1;
    }
    let mut i = 0;
    while i < apps.len() {
        if apps[i].applied < n {
            successors[apps[i].definition].push(apps[i].applied);
        }
        i += 1;
    }
    let mut start = 0;
    while start < n {
        let mut seen: Vec<bool> = Vec::new();
        let mut d = 0;
        while d < n {
            seen.push(false);
            d += 1;
        }
        let (mut seen, mut stack) = visit_successors(&successors, start, seen, Vec::new());
        let mut next = 0;
        while next < stack.len() {
            let x = stack[next];
            next += 1;
            let (seen1, stack1) = visit_successors(&successors, x, seen, stack);
            seen = seen1;
            stack = stack1;
        }
        if seen[start] {
            return false;
        }
        start += 1;
    }
    true
}
