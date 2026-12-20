//! The typing of expressions as `plan` decides it (`Typing.lean`: `Typed`, `Typed.Least`).
//!
//! `Typed` is a relation, because `sub` lets an expression of a smaller type serve where a larger
//! one is needed. It is decided by the least type: a syntax directed inference that gives each
//! form of expression its type from the least types of its parts. The claim, to be proven, is
//! that of principal types:
//!
//! * `least_type` is `Some(T)` exactly when `Typed.Least P Γ e T`, and
//! * `Typed P Γ e T` exactly when the least type `L` is `T`, or is below `T` and `T` is well
//!   formed (`typed_as`).
//!
//! The argument for each form is in `Typer::combine`. A rule that needs a part at one type uses
//! the least type of the part and `Typer::check`; a rule that needs an element type `E` such that
//! an operand is a `list E` uses the least such `E` (`Typer::list_base`), which makes the
//! conditions that depend on `E` as easy as they get (a binder of a smaller type types more).

use crate::ir::program::Program;
use crate::ir::syntax::{same_ty, Elem, Ty};
use crate::plan::occurrences::{body_op, part, part_len};
use crate::plan::types::{clone_elem, clone_ty, elem_wf, ty_sub, ty_wf};

/// A scope (`Scope`): the current definition and the types of the binders in scope, the nearest
/// first.
pub struct Scope {
    pub definition: usize,
    pub binders: Vec<Ty>,
}

/// A scope of the typer: the scope it extends (0 is the scope with no binder) and the type of
/// its nearest binder. A scope is kept once, so that two equal scopes have one id.
struct ScopeNode {
    parent: usize,
    ty: Ty,
}

/// An expression that is being typed: its scope, its operand count, and the least types found for its
/// parts so far.
struct Frame {
    expr: usize,
    scope: usize,
    parts: usize,
    kids: Vec<Ty>,
    failed: bool,
}

/// What the typer does next for an expression: type a part in a scope, or finish.
enum Step {
    Eval(usize, usize),
    Done(Option<Ty>),
}

/// The typer of the expressions of a program in the scopes of one definition. It keeps the least
/// types it has found, by expression and scope. It holds no reference to the program: every
/// method takes it.
pub struct Typer {
    definition: usize,
    scopes: Vec<ScopeNode>,
    memo: Vec<Vec<(usize, Option<Ty>)>>,
}

/// Test the declared type against a known least type without allocating a type inference memo.
pub(super) fn check_type(program: &Program, definition: usize, have: &Ty, want: &Ty) -> bool {
    same_ty(have, want) || (ty_sub(have, want) && ty_wf(program, definition, want))
}

impl Typer {
    pub fn new(program: &Program, definition: usize) -> Typer {
        let mut memo = Vec::with_capacity(program.exprs.nodes.len());
        let mut i = 0;
        while i < program.exprs.nodes.len() {
            memo.push(Vec::new());
            i += 1;
        }
        Typer {
            definition,
            scopes: Vec::new(),
            memo,
        }
    }

    /// The scope with these binders, the nearest first.
    pub fn scope_of(&mut self, binders: &[Ty]) -> usize {
        let mut id = 0;
        let mut i = binders.len();
        while i > 0 {
            i -= 1;
            id = self.push(id, clone_ty(&binders[i]));
        }
        id
    }

    /// The id of a scope that is another with one more binder.
    fn push(&mut self, parent: usize, ty: Ty) -> usize {
        let mut found = 0;
        let mut i = 0;
        while found == 0 && i < self.scopes.len() {
            if self.scopes[i].parent == parent && same_ty(&self.scopes[i].ty, &ty) {
                found = i + 1;
            }
            i += 1;
        }
        if found == 0 {
            self.scopes.push(ScopeNode { parent, ty });
            self.scopes.len()
        } else {
            found
        }
    }

    /// The id of the scope whose nearest binder is `Γ.binders[k]` for the scope `Γ`: 0 when
    /// there is none.
    fn binder_scope(&self, scope: usize, k: usize) -> usize {
        let mut id = scope;
        let mut i = 0;
        while i < k && id != 0 {
            id = self.scopes[id - 1].parent;
            i += 1;
        }
        id
    }

    /// `Γ.binders[k]?`.
    pub(super) fn binder(&self, scope: usize, k: usize) -> Option<Ty> {
        let id = self.binder_scope(scope, k);
        let mut out = None;
        if id != 0 {
            out = Some(clone_ty(&self.scopes[id - 1].ty));
        }
        out
    }

    /// The least type kept for an expression in a scope, which may be none.
    fn recall(&self, expr: usize, scope: usize) -> Option<Option<Ty>> {
        let mut found = None;
        let mut i = 0;
        while found.is_none() && i < self.memo[expr].len() {
            if self.memo[expr][i].0 == scope {
                found = Some(self.memo_ty(expr, i));
            }
            i += 1;
        }
        found
    }

    /// The `i`th least type kept for an expression.
    fn memo_ty(&self, expr: usize, i: usize) -> Option<Ty> {
        let mut out = None;
        if let Some(t) = &self.memo[expr][i].1 {
            out = Some(clone_ty(t));
        }
        out
    }

    fn remember(&mut self, expr: usize, scope: usize, result: &Option<Ty>) {
        let mut kept = None;
        if let Some(t) = result {
            kept = Some(clone_ty(t));
        }
        self.memo[expr].push((scope, kept));
    }

    fn frame(&self, program: &Program, expr: usize, scope: usize) -> Frame {
        Frame {
            expr,
            scope,
            parts: part_len(&program.exprs.nodes[expr]),
            kids: Vec::new(),
            failed: false,
        }
    }

    /// `Ty.WF` in the definition of the scope.
    pub(super) fn wf(&self, program: &Program, t: &Ty) -> bool {
        ty_wf(program, self.definition, t)
    }

    /// `Elem.WF` in the definition of the scope.
    pub(super) fn wf_elem(&self, program: &Program, e: &Elem) -> bool {
        elem_wf(program, self.definition, e)
    }

    /// `Typed P Γ e want` for an expression of the least type `have`: `have` is `want`, or is
    /// below it and `want` is well formed (`Typed.sub`).
    pub(super) fn check(&self, program: &Program, have: &Ty, want: &Ty) -> bool {
        check_type(program, self.definition, have, want)
    }

    /// The least element type `E` such that `Typed P Γ l (list E)` for an operand of the least
    /// type `t`: `E` for a `list E` (the list type itself is typed, whether well formed or not),
    /// and for a table with keys of the definitions `s` the instances of `s`, when `list (inst s)`
    /// is well formed (a type above a type of an expression is typed only when it is well
    /// formed). A table of an empty set of definitions has no least element type: its operand is
    /// typed at `list (inst s')` for every non-empty set of definitions `s'` of the program, and
    /// none of them is the least; none is given.
    pub(super) fn list_base(&self, program: &Program, t: &Ty) -> Option<Elem> {
        let mut out = None;
        match t {
            Ty::List(e) => out = Some(clone_elem(e)),
            Ty::Keyed(s, _) => {
                let e = Elem::Inst(s.to_vec());
                if self.wf_elem(program, &e) {
                    out = Some(e);
                }
            }
            Ty::Elem(_) => {}
        }
        out
    }

    /// The least type of an expression in a scope: `Typed.Least`.
    pub fn least(&mut self, program: &Program, scope: usize, expr: usize) -> Option<Ty> {
        if let Some(r) = self.recall(expr, scope) {
            return r;
        }
        let mut stack = Vec::new();
        stack.push(self.frame(program, expr, scope));
        // the stack is the first `top` frames; one above is stale and is overwritten by a push
        let mut top = 1;
        let mut answer = None;
        while top > 0 {
            let cur = top - 1;
            match self.step(program, &stack[cur]) {
                Step::Eval(e, s) => match self.recall(e, s) {
                    Some(r) => deliver(&mut stack[cur], r),
                    None => {
                        let g = self.frame(program, e, s);
                        if top < stack.len() {
                            stack[top] = g;
                        } else {
                            stack.push(g);
                        }
                        top += 1;
                    }
                },
                Step::Done(r) => {
                    self.remember(stack[cur].expr, stack[cur].scope, &r);
                    top -= 1;
                    if top == 0 {
                        answer = r;
                    } else {
                        deliver(&mut stack[top - 1], r);
                    }
                }
            }
        }
        answer
    }

    /// `Typed P Γ e T`.
    pub fn typed_as(&mut self, program: &Program, scope: usize, expr: usize, ty: &Ty) -> bool {
        match self.least(program, scope, expr) {
            Some(l) => self.check(program, &l, ty),
            None => false,
        }
    }

    /// The next part to type for an expression, or its type when its parts are typed. Every rule
    /// of the Lean needs every part typed, so an expression with a part that has no type has none.
    /// The body of a list operator is typed in the scope with a binder of the element type of the
    /// operand (`Program.InScope.body`).
    fn step(&mut self, program: &Program, f: &Frame) -> Step {
        if f.failed {
            return Step::Done(None);
        }
        let stage = f.kids.len();
        let node = &program.exprs.nodes[f.expr];
        match body_op(node) {
            Some((l, b)) => {
                if stage == 0 {
                    Step::Eval(l, f.scope)
                } else if stage == 1 {
                    match self.list_base(program, &f.kids[0]) {
                        None => Step::Done(None),
                        Some(e0) => {
                            let inner = self.push(f.scope, Ty::Elem(e0));
                            Step::Eval(b, inner)
                        }
                    }
                } else {
                    Step::Done(self.combine(program, f.expr, f.scope, &f.kids))
                }
            }
            None => {
                if stage < f.parts {
                    Step::Eval(part(node, stage), f.scope)
                } else {
                    Step::Done(self.combine(program, f.expr, f.scope, &f.kids))
                }
            }
        }
    }
}

/// The least type of a part is kept in the frame of the expression that needed it, or the frame
/// fails when the part has none.
fn deliver(f: &mut Frame, r: Option<Ty>) {
    match r {
        Some(t) => f.kids.push(t),
        None => f.failed = true,
    }
}

/// The least type of an expression in a scope (`Typed.Least P Γ e T`).
pub fn least_type(program: &Program, scope: &Scope, expr: usize) -> Option<Ty> {
    let mut typer = Typer::new(program, scope.definition);
    let root = typer.scope_of(&scope.binders);
    typer.least(program, root, expr)
}

/// `Typed P Γ e T`: the least type of the expression is `T`, or is below it and `T` is well
/// formed.
pub fn typed_as(program: &Program, scope: &Scope, expr: usize, ty: &Ty) -> bool {
    let mut typer = Typer::new(program, scope.definition);
    let root = typer.scope_of(&scope.binders);
    typer.typed_as(program, root, expr, ty)
}

mod forms;

#[cfg(test)]
pub mod fixtures;

#[cfg(test)]
mod tests;
