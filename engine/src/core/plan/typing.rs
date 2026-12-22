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
//! The argument for each form is in `Typer::try_combine`. A rule that needs a part at one type uses
//! the least type of the part and `Typer::check`; a rule that needs an element type `E` such that
//! an operand is a `list E` uses the least such `E` (`Typer::list_base`), which makes the
//! conditions that depend on `E` as easy as they get (a binder of a smaller type types more).

use crate::eval::storage::{append, reserve_index, Stop, Storage};
use crate::eval::table::KeyTable;
use crate::ir::program::Program;
use crate::ir::syntax::{same_ty, Elem, KeyPart, Ty};
use crate::plan::measures::WideDim;
use crate::plan::occurrences::{body_op, part, part_len, Direct};
use crate::plan::premises::TableBuffer;
use crate::plan::reports::MeasureBuffer;
use crate::plan::types::{
    copied, copy_slice, elem_wf, try_cloned_ty, try_elem, try_ty, ty_sub, ty_wf,
};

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

/// Only expressions visited in this definition need a row of scope results.
struct TypeMemo {
    index: KeyTable,
    rows: Vec<TypeRow>,
}

type TypeRow = Vec<(usize, Option<Ty>)>;

pub(crate) trait Slot<T> {
    fn store(&mut self, row: &mut Vec<T>, entry: T) -> Result<(), Stop>;
}

impl<T> Slot<T> for Direct {
    fn store(&mut self, row: &mut Vec<T>, entry: T) -> Result<(), Stop> {
        row.push(entry);
        Ok(())
    }
}

impl<T, M: Storage> Slot<T> for M {
    fn store(&mut self, row: &mut Vec<T>, entry: T) -> Result<(), Stop> {
        append(self, row, entry)?;
        Ok(())
    }
}

trait InferenceBuffer: MeasureBuffer + TableBuffer<WideDim> {
    fn start(&mut self) -> Result<KeyTable, Stop>;
    fn publish(&mut self, memo: &mut TypeMemo, expr: usize, row: TypeRow) -> Result<(), Stop>;
}

impl InferenceBuffer for Direct {
    fn start(&mut self) -> Result<KeyTable, Stop> {
        Ok(KeyTable::new())
    }

    fn publish(&mut self, memo: &mut TypeMemo, expr: usize, row: TypeRow) -> Result<(), Stop> {
        memo.index.insert((expr, 0, 0), memo.rows.len());
        memo.rows.push(row);
        Ok(())
    }
}

impl<M: Storage> InferenceBuffer for M {
    fn start(&mut self) -> Result<KeyTable, Stop> {
        KeyTable::try_new(self)
    }

    fn publish(&mut self, memo: &mut TypeMemo, expr: usize, row: TypeRow) -> Result<(), Stop> {
        let slot = memo.rows.len();
        reserve_index(self, &mut memo.rows, slot)?;
        memo.index.try_insert((expr, 0, 0), slot, self)?;
        memo.rows.push(row);
        Ok(())
    }
}

impl TypeMemo {
    fn try_record<M: InferenceBuffer + Slot<(usize, Option<Ty>)>>(
        &mut self,
        expr: usize,
        entry: (usize, Option<Ty>),
        host: &mut M,
    ) -> Result<(), Stop> {
        if let Some(slot) = self.index.get((expr, 0, 0)) {
            return host.store(&mut self.rows[slot], entry);
        }
        let mut row = Vec::new();
        host.store(&mut row, entry)?;
        host.publish(self, expr, row)
    }
}

/// The typer of the expressions of a program in the scopes of one definition. It keeps the least
/// types it has found, by expression and scope. It holds no reference to the program: every
/// method takes it.
pub struct Typer {
    definition: usize,
    scopes: Vec<ScopeNode>,
    memo: TypeMemo,
}

/// Test the declared type against a known least type without allocating a type inference memo.
pub(super) fn check_type(program: &Program, definition: usize, have: &Ty, want: &Ty) -> bool {
    same_ty(have, want) || (ty_sub(have, want) && ty_wf(program, definition, want))
}

impl Typer {
    pub fn new(definition: usize) -> Typer {
        copied(Self::try_new(definition, &mut Direct))
    }

    fn try_new<M: InferenceBuffer>(definition: usize, host: &mut M) -> Result<Typer, Stop> {
        let index = host.start()?;
        Ok(Typer {
            definition,
            scopes: Vec::new(),
            memo: TypeMemo {
                index,
                rows: Vec::new(),
            },
        })
    }

    /// The scope with these binders, the nearest first.
    pub fn scope_of(&mut self, binders: &[Ty]) -> usize {
        copied(self.try_scope_of(binders, &mut Direct))
    }

    fn try_scope_of<
        M: Slot<ScopeNode> + TableBuffer<usize> + TableBuffer<(usize, i64)> + TableBuffer<KeyPart>,
    >(
        &mut self,
        binders: &[Ty],
        host: &mut M,
    ) -> Result<usize, Stop> {
        let mut id = 0;
        let mut i = binders.len();
        while i > 0 {
            i -= 1;
            id = self.try_bind(id, &binders[i], host)?;
        }
        Ok(id)
    }

    fn try_bind<
        M: Slot<ScopeNode> + TableBuffer<usize> + TableBuffer<(usize, i64)> + TableBuffer<KeyPart>,
    >(
        &mut self,
        parent: usize,
        ty: &Ty,
        host: &mut M,
    ) -> Result<usize, Stop> {
        let owned = try_ty(ty, host)?;
        self.try_push(parent, owned, host)
    }

    /// The id of a scope that is another with one more binder.
    fn try_push<M: Slot<ScopeNode>>(
        &mut self,
        parent: usize,
        ty: Ty,
        host: &mut M,
    ) -> Result<usize, Stop> {
        let mut found = 0;
        let mut i = 0;
        while found == 0 && i < self.scopes.len() {
            if self.scopes[i].parent == parent && same_ty(&self.scopes[i].ty, &ty) {
                found = i + 1;
            }
            i += 1;
        }
        if found == 0 {
            host.store(&mut self.scopes, ScopeNode { parent, ty })?;
            Ok(self.scopes.len())
        } else {
            Ok(found)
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
    pub(super) fn binder(&self, scope: usize, k: usize) -> Option<&Ty> {
        let id = self.binder_scope(scope, k);
        let mut out = None;
        if id != 0 {
            out = Some(&self.scopes[id - 1].ty);
        }
        out
    }

    /// The least type kept for an expression in a scope, which may be none.
    fn recorded(&self, expr: usize, scope: usize) -> Option<&Option<Ty>> {
        let mut found = None;
        if let Some(slot) = self.memo.index.get((expr, 0, 0)) {
            let mut i = 0;
            while found.is_none() && i < self.memo.rows[slot].len() {
                if self.memo.rows[slot][i].0 == scope {
                    found = Some(&self.memo.rows[slot][i].1);
                }
                i += 1;
            }
        }
        found
    }

    fn try_recall<M: TableBuffer<usize> + TableBuffer<(usize, i64)> + TableBuffer<KeyPart>>(
        &self,
        expr: usize,
        scope: usize,
        host: &mut M,
    ) -> Result<Option<Option<Ty>>, Stop> {
        match self.recorded(expr, scope) {
            None => Ok(None),
            Some(result) => Ok(Some(try_cloned_ty(result, host)?)),
        }
    }

    fn try_remember<
        M: InferenceBuffer
            + Slot<(usize, Option<Ty>)>
            + TableBuffer<usize>
            + TableBuffer<(usize, i64)>
            + TableBuffer<KeyPart>,
    >(
        &mut self,
        expr: usize,
        scope: usize,
        result: &Option<Ty>,
        host: &mut M,
    ) -> Result<(), Stop> {
        let kept = try_cloned_ty(result, host)?;
        self.memo.try_record(expr, (scope, kept), host)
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
    fn try_list_base<M: TableBuffer<usize> + TableBuffer<(usize, i64)>>(
        &self,
        program: &Program,
        t: &Ty,
        host: &mut M,
    ) -> Result<Option<Elem>, Stop> {
        let mut out = None;
        match t {
            Ty::List(e) => out = Some(try_elem(e, host)?),
            Ty::Keyed(s, _) => {
                let e = Elem::Inst(copy_slice(s, host)?);
                if self.wf_elem(program, &e) {
                    out = Some(e);
                }
            }
            Ty::Elem(_) => {}
        }
        Ok(out)
    }

    /// The least type of an expression in a scope: `Typed.Least`.
    pub fn least(
        &mut self,
        index: Option<&KeyTable>,
        program: &Program,
        scope: usize,
        expr: usize,
    ) -> Option<Ty> {
        copied(self.try_least(index, program, scope, expr, &mut Direct))
    }

    fn try_least<
        M: InferenceBuffer
            + Slot<ScopeNode>
            + Slot<Ty>
            + Slot<Frame>
            + Slot<(usize, Option<Ty>)>
            + TableBuffer<usize>
            + TableBuffer<(usize, i64)>
            + TableBuffer<KeyPart>,
    >(
        &mut self,
        index: Option<&KeyTable>,
        program: &Program,
        scope: usize,
        expr: usize,
        host: &mut M,
    ) -> Result<Option<Ty>, Stop> {
        if let Some(r) = self.try_recall(expr, scope, host)? {
            return Ok(r);
        }
        let mut stack = Vec::new();
        try_enter(&mut stack, 0, self.frame(program, expr, scope), host)?;
        let mut top = 1;
        let mut answer = Ok(None);
        while top > 0 {
            match self.try_turn(index, program, &mut stack, top, host) {
                Ok((next, result)) => {
                    top = next;
                    answer = Ok(result);
                }
                Err(reason) => {
                    top = 0;
                    answer = Err(reason);
                }
            }
        }
        answer
    }

    /// The first `top` frames are active. Only finishing the root produces an answer.
    fn try_turn<
        M: InferenceBuffer
            + Slot<ScopeNode>
            + Slot<Ty>
            + Slot<Frame>
            + Slot<(usize, Option<Ty>)>
            + TableBuffer<usize>
            + TableBuffer<(usize, i64)>
            + TableBuffer<KeyPart>,
    >(
        &mut self,
        index: Option<&KeyTable>,
        program: &Program,
        stack: &mut Vec<Frame>,
        top: usize,
        host: &mut M,
    ) -> Result<(usize, Option<Ty>), Stop> {
        let cur = top - 1;
        match self.try_step(index, program, &stack[cur], host)? {
            Step::Eval(e, s) => match self.try_recall(e, s, host)? {
                Some(r) => {
                    try_deliver(&mut stack[cur], r, host)?;
                    Ok((top, None))
                }
                None => {
                    let child = self.frame(program, e, s);
                    try_enter(stack, top, child, host)?;
                    Ok((top + 1, None))
                }
            },
            Step::Done(r) => {
                self.try_remember(stack[cur].expr, stack[cur].scope, &r, host)?;
                if cur == 0 {
                    Ok((0, r))
                } else {
                    try_deliver(&mut stack[cur - 1], r, host)?;
                    Ok((cur, None))
                }
            }
        }
    }

    /// The next part to type for an expression, or its type when its parts are typed. Every rule
    /// of the Lean needs every part typed, so an expression with a part that has no type has none.
    /// The body of a list operator is typed in the scope with a binder of the element type of the
    /// operand (`Program.InScope.body`).
    fn try_step<
        M: InferenceBuffer
            + Slot<ScopeNode>
            + TableBuffer<usize>
            + TableBuffer<(usize, i64)>
            + TableBuffer<KeyPart>,
    >(
        &mut self,
        index: Option<&KeyTable>,
        program: &Program,
        f: &Frame,
        host: &mut M,
    ) -> Result<Step, Stop> {
        if f.failed {
            return Ok(Step::Done(None));
        }
        let stage = f.kids.len();
        let node = &program.exprs.nodes[f.expr];
        Ok(match body_op(node) {
            Some((l, b)) => {
                if stage == 0 {
                    Step::Eval(l, f.scope)
                } else if stage == 1 {
                    match self.try_list_base(program, &f.kids[0], host)? {
                        None => Step::Done(None),
                        Some(e0) => {
                            let inner = self.try_push(f.scope, Ty::Elem(e0), host)?;
                            Step::Eval(b, inner)
                        }
                    }
                } else {
                    Step::Done(self.try_combine(index, program, f.expr, f.scope, &f.kids, host)?)
                }
            }
            None => {
                if stage < f.parts {
                    Step::Eval(part(node, stage), f.scope)
                } else {
                    Step::Done(self.try_combine(index, program, f.expr, f.scope, &f.kids, host)?)
                }
            }
        })
    }
}

/// A completed child leaves an inactive frame available for its next sibling.
fn try_enter<M: Slot<Frame>>(
    stack: &mut Vec<Frame>,
    top: usize,
    frame: Frame,
    host: &mut M,
) -> Result<(), Stop> {
    if top < stack.len() {
        stack[top] = frame;
        Ok(())
    } else {
        host.store(stack, frame)
    }
}

/// The least type of a part is kept in the frame of the expression that needed it, or the frame
/// fails when the part has none.
fn try_deliver<M: Slot<Ty>>(f: &mut Frame, r: Option<Ty>, host: &mut M) -> Result<(), Stop> {
    match r {
        Some(t) => host.store(&mut f.kids, t),
        None => {
            f.failed = true;
            Ok(())
        }
    }
}

/// The least type of an expression in a scope (`Typed.Least P Γ e T`).
pub fn least_type(program: &Program, scope: &Scope, expr: usize) -> Option<Ty> {
    least_with(None, program, scope, expr)
}

pub(super) fn least_with(
    index: Option<&KeyTable>,
    program: &Program,
    scope: &Scope,
    expr: usize,
) -> Option<Ty> {
    least_in(index, program, scope, None, expr)
}

/// Type a body with its nearest binder before deciding whether to queue it.
pub(super) fn least_in(
    index: Option<&KeyTable>,
    program: &Program,
    scope: &Scope,
    head: Option<&Ty>,
    expr: usize,
) -> Option<Ty> {
    copied(try_least_in(index, program, scope, head, expr, &mut Direct))
}

pub(super) fn infer<M: Storage>(
    members: &KeyTable,
    program: &Program,
    scope: &Scope,
    head: Option<&Ty>,
    expr: usize,
    host: &mut M,
) -> Result<Option<Ty>, Stop> {
    try_least_in(Some(members), program, scope, head, expr, host)
}

fn try_least_in<
    M: InferenceBuffer
        + Slot<ScopeNode>
        + Slot<Ty>
        + Slot<Frame>
        + Slot<(usize, Option<Ty>)>
        + TableBuffer<usize>
        + TableBuffer<(usize, i64)>
        + TableBuffer<KeyPart>,
>(
    index: Option<&KeyTable>,
    program: &Program,
    scope: &Scope,
    head: Option<&Ty>,
    expr: usize,
    host: &mut M,
) -> Result<Option<Ty>, Stop> {
    let mut typer = Typer::try_new(scope.definition, host)?;
    let parent = typer.try_scope_of(&scope.binders, host)?;
    let root = match head {
        Some(ty) => typer.try_bind(parent, ty, host)?,
        None => parent,
    };
    typer.try_least(index, program, root, expr, host)
}

/// `Typed P Γ e T`: the least type of the expression is `T`, or is below it and `T` is well
/// formed.
pub fn typed_as(program: &Program, scope: &Scope, expr: usize, ty: &Ty) -> bool {
    typed_with(None, program, scope, expr, ty)
}

pub(super) fn typed_with(
    index: Option<&KeyTable>,
    program: &Program,
    scope: &Scope,
    expr: usize,
    ty: &Ty,
) -> bool {
    match least_with(index, program, scope, expr) {
        Some(least) => check_type(program, scope.definition, &least, ty),
        None => false,
    }
}

mod forms;

#[cfg(test)]
pub mod fixtures;

#[cfg(test)]
mod tests;
