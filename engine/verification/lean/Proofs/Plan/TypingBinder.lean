module
public import Proofs.Plan.TypesClone
public import Proofs.Heap.Slots

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs

namespace Lemma.Link

open plan.typing HeapSpec plan.premises

variable {M : Type} (scopes : Slot M ScopeNode)
  (ids : TableBuffer M Usize) (ds : TableBuffer M (Usize × I64)) (keys : TableBuffer M ir.syntax.KeyPart)

theorem nextBinder (self : Typer) (xs : Slice ir.syntax.Ty) (host : M) (id i : Usize) :
    Typer.try_scope_of_loop scopes ids ds keys self xs host id i = (do
      let action ← Typer.try_scope_of_loop.body scopes ids ds keys xs self host id i
      match action with
      | .cont (t,m,n,k) => Typer.try_scope_of_loop scopes ids ds keys t xs m n k
      | .done result => ok result) := by
  unfold Typer.try_scope_of_loop
  rw [loop.eq_def]
  congr 1
  funext a
  cases a <;> rfl

/-- Binders are installed from the outside in. On a refusal in the parent
the nearest binder must not be copied. -/
theorem scope_of_head {short long : Slice ir.syntax.Ty} {head : ir.syntax.Ty}
    (cons : long.val = head :: short.val) (self : Typer) (host : M) (id i j : Usize)
    (len : i.val ≤ short.val.length) (shift : j.val = i.val + 1) :
    Typer.try_scope_of_loop scopes ids ds keys self long host id j = (do
      let (decision,ready,after) ← Typer.try_scope_of_loop scopes ids ds keys self short host id i
      match decision with
      | .Ok parent => Typer.try_bind scopes ids ds keys ready parent head after
      | .Err reason => ok (.Err reason,ready,after)) := by
  rw [nextBinder,nextBinder scopes ids ds keys self short]
  have pos : j > 0#usize := by scalar_tac
  obtain ⟨k,sub,hk⟩ := usize_sub_ok (x := j) (y := 1#usize) (by scalar_tac)
  have offset : k.val = i.val := by scalar_tac
  simp only [Typer.try_scope_of_loop.body,pos,ite_true,sub,bind_ok]
  by_cases more : i > 0#usize
  · obtain ⟨h,dec,hh⟩ := usize_sub_ok (x := i) (y := 1#usize) (by scalar_tac)
    have diff : k.val = h.val + 1 := by scalar_tac
    have lt : h.val < short.val.length := by scalar_tac
    have read := List.getElem?_eq_getElem lt
    have read' : long.val[k.val]? = some short.val[h.val] := by rw [cons,diff,List.getElem?_cons_succ,read]
    simp only [more,ite_true,dec,bind_ok,slice_at k read',slice_at h read,Std.bind_assoc,uncurry]
    apply congrArg (Std.bind _)
    funext pair
    rcases pair with ⟨decision,ready,after⟩
    cases decision with
    | Ok id' =>
      simpa only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry] using
        scope_of_head cons ready after id' h k lt.le diff
    | Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,uncurry]
  · have zero : k.val = 0 := by scalar_tac
    have read : long.val[k.val]? = some head := by simp [zero,cons]
    simp only [more,ite_false,bind_ok,slice_at k read,Std.bind_assoc,uncurry]
    refine Eq.trans ?_ (Std.bind_pure (Typer.try_bind scopes ids ds keys self id head host))
    apply congrArg (Std.bind _)
    funext pair
    rcases pair with ⟨decision,ready,after⟩
    cases decision with
    | Ok id' =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      rw [nextBinder]
      simp [Typer.try_scope_of_loop.body,show ¬ k > 0#usize by scalar_tac]
    | Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
termination_by i.val
decreasing_by scalar_tac

theorem try_least_in_some (buf : InferenceBuffer M)
    (operands : Slot M ir.syntax.Ty) (frames : Slot M Frame)
    (memo : Slot M (Usize × Option ir.syntax.Ty))
    {s inner : plan.typing.Scope} {head : ir.syntax.Ty}
    (definition : inner.definition = s.definition)
    (binders : inner.binders.val = head :: s.binders.val) (index : Option eval.table.KeyTable)
    (rp : ir.program.Program) (expr : Usize) (state : M) :
    try_least_in buf scopes operands frames memo ids ds keys index rp s (some head) expr state =
    try_least_in buf scopes operands frames memo ids ds keys index rp inner none expr state := by
  have cons : inner.binders.deref.val = head :: s.binders.deref.val := by
    rw [deref_val,deref_val,binders]
  unfold try_least_in
  rw [definition]
  apply congrArg (Std.bind _)
  funext pair
  rcases pair with ⟨decision,first⟩
  cases decision with
  | Err => simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  | Ok typer =>
    have eq := scope_of_head scopes ids ds keys cons typer first 0#usize
      s.binders.deref.len inner.binders.deref.len (by simp [Slice.len]) (by simp [Slice.len,cons])
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Typer.try_scope_of,
      eq,Std.bind_assoc,uncurry]
    apply congrArg (Std.bind _)
    funext pair
    rcases pair with ⟨decision,ready,after⟩
    cases decision with
    | Err => simp [uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    | Ok parent =>
      simp only [bind_ok,uncurry]

theorem least_in_some {s inner : plan.typing.Scope} {head : ir.syntax.Ty}
    (definition : inner.definition = s.definition)
    (binders : inner.binders.val = head :: s.binders.val) (index : Option eval.table.KeyTable)
    (rp : ir.program.Program) (expr : Usize) :
    least_in index rp s (some head) expr = least_with index rp inner expr := by
  unfold least_with least_in
  rw [try_least_in_some _ _ _ _ _ _ _ _ definition binders]

end Lemma.Link
