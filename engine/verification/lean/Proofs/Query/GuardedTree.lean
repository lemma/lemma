module
public import Specification.Ir.GuardedTree
public import Proofs.Query.IndependentChoice

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {D : Definition} {l out j : Nat} {m : MemberDecl}
  {expr : Expr} {uses : List Nat} {v : Value} {A : Annotations}
  {es : List Entry} {r : GuardResult} {k : Key} {b : Bool} {assign : Nat → ReqVal}

/-- The shared place is the actual input declaration. Its frame does
not depend on the name of the member containing a particular test. -/
abbrev guardPlace (c : Ctx) (l : Nat) : Place := ⟨c.rootInstance.frame l,.given l none⟩

theorem RootGuard.aligned (root : RootGuard c D l m) :
    ConditionAt c.prog (guardPlace c l) ⟨c.rootInstance.frame out,.name l⟩ := by
  refine .name root.definition root.member ?_
  rw [root.input]
  exact .here

theorem ForcesGuard.required_split (force : ForcesGuard D l expr) (root : RootGuard c D l m)
    (other : ∀ b, r = .decision b → False) :
    SplitRequired c.empty A (guardPlace c l) r ⟨c.rootInstance.frame out,expr⟩ k := by
  induction force generalizing out with
  | choice => exact .branch root.aligned (fun e => (other _ e).elim) (fun e => (other _ e).elim)
  | strict part _ ih => exact .strict part ih
  | reference member _ ih => exact .name root.definition member ih

theorem ForcesGuard.required (force : ForcesGuard D l expr) (root : RootGuard c D l m) :
    RequiredByForm c.empty A ⟨c.rootInstance.frame out,expr⟩ [.label l] := by
  induction force generalizing out with
  | choice =>
    refine .choose (.cond (.name root.definition root.member ?_))
    rw [root.input]
    exact .given rfl (by simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path])
  | strict part _ ih => exact .strict part ih
  | reference member _ ih => exact .name root.definition member ih

theorem FailsStrictly.required (failure : FailsStrictly D expr)
    (definition : c.prog.definitions[c.prog.root]? = some D) :
    RequiredByForm c A ⟨c.rootInstance.frame out,expr⟩ k := by
  induction failure generalizing out with
  | stated => exact .violate
  | strict part _ ih => exact .strict part ih
  | reference member _ ih => exact .name definition member ih
  | test _ ih =>
    apply RequiredByFormFor.choose
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append]
    exact .cond ih

theorem GuardedFailure.required (failure : GuardedFailure D l b expr)
    (root : RootGuard c D l m) :
    SplitRequired c.empty A (guardPlace c l) (.decision b) ⟨c.rootInstance.frame out,expr⟩ k := by
  induction failure generalizing out with
  | failed h => exact .base (h.required (c := c.empty) root.definition)
  | strict part _ ih => exact .strict part ih
  | reference member _ ih => exact .name root.definition member ih
  | choice _ ih =>
    refine .branch root.aligned ?_ ?_
    all_goals intro eq; cases eq; exact ih

theorem GuardedTree.required (tree : GuardedTree c D l b assign expr uses v)
    (root : RootGuard c D l m) (used : j ∈ uses) :
    SplitRequired c.empty A (guardPlace c l) (.decision b)
      ⟨c.rootInstance.frame out,expr⟩ [.label j] := by
  induction tree generalizing out with
  | literal => cases used
  | numeric member input | boolean member input =>
    cases List.mem_singleton.mp used
    refine .base (.name root.definition member ?_)
    rw [input]
    exact .given rfl (by simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path])
  | reference member _ ih => exact .name root.definition member (ih used)
  | choice _ ih =>
    rcases List.mem_cons.mp used with rfl | tail
    · exact .base (ForcesGuard.choice.required root)
    refine .branch root.aligned ?_ ?_
    all_goals intro eq; cases eq; exact ih tail
  | @binary op a d _ _ _ _ _ _ _ _ left right =>
    rcases List.mem_append.mp used with h | h
    · exact .strict (p := a) (by simp [Expr.strictParts]) (left h)
    · exact .strict (p := d) (by simp [Expr.strictParts]) (right h)

/-- The selected tree excludes every path not belonging to its
inputs. No assumption is needed about the unselected branches. -/
theorem GuardedTree.exclude (tree : GuardedTree c D l b assign expr uses v)
    (root : RootGuard c D l m) {p : Key} (matched : Key.Matches p k)
    (other : ∀ i ∈ uses, k ≠ [.label i]) :
    ExcludesSources c.empty A (guardPlace c l) (.decision b) (PathSource c.empty A p)
      ⟨c.rootInstance.frame out,expr⟩ := by
  have absent : ∀ owner i n, D.member i = some n → n.expr = .given i none →
      (n.ty = .elem .boolean ∨ n.ty = .elem .number) → k ≠ [.label i] →
      ¬ PathSource c.empty A p ⟨c.rootInstance.frame owner,.name i⟩ := by
    rintro owner i n member input kind diff ⟨key,hit,source⟩
    have eq : key = [.label i] := source.concrete_scalar root.definition member input kind rfl
      (by simp [Ctx.rootInstance,Instance.frame,Frame.instance,Instance.path]) rfl
    subst key
    exact diff (hit.same_label matched)
  induction tree generalizing out with
  | literal => exact .absent (fun ⟨_,_,src⟩ => SourceDemand.not_number src)
  | numeric member input ty =>
    exact .absent (absent _ _ _ member input (.inr ty) (other _ (by simp)))
  | boolean member input ty =>
    exact .absent (absent _ _ _ member input (.inl ty) (other _ (by simp)))
  | reference member _ ih => exact .name root.definition member (ih other)
  | choice _ ih =>
    apply SourceExclusion.branch (absent _ _ _ root.member root.input (.inl root.boolean)
      (other _ List.mem_cons_self))
    all_goals
      intro compat
      cases compat root.aligned
      exact ih (fun i hi => other i (List.mem_cons_of_mem _ hi))
  | binary _ _ _ left right =>
    apply SourceExclusion.prim
    intro x part
    simp only [List.mem_cons,List.not_mem_nil,or_false] at part
    rcases part with rfl | rfl
    · exact left fun i h => other i (List.mem_append_left _ h)
    · exact right fun i h => other i (List.mem_append_right _ h)

end Lemma.Ir
