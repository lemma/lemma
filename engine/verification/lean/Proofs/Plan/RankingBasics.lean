module
public import Proofs.Plan.ScopeLookup
public import Proofs.Plan.OccRep
public import Proofs.Plan.TypesClone
public import Proofs.Plan.BinderScope
public import Proofs.Plan.TypesElems
public import Proofs.Plan.PremisesBasic
public import Proofs.Plan.TypingNarrowMain
public import Proofs.Common
public import Proofs.CommonRust
public import Proofs.Plan.TypingMachineIdx

/-! Facts that the proofs of `ranked` use about scopes, factors and evidence trees (copies of the
helpers of the scope proofs, which are another package's). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

open CopyTrace in
theorem direct_scope_eq (s : plan.typing.Scope) (head : Option ir.syntax.Ty)
    (target : alloc.vec.Vec ir.syntax.Ty) (eq : target.val = head.toList ++ s.binders.val) :
    plan.scope.direct_scope s head = ok ⟨s.definition,target⟩ := by
  have call := direct_ok (scope (s := BinderStorage.elements) (prior := []) (state := ())
    (direct_fresh _ _) (direct_fresh _ _) (direct_fresh _ _) (direct_fresh _ _)
    trivial s head target eq)
  simp [plan.scope.direct_scope,call,uncurry]

theorem rkB_copy_scope (s : plan.typing.Scope) : plan.scope.copy_scope s = ok s :=
  direct_scope_eq s none s.binders rfl

theorem rkB_push_scope (s : plan.typing.Scope) (t : ir.syntax.Ty)
    (hcap : s.binders.val.length + 1 ≤ Usize.max) :
    ∃ r, plan.scope.push_scope s t = ok r ∧ r.definition = s.definition ∧
      r.binders.val = t :: s.binders.val := by
  let v := alloc.vec.Vec.from (t :: s.binders.val) hcap
  have eq : v.val = t :: s.binders.val := by simp [v]
  exact ⟨_,direct_scope_eq s (some t) v eq,rfl,eq⟩

/-- The inputs of the decisions that use the least type: the data stand for a program, in a scope
of well formed binders. -/
structure RkEnv (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (s : plan.typing.Scope) (Γ : Scope) : Prop where
  inp : PlanInputs rp ra P A
  scopeWF : Γ.WF P
  rep : ScopeRep s Γ

end Lemma.Link
