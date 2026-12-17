module
public import Specification.Ir.Query

/-! A request has finite support. Its supplied keys are legal inputs and
each enclosing row exists. The request need not have the expected value shapes. -/

@[expose] public section

namespace Lemma.Ir

structure Ctx.FiniteIntake (c : Ctx) : Prop where
  legal : ∀ k, c.req k ≠ none → c.evidence.KeyOf c.prog k
  made : ∀ k, c.req k ≠ none → c.PathMade k
  finite : {k | c.req k ≠ none}.Finite

/-- Only unbound, externally suppliable list declarations count as list inputs.
The declared type determines this even for an incorrectly shaped request. -/
def Evidence.ListInput (ev : Evidence) (P : Program) (k : Key) : Prop :=
  ∃ (p : Key) (l d : Nat) (D : Definition) (m : MemberDecl) (e : Elem),
    k = p ++ [.label l] ∧ ev.site p = some d ∧ P.definitions[d]? = some D ∧
    D.member l = some m ∧ m.expr.IsGiven ∧ m.ty = .list e ∧
    m.ty.Suppliable ∧ ¬ ev.Sealed p l

def ListsNeverMissing (P : Program) (A : Annotations) : Prop :=
  ∀ k, (Evidence.ofPlan P A).ListInput P k → (Evidence.ofPlan P A).KeyOfFallback P k

end Lemma.Ir
