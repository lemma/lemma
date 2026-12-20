module

public import Proofs.Reports.ScopeOf
public import Proofs.Common

/-! The canonical walks of the reports: `Program.TypeStep` and `Program.RankStep` choose
the scope of a body by the least element type of the operand (`Typed.LeastElem`). The failure at the
end of such a walk is a failure in the scope of every element type, and the
existence of an innermost failure is as for any walk (`Walk.failsAt_exists`). -/

@[expose] public section

namespace Lemma.Ir

open Classical
open Lemma.Ir.Typing

namespace Scoped

/-! ## (iii) The canonical failure is a failure in every scope -/

/-- The canonical walk of the typing from a well formed scope stays in well formed scopes. -/
theorem type_walk_wf {P : Program} :
    ∀ (ns : List Nat) (Γ : Scope) (e : Expr) (Γc : Scope) (xc : Expr),
      Walk P.TypeStep ns Γ e Γc xc → Scope.WF P Γ → Scope.WF P Γc := by
  intro ns
  induction ns with
  | nil =>
    intro Γ e Γc xc w hΓ
    obtain ⟨rfl, rfl⟩ := w
    exact hΓ
  | cons i ns ih =>
    intro Γ e Γc xc w hΓ
    obtain ⟨Γ1, p1, ⟨_, hm⟩, w⟩ := w
    refine ih Γ1 p1 Γc xc w ?_
    rcases hb : e.bodyOp? with _ | ⟨l, b⟩
    · simp only [hb] at hm
      subst hm
      exact hΓ
    · simp only [hb] at hm
      by_cases hi : i = 1
      · simp only [hi, ite_true] at hm
        obtain ⟨E, hE, hc1⟩ := hm
        rw [hc1]
        exact scopeWF_push hΓ (Typed.wf hE.1 hΓ)
      · simp only [hi, ite_false] at hm
        subst hm
        exact hΓ

end Scoped

end Lemma.Ir
