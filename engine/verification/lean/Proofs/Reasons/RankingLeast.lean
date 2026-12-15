module
public import Proofs.Reasons.RankingKids
public import Proofs.Reports.ScopeWalk

/-! The least element type of an operand and the bit of the names, from the least type of the
operand (what `least_type` of the typer says). -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir Lemma.Ir.Typing

/-- The least type of the operand says its least element type. -/
theorem leastElemOf_of_least {P : Program} {Γ : Scope} {l : Expr} {T0 : Ty}
    (hΓ : Scope.WF P Γ) (hL : Typed.Least P Γ l T0) :
    leastElemOf P Γ l = rkListElem T0 ∧
      (∀ E0, rkListElem T0 = some E0 → Typed.LeastElem P Γ l E0) := by
  obtain ⟨key, hno⟩ := rkP_leastElem hΓ hL
  refine ⟨?_, key⟩
  rcases hr : rkListElem T0 with _ | E0
  · exact leastElemOf_none fun ⟨E, hE⟩ => hno hr E hE
  · exact leastElemOf_some (key E0 hr)

/-- An operand with no type has no least element type. -/
theorem leastElemOf_of_none {P : Program} {Γ : Scope} {l : Expr}
    (h : ∀ T, ¬ Typed P Γ l T) : leastElemOf P Γ l = none := by
  apply leastElemOf_none
  rintro ⟨E, hE⟩
  exact h _ hE.1

end Lemma.Link
