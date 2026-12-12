module

public import Proofs.QueryDemandDefs

/-! Part C7c of goal 5, run 2: **what the error of `abstract_step` needs to be a demand.**

`AbstractStepSpec` (C9b) asks that the place an error of `abstract_step` names, and the places it
adds to `more`, satisfy `AStepErrPost` (OutcomeDemand): each is demanded by the place stepped
(`Demands`) or read by a step of its rule after outcomes of the world (`AStepReadIf`), which
`errPost_demands` turns into a demand at a reached place. Every rule of
`abstract_step` reports the first place it reads that has no set given, after places that have
one (`strict_fold`: `FirstMissing`; `search`: `Missed`). A demand of such a place by the rule is a
read of it (`MayRead'.step`), which takes a step of the rule over outcomes of the world at every
place it reads, the places read before it among them.

`range_no_demand`: when the low end of a range has no outcome in the world, the range demands
nothing. `strict_fold` of `range lo hi` with a set given at `lo` (exact for the empty set of
outcomes) and none at `hi` reports `hi`; so `hi` is demanded (the conclusion of `errPost_demands`
from the `AStepErrPost` conjunct of `AbstractStepSpec`) only if `lo` has an outcome. The demand
thus rests on an existence result: every place that a rule reads before the place it reports has
an outcome in the world. -/

@[expose] public section

namespace Lemma.Link.QueryAStep

open Lemma.Ir Lemma.Ir.Demand

/-- A rule step at a range reads its low end at an outcome of the memo. -/
theorem aStep_range_lo {w : World} {M : Memo} {Φ : Frame} {lo hi : Expr} {rs : List Place}
    {o : Outcome} (h : AStep w M ⟨Φ, .range lo hi⟩ rs o) :
    ⟨Φ, lo⟩ ∈ rs ∧ ∃ o', M ⟨Φ, lo⟩ = some o' := by
  cases h with
  | step h =>
    cases h with
    | range h _ =>
      cases h with
      | cons h _ => exact ⟨List.mem_cons_self, _, h⟩
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

/-- **A range whose low end has no outcome demands nothing.** -/
theorem range_no_demand {w : World} {Φ : Frame} {lo hi : Expr}
    (hno : ∀ o, ¬ MayOut w ⟨Φ, lo⟩ o) (ρ : Place) : ¬ Demands w ⟨Φ, .range lo hi⟩ ρ := by
  rintro (⟨h⟩ | ⟨hf, -⟩)
  · cases h with
    | step h hr =>
      obtain ⟨hmem, o', ho'⟩ := aStep_range_lo h
      exact hno o' (hr _ hmem o' ho')
    | listOf hb => simp [Expr.bodyOp?] at hb
    | body hb => simp [Expr.bodyOp?] at hb
    | pick hx => simp [Expr.picksFrom?] at hx
    | keyElem hx => rcases hx with h | h <;> cases h
    | keyPlace hx => rcases hx with h | h <;> cases h
  · obtain ⟨Φ', l, fb, D, m, rv, he, -⟩ := hf
    simp only [Place.mk.injEq] at he
    exact absurd he.2 (by simp)

end Lemma.Link.QueryAStep
