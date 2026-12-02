module
public import Specification.Link.Steps

/-! `pairsMade`: a place that is not an `index` makes no pairs, and an outcome without sources
(a value) makes none either. -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir

theorem pairsMade_of_not_index {π : Place} (M : Memo) (rs : List Place) (h : ∀ e, π.expr ≠ .index e) (o : Outcome) :
    pairsMade M rs π o = 0 := by
  unfold pairsMade
  split
  · rename_i e he
    exact absurd he (h e)
  · rfl

theorem pairsMade_val (M : Memo) (rs : List Place) (π : Place) (x : Value) : pairsMade M rs π (.val x) = 0 := by
  unfold pairsMade
  split <;> simp [Outcome.sources]

end Lemma.Link
