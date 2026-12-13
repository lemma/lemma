module
public import Specification.Link.Functions

@[expose] public section

open Lemma.Link

namespace Lemma.Machine

/-- Either allocation may still be live. For a stack the length parameter
is its high water, including earlier pushes. The byte-vector minimum is eight. -/
def GraphRoom (n width : Nat) : Prop :=
  VecFits n width ∧ ∀ old next : Nat, old ≤ max 8 (2*n+4) → next ≤ max 8 (2*n+4) →
    old * width ≤ isizeMax ∧ next * width ≤ isizeMax

theorem graphRoomWide {n width} (fit : VecFits n width) (small : width ≤ 224) : GraphRoom n width := by
  have cap : max 8 (2*n+4) * width ≤ isizeMax := by
    rcases max_choice 8 (2*n+4) with h | h <;> rw [h]
    · unfold isizeMax; omega
    · exact fit
  exact ⟨fit,fun _ _ h k => ⟨(Nat.mul_le_mul_right _ h).trans cap,
    (Nat.mul_le_mul_right _ k).trans cap⟩⟩

theorem graphRoom {n width} (fit : VecFits n width) (small : width ≤ 40) : GraphRoom n width :=
  graphRoomWide fit (small.trans (by decide))

end Lemma.Machine
