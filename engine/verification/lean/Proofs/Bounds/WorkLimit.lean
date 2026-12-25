module
public import Proofs.Bounds.AnswerLimit
public import Proofs.Query.DependencySpace

@[expose] public section

namespace Lemma.Ir.Execution

open Lemma.Machine Lemma.Link Lemma.Link.QueryContract Lemma.Size

variable {c : Ctx}

/-- Slot counts include the inherited heap, any caller-retained cells, the
two adjacency directions and the space reserved for the query graph. -/
noncomputable def querySlotsBound (c : Ctx) (π : Place) (retained : Nat := 0) : Nat :=
  let C := capsOf c (c.widening c.ann) π.frame.start
  let walk := walkAdds C (c.prog.unitWork c.ann)
  max (max c.prog.rowCount (2 + 2 * c.prog.mostParts))
    (max (max (C.walk + walk) (C.walk * walk))
      (18 * (answerBound c + retained + queryCost c π + queryReserve c π + 1) + 1))

noncomputable def requiredSlotsBound (c : Ctx) (π : Place) (retained : Nat := 0) : Nat :=
  18 * (answerBound c + retained + requiredCost c π + 1) + 1

theorem query_slots_bound (setup : Setup c c.ann) (π : Place) (retained : Nat) :
    querySlots c π retained ≤ querySlotsBound c π retained := by
  have := inherited_bound setup
  unfold querySlots querySlotsBound
  exact max_le_max le_rfl (max_le_max le_rfl (by omega))

theorem required_slots_bound (setup : Setup c c.ann) (π : Place) (retained : Nat) :
    requiredSlots c π retained ≤ requiredSlotsBound c π retained := by
  have := inherited_bound setup
  unfold requiredSlots requiredSlotsBound
  omega

end Lemma.Ir.Execution
