module
public import Proofs.TypeSound.Spec
public import Proofs.RankParts

/-! Infrastructure lemma about occurrences: the scope of an occurrence is that of its definition. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem occDefinition : OccDefinition := by
  intro P A d Γ e a h
  induction h with
  | member => rfl
  | size => rfl
  | sizeOf => rfl
  | part _ _ _ _ ih => exact ih
  | operand _ _ _ ih => exact ih
  | body _ _ _ _ _ ih => exact ih
  | fallback _ _ ih => exact ih

end Lemma.Ir
