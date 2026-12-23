module
public import Proofs.QuerySimOk

/-! What the simulation of one world in another needs at every place of the source, besides the keys
the two worlds agree on: a read along which a value flows in the source is matched by a read along
which it flows in the target (`SimOkAtR`) unless accepting rows cover its elements
as ordinary data, and a list that changes in the source may have a `present`
source in the target (`SimChange`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- What the simulation needs at a target place `π₂` that the source place `π₁` becomes: a read
along which a value flows in the source, which the target place reads at a related place, the
target place reads at a related place along which the value flows. -/
structure SimOkAtR (w₁ w₂ : World) (π₁ π₂ : Place) : Prop where
  pass : ∀ ρ₁ ρ₂, (w₂.Rows → ¬ DataRead w₂ ρ₁) → MayRead' w₁ π₁ ρ₁ → Place.Flows π₁ ρ₁ → PRel w₂ ρ₁ ρ₂ →
    MayRead' w₂ π₂ ρ₂ → ∃ ρ₂', PRel w₂ ρ₁ ρ₂' ∧ MayRead' w₂ π₂ ρ₂' ∧ Place.Flows π₂ ρ₂'

/-- The list operand of a list operator that a source place depends on changes in the source only
where every target place it becomes may have a `present` source. It is asked of the list operands
only, which are below the operator (`RankedWorld.operand`), so that it follows by induction on the
order of the places. -/
def SimChange (w₁ w₂ : World) (π : Place) : Prop :=
  ∀ (Φ : Frame) (e l b : Expr), World.Dep w₁ π ⟨Φ, e⟩ → e.bodyOp? = some (l, b) →
    w₁.Changes ⟨Φ, l⟩ → ∀ Ψ, FRel w₂ Φ Ψ → MayBePresent w₂ ⟨Ψ, l⟩

end Lemma.Ir
