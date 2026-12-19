module
public import Proofs.Steps.RigidStep
public import Proofs.SizeOut

@[expose] public section

namespace Lemma.Ir.QueryDepthW.TS

open QueryTwo

/-- The sizes of a memo are numbers greater than zero. -/
def SizeMemo (M : Memo) : Prop :=
  ∀ (Φ : Frame) (m u : Nat) (v : Value), M ⟨Φ, .sizeOf m u⟩ = some (.val v) →
    ∃ q, numOf v = some q ∧ 0 < q

variable {w : Late.World} {A : Annotations} {Φ : Frame} {m u : Nat} {v : Value}

/-- A size that is a value is a number greater than zero. -/
theorem size_number {M : Memo} {rs : List Place}
    (step : Step w.ctx M ⟨Φ,.sizeOf m u⟩ rs (.val v)) :
    ∃ q, numOf v = some q ∧ 0 < q := by
  cases step with
  | sizeOf hf defn size read out =>
    obtain ⟨q,number,pos,-⟩ := Lemma.Ir.sizeOut_val out
    exact ⟨q,number,pos⟩

/-- A size that is a value of a place that may have no `present` source is a number greater than
zero. -/
theorem pinned_size_number (F : Family.FamWorld w A)
    (may : Late.MayOut w ⟨Φ,.sizeOf m u⟩ (.val v))
    (closed : ¬ Late.MayBePresent w ⟨Φ,.sizeOf m u⟩) :
    ∃ q, numOf v = some q ∧ 0 < q := by
  rcases classify F.tops may with hp | ⟨_,_,step,_⟩
  · exact (closed hp).elim
  cases step with
  | keys hx => rcases hx with ⟨h,_⟩ | ⟨h,_⟩ <;> cases h
  | step hs _ _ =>
    exact size_number hs

end Lemma.Ir.QueryDepthW.TS
