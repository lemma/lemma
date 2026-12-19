module
public import Proofs.QueryTwoFind
public import Proofs.QueryTwoMerge
public import Proofs.QueryTwoPin

/-! The rules of a place of no expression that reads a value through a value it read: they are steps
of its rule, or the place may have a `present` source. -/

@[expose] public section

namespace Lemma.Ir

namespace QueryDepthW

namespace QueryTwo

/-! ## Two rules of one place -/

/-- A rule of a place of no expression that reads a value through a value it read is a step of its
rule, or a `given` whose value may still change, which may be `present`. -/
theorem aStep_plain {w : Late.World} {M : Memo} {Φ : Frame} {x : Expr} {rs : List Place} {o : Outcome}
    (hA : Late.AStep w M ⟨Φ, x⟩ rs o) (hp : ¬ ∃ e l ds ty, x = .project e l ds ty)
    (hf : ¬ ∃ l, x = .first l) (hl : ¬ ∃ l, x = .last l) (hd : ¬ ∃ l cond, x = .find l cond)
    (hu : ¬ ∃ l, x = .unique l) (hi : ¬ ∃ l, x = .index l) :
    Late.MayBePresent w ⟨Φ, x⟩ ∨ (Step w.ctx M ⟨Φ, x⟩ rs o ∧ ¬ Place.IsElement ⟨Φ, x⟩ ∧
      ∀ l b, x.bodyOp? = some (l, b) → ¬ w.Changes ⟨Φ, l⟩) := by
  cases hA with
  | step h he hc => exact Or.inr ⟨h, he, hc⟩
  | supplied hb hD hm hs _ => exact Or.inl (present_of fun _ hv => Late.MayOut.opened hb hD hm hs hv)
  | openReads hb hD hm hs =>
    exact Or.inl (present_of fun _ hv => Late.MayOut.opened hb hD hm (Or.inl hs) hv)
  | member => exact absurd ⟨_, _, _, _, rfl⟩ hp
  | head => exact absurd ⟨_, rfl⟩ hf
  | tail => exact absurd ⟨_, rfl⟩ hl
  | found => exact absurd ⟨_, _, rfl⟩ hd
  | keys hx =>
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact absurd ⟨_, rfl⟩ hu
    · exact absurd ⟨_, rfl⟩ hi

end QueryTwo

end QueryDepthW

end Lemma.Ir
