module
public import Proofs.RankInvSpec
public import Proofs.RankFamF1

/-! Facts about the rank invariant that the preservation lemmas of the families use: the invariant is
monotone in the set of good frames, the set of all good frames is itself closed, `RankV` is the
invariant for that set, and a value below a place is below every place above it. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace RankFamE

/-- The set of all good frames is closed. -/
theorem frameRk_closed {c : Ctx} {A : Annotations} {Ψ : Frame} (h : FrameRk c A Ψ) :
    FrameClosed c A (FrameRk c A) Ψ := by
  obtain ⟨S, hS, hc⟩ := h
  exact Lemma.Ir.FrameClosed.mono (fun Ψ' hΨ' => ⟨S, hΨ', hc⟩) (hc Ψ hS)

/-- `RankV` is the invariant for the set of all good frames. -/
theorem rankV_iff {c : Ctx} {A : Annotations} {π : Place} {o : Outcome} :
    RankV c A π o ↔ ∀ v, o = .val v → ValRk c A (FrameRk c A) π v := by
  constructor
  · intro h v hv
    obtain ⟨S, hc, hvr⟩ := h v hv
    exact Lemma.Ir.ValRk.mono (fun Ψ hΨ => ⟨S, hΨ, hc⟩) hvr
  · intro h v hv
    exact ⟨FrameRk c A, fun Ψ hΨ => frameRk_closed hΨ, h v hv⟩

mutual

/-- A value below a place is below every place above it. -/
theorem valRk_lower {c : Ctx} {A : Annotations} {S : Frame → Prop} {κ κ' : Place}
    (hl : c.Lower A κ κ') {v : Value} : ValRk c A S κ v → ValRk c A S κ' v
  | .bool => .bool
  | .num => .num
  | .amt => .amt
  | .text => .text
  | .range h1 h2 => .range (valRk_lower hl h1) (valRk_lower hl h2)
  | .list h => .list fun t ht => thunkRk_lower hl (h t ht)
  | .inst h hr => .inst h hr
  | .keyed h1 h2 h3 => .keyed h1 h2 fun r hr v hv => valRk_lower hl (h3 r hr v hv)

theorem thunkRk_lower {c : Ctx} {A : Annotations} {S : Frame → Prop} {κ κ' : Place}
    (hl : c.Lower A κ κ') {t : Thunk} : ThunkRk c A S κ t → ThunkRk c A S κ' t
  | .ready h => .ready (valRk_lower hl h)
  | .pending h hl' => .pending h (c.lower_trans A hl' hl)

end

end RankFamE

end Lemma.Ir
