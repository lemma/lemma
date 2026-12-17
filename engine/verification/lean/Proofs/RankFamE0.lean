module
public import Proofs.RankInvSpec

/-! Facts about the rank invariant that the preservation lemmas of the families use: the invariant is
monotone in the set of good frames, the set of all good frames is itself closed, `RankV` is the
invariant for that set, and a value below a place is below every place above it. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace RankFamE

theorem PlaceRk.mono {c : Ctx} {A : Annotations} {S S' : Frame → Prop} (hS : ∀ Ψ, S Ψ → S' Ψ)
    {π : Place} (h : PlaceRk c A S π) : PlaceRk c A S' π :=
  ⟨h.1, h.2.1, hS _ h.2.2⟩

mutual

theorem valRk_mono {c : Ctx} {A : Annotations} {S S' : Frame → Prop} (hS : ∀ Ψ, S Ψ → S' Ψ)
    {κ : Place} {v : Value} : ValRk c A S κ v → ValRk c A S' κ v
  | .bool => .bool
  | .num => .num
  | .amt => .amt
  | .radical => .radical
  | .text => .text
  | .range h1 h2 => .range (valRk_mono hS h1) (valRk_mono hS h2)
  | .list h => .list fun t ht => thunkRk_mono hS (h t ht)
  | .inst h hr => .inst (hS _ h) hr
  | .keyed h1 h2 h3 =>
    .keyed (fun r hr => hS _ (h1 r hr)) h2 fun r hr v hv => valRk_mono hS (h3 r hr v hv)

theorem thunkRk_mono {c : Ctx} {A : Annotations} {S S' : Frame → Prop} (hS : ∀ Ψ, S Ψ → S' Ψ)
    {κ : Place} {t : Thunk} : ThunkRk c A S κ t → ThunkRk c A S' κ t
  | .ready h => .ready (valRk_mono hS h)
  | .pending h hl => .pending (PlaceRk.mono hS h) hl

end

theorem frameClosed_mono {c : Ctx} {A : Annotations} {S S' : Frame → Prop}
    (hS : ∀ Ψ, S Ψ → S' Ψ) {Ψ : Frame} (h : FrameClosed c A S Ψ) : FrameClosed c A S' Ψ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun k e' Φ' hk => ?_, fun l e' Φ' hk => ?_, fun k v hk => ?_, fun l fb v hk => ?_, h5, h6, h7, h8⟩
  · obtain ⟨a, b⟩ := h1 k e' Φ' hk
    exact ⟨PlaceRk.mono hS a, b⟩
  · obtain ⟨a, b⟩ := h2 l e' Φ' hk
    exact ⟨PlaceRk.mono hS a, b⟩
  · exact fun op l b h h' => valRk_mono hS (h3 k v hk op l b h h')
  · exact valRk_mono hS (h4 l fb v hk)

/-- The set of all good frames is closed. -/
theorem frameRk_closed {c : Ctx} {A : Annotations} {Ψ : Frame} (h : FrameRk c A Ψ) :
    FrameClosed c A (FrameRk c A) Ψ := by
  obtain ⟨S, hS, hc⟩ := h
  exact frameClosed_mono (fun Ψ' hΨ' => ⟨S, hΨ', hc⟩) (hc Ψ hS)

/-- `RankV` is the invariant for the set of all good frames. -/
theorem rankV_iff {c : Ctx} {A : Annotations} {π : Place} {o : Outcome} :
    RankV c A π o ↔ ∀ v, o = .val v → ValRk c A (FrameRk c A) π v := by
  constructor
  · intro h v hv
    obtain ⟨S, hc, hvr⟩ := h v hv
    exact valRk_mono (fun Ψ hΨ => ⟨S, hΨ, hc⟩) hvr
  · intro h v hv
    exact ⟨FrameRk c A, fun Ψ hΨ => frameRk_closed hΨ, h v hv⟩

mutual

/-- A value below a place is below every place above it. -/
theorem valRk_lower {c : Ctx} {A : Annotations} {S : Frame → Prop} {κ κ' : Place}
    (hl : c.Lower A κ κ') {v : Value} : ValRk c A S κ v → ValRk c A S κ' v
  | .bool => .bool
  | .num => .num
  | .amt => .amt
  | .radical => .radical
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
