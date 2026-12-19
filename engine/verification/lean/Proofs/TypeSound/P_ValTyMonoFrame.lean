module
public import Proofs.TypeSound.Spec

/-! Infrastructure: the typing of a value at a frame depends on the frame only through its
instance, and only for row types. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The condition of the frame lemma, when the type is a row type, gives equal instances. -/
theorem frame_cond_row {Φ Φ' : Frame} {T : Ty}
    (h : Φ.instance = Φ'.instance ∨ ¬ ∃ D, T = .elem (.row D) ∨ T = .list (.row D))
    (hr : ∃ D, T = .elem (.row D) ∨ T = .list (.row D)) : Φ.instance = Φ'.instance := by
  rcases h with h | h
  · exact h
  · exact absurd hr h

mutual

theorem valTyFrame_val {P : Program} {A : Annotations} {Φ Φ' : Frame} {v : Value} {T : Ty}
    (hc : Φ.instance = Φ'.instance ∨ ¬ ∃ D, T = .elem (.row D) ∨ T = .list (.row D))
    (h : ValTy P A Φ v T) : ValTy P A Φ' v T := by
  cases h with
  | scalar h => exact .scalar h
  | @list _ ts E h =>
    refine .list fun t ht => valTyFrame_thunk ?_ (h t ht)
    rcases hc with hc | hc
    · exact Or.inl hc
    · refine Or.inr ?_
      rintro ⟨D, hD⟩
      apply hc
      refine ⟨D, Or.inr ?_⟩
      rcases hD with hD | hD <;> cases hD
      · rfl
  | keyed hd ho hi hs hk => exact .keyed hd ho hi hs hk
  | keyedList hi hs => exact .keyedList hi hs
  | inst hi hs => exact .inst hi hs
  | @row _ i D hi hd hr =>
    have he := frame_cond_row hc ⟨D, Or.inl rfl⟩
    obtain ⟨D', m, j, h1, h2, h3, h4, h5⟩ := hr
    exact .row hi hd ⟨D', m, j, he ▸ h1, h2, he ▸ h3, h4, he ▸ h5⟩

theorem valTyFrame_thunk {P : Program} {A : Annotations} {Φ Φ' : Frame} {t : Thunk} {T : Ty}
    (hc : Φ.instance = Φ'.instance ∨ ¬ ∃ D, T = .elem (.row D) ∨ T = .list (.row D))
    (h : ThunkTy P A Φ t T) : ThunkTy P A Φ' t T := by
  cases h with
  | ready h => exact .ready (valTyFrame_val hc h)
  | pending hf ho ht htr =>
    exact .pending hf ho ht ⟨htr.1, fun hr => (htr.2 hr).trans (frame_cond_row hc hr)⟩

end

theorem valTyFrame : ValTyFrame :=
  ⟨fun _ _ _ _ _ _ hc h => valTyFrame_val hc h,
   fun _ _ _ _ _ _ hc h => valTyFrame_thunk hc h⟩

end Lemma.Ir
