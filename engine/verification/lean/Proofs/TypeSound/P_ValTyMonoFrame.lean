module
public import Proofs.TypeSound.Spec

/-! Infrastructure: lengths are monotone, and the typing of a value at a frame depends on the frame
only through its instance, and only for row types. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem valTyMono (mode : LengthMode) : ValTyMono mode := by
  constructor
  · intro P A Φ v T n n' h hn
    cases h with
    | scalar h => exact .scalar h
    | list hl h => exact .list (LengthMode.trans hl hn) h
    | keyed hl hd ho hi hs hk => exact .keyed (LengthMode.trans hl hn) hd ho hi hs hk
    | keyedList hl hi hs => exact .keyedList (LengthMode.trans hl hn) hi hs
    | inst hi hs => exact .inst hi hs
    | row hi hd hr => exact .row hi hd hr
  · intro P A Φ t T n n' h hn
    cases h with
    | ready h =>
      refine .ready ?_
      cases h with
      | scalar h => exact .scalar h
      | list hl h => exact .list (LengthMode.trans hl hn) h
      | keyed hl hd ho hi hs hk => exact .keyed (LengthMode.trans hl hn) hd ho hi hs hk
      | keyedList hl hi hs => exact .keyedList (LengthMode.trans hl hn) hi hs
      | inst hi hs => exact .inst hi hs
      | row hi hd hr => exact .row hi hd hr
    | pending hf ho ht hl htr => exact .pending hf ho ht (fun hs => LengthMode.trans (hl hs) hn) htr

/-- The condition of the frame lemma, when the type is a row type, gives equal instances. -/
theorem frame_cond_row {Φ Φ' : Frame} {T : Ty}
    (h : Φ.instance = Φ'.instance ∨ ¬ ∃ D, T = .elem (.row D) ∨ T = .list (.row D))
    (hr : ∃ D, T = .elem (.row D) ∨ T = .list (.row D)) : Φ.instance = Φ'.instance := by
  rcases h with h | h
  · exact h
  · exact absurd hr h

variable {mode : LengthMode}

mutual

theorem valTyFrame_val {P : Program} {A : Annotations} {Φ Φ' : Frame} {v : Value} {T : Ty}
    {n : Nat} (hc : Φ.instance = Φ'.instance ∨ ¬ ∃ D, T = .elem (.row D) ∨ T = .list (.row D))
    (h : ValTyFor mode P A Φ v T n) : ValTyFor mode P A Φ' v T n := by
  cases h with
  | scalar h => exact .scalar h
  | @list _ ts E _ hl h =>
    refine .list hl fun t ht => valTyFrame_thunk ?_ (h t ht)
    rcases hc with hc | hc
    · exact Or.inl hc
    · refine Or.inr ?_
      rintro ⟨D, hD⟩
      apply hc
      refine ⟨D, Or.inr ?_⟩
      rcases hD with hD | hD <;> cases hD
      · rfl
  | keyed hl hd ho hi hs hk => exact .keyed hl hd ho hi hs hk
  | keyedList hl hi hs => exact .keyedList hl hi hs
  | inst hi hs => exact .inst hi hs
  | @row _ i D _ hi hd hr =>
    have he := frame_cond_row hc ⟨D, Or.inl rfl⟩
    obtain ⟨D', m, j, h1, h2, h3, h4, h5⟩ := hr
    exact .row hi hd ⟨D', m, j, he ▸ h1, h2, he ▸ h3, h4, he ▸ h5⟩

theorem valTyFrame_thunk {P : Program} {A : Annotations} {Φ Φ' : Frame} {t : Thunk} {T : Ty}
    {n : Nat} (hc : Φ.instance = Φ'.instance ∨ ¬ ∃ D, T = .elem (.row D) ∨ T = .list (.row D))
    (h : ThunkTyFor mode P A Φ t T n) : ThunkTyFor mode P A Φ' t T n := by
  cases h with
  | ready h => exact .ready (valTyFrame_val hc h)
  | pending hf ho ht hl htr =>
    exact .pending hf ho ht hl ⟨htr.1, fun hr => (htr.2 hr).trans (frame_cond_row hc hr)⟩

end

theorem valTyFrame (mode : LengthMode) : ValTyFrame mode :=
  ⟨fun _ _ _ _ _ _ _ hc h => valTyFrame_val hc h,
   fun _ _ _ _ _ _ _ hc h => valTyFrame_thunk hc h⟩

end Lemma.Ir
