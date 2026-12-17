module
public import Proofs.TypeSound.Spec

/-! A value of a type has every larger type, and the same for thunks. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem Value.OfElem.sub {v : Value} {E E' : Elem} (h : v.OfElem E) (hs : Elem.Sub E E') :
    v.OfElem E' := by
  cases hs with
  | refl => exact h
  | inst => cases v <;> exact h.elim
  | row => cases v <;> exact h.elim

theorem Transports.sub {Φ' Φ : Frame} {T' T T'' : Ty} (htr : Transports Φ' Φ T' T)
    (hs : Ty.Sub T T'') : Transports Φ' Φ T' T'' := by
  refine ⟨htr.1.trans hs, fun ⟨D, hD⟩ => htr.2 ?_⟩
  rcases hD with rfl | rfl
  · cases hs with
    | refl => exact ⟨D, Or.inl rfl⟩
    | elem h1 => cases h1 with
      | refl => exact ⟨D, Or.inl rfl⟩
  · cases hs with
    | refl => exact ⟨D, Or.inr rfl⟩
    | list h1 => cases h1 with
      | refl => exact ⟨D, Or.inr rfl⟩
    | keyedList h1 => cases h1

/-- What a table with keys is subsumed by, as a list element, is an instance type that has its
definitions. -/
theorem Elem.Sub.inst_right {a : Finset Nat} {e : Elem} (h : Elem.Sub (.inst a) e) :
    ∃ b, e = .inst b ∧ a ⊆ b := by
  cases h with
  | refl => exact ⟨a, rfl, subset_rfl⟩
  | inst h1 => exact ⟨_, rfl, h1⟩

variable {mode : LengthMode}

mutual

theorem valTySub_val {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {T T' : Ty} {n : Nat}
    (h : ValTyFor mode P A Φ v T n) (hs : Ty.Sub T T') : ValTyFor mode P A Φ v T' n := by
  cases h with
  | scalar ho =>
    cases hs with
    | refl => exact ValTy.scalar ho
    | elem h1 =>
      cases h1 with
      | refl => exact ValTy.scalar ho
      | inst => cases v <;> exact ho.elim
      | row => cases v <;> exact ho.elim
  | list hl ht =>
    cases hs with
    | refl => exact ValTy.list hl ht
    | list h1 =>
      exact ValTy.list hl (fun t hm => valTySub_thunk (ht t hm) (Ty.Sub.elem h1))
  | keyedList hl hi hs' =>
    cases hs with
    | refl => exact ValTy.keyedList hl hi hs'
    | list h1 =>
      obtain ⟨b, rfl, hb⟩ := Elem.Sub.inst_right h1
      exact ValTy.keyedList hl hi (fun r hr => hb (hs' r hr))
  | keyed hl hd ho hi hs' hk =>
    cases hs with
    | refl => exact ValTy.keyed hl hd ho hi hs' hk
    | keyed h1 => exact ValTy.keyed hl hd ho hi (fun r hr => h1 (hs' r hr)) hk
    | keyedList h1 =>
      obtain ⟨b, rfl, hb⟩ := Elem.Sub.inst_right h1
      exact ValTy.keyedList hl hi (fun r hr => hb (hs' r hr))
  | inst hi hmem =>
    cases hs with
    | refl => exact ValTy.inst hi hmem
    | elem h1 =>
      cases h1 with
      | refl => exact ValTy.inst hi hmem
      | inst h2 => exact ValTy.inst hi (h2 hmem)
  | row hi hd hr =>
    cases hs with
    | refl => exact ValTy.row hi hd hr
    | elem h1 =>
      cases h1 with
      | refl => exact ValTy.row hi hd hr
      | row h2 => exact ValTy.inst hi (hd ▸ h2)

theorem valTySub_thunk {P : Program} {A : Annotations} {Φ : Frame} {t : Thunk} {T T' : Ty}
    {n : Nat} (h : ThunkTyFor mode P A Φ t T n) (hs : Ty.Sub T T') : ThunkTyFor mode P A Φ t T' n := by
  cases h with
  | ready h => exact ThunkTy.ready (valTySub_val h hs)
  | pending hf ho ht hl htr => exact ThunkTy.pending hf ho ht hl (Transports.sub htr hs)

end

theorem valTySub (mode : LengthMode) : ValTySub mode :=
  ⟨fun _ _ _ _ _ _ _ h hs => valTySub_val h hs, fun _ _ _ _ _ _ _ h hs => valTySub_thunk h hs⟩

end Lemma.Ir
