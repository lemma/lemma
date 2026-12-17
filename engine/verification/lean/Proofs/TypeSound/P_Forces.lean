module
public import Proofs.TypeSound.Spec

/-! Forcing a thunk of a type gives an outcome of that type. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem Ty.Sub.notSeq {T' T : Ty} (hs : Ty.Sub T' T) (h : ¬ T'.IsSeq) : ¬ T.IsSeq := by
  cases hs with
  | refl => exact h
  | elem _ => exact id
  | list _ => exact fun _ => h trivial
  | keyed _ => exact fun _ => h trivial
  | keyedList _ => exact fun _ => h trivial

variable {mode : LengthMode}

theorem ValTyFor.anyLength {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {T : Ty}
    {m n : Nat} (h : ValTyFor mode P A Φ v T m) (hq : ¬ T.IsSeq) : ValTyFor mode P A Φ v T n := by
  cases h with
  | scalar ho => exact ValTy.scalar ho
  | list _ _ => exact absurd trivial hq
  | keyed _ _ _ _ _ _ => exact absurd trivial hq
  | keyedList _ _ _ => exact absurd trivial hq
  | inst hi hs => exact ValTy.inst hi hs
  | row hi hd hr => exact ValTy.row hi hd hr

/-- Transport of an outcome of type `T'` at `Φ'` within `a` to type `T` at `Φ` within `n`. -/
theorem OutcomeTy.transport (hS : ValTySub mode) (hM : ValTyMono mode) (hF : ValTyFrame mode)
    {P : Program} {A : Annotations} {Φ Φ' : Frame} {T' T : Ty} {m n : Nat} {o : Outcome}
    (htr : Transports Φ' Φ T' T) (hl : T'.IsSeq → mode.fits m n) (h : OutcomeTyFor mode P A Φ' T' m o) :
    OutcomeTyFor mode P A Φ T n o := by
  cases o with
  | violation _ _ => trivial
  | val v =>
    have h1 : ValTyFor mode P A Φ' v T m := hS.1 P A Φ' v T' T m h htr.1
    have h2 : ValTyFor mode P A Φ v T m := by
      refine hF.1 P A Φ' Φ v T m ?_ h1
      by_cases hx : ∃ D, T = .elem (.row D) ∨ T = .list (.row D)
      · exact Or.inl (htr.2 hx)
      · exact Or.inr hx
    by_cases hq : T'.IsSeq
    · exact hM.1 P A Φ v T m n h2 (hl hq)
    · exact h2.anyLength (htr.1.notSeq hq)

/-- Forcing a thunk of a type gives an outcome of that type. -/
theorem forcesTyped (hS : ValTySub mode) (hM : ValTyMono mode) (hF : ValTyFrame mode) : ForcesTyped mode := by
  intro c A Mi Φ t T n rs o hsd hf ht
  cases hf with
  | ready =>
    cases ht with
    | ready h => exact h
  | @pending e Φ' _ h =>
    cases ht with
    | pending hf' ho ht' hl htr =>
      exact OutcomeTy.transport hS hM hF htr hl (hsd _ _ h _ _ _ _ _ hf' ho ht')

end Lemma.Ir
