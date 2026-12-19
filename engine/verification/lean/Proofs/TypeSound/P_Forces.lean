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

/-- Transport of an outcome of type `T'` at `Φ'` to type `T` at `Φ`. -/
theorem OutcomeTy.transport (hS : ValTySub) (hF : ValTyFrame)
    {P : Program} {A : Annotations} {Φ Φ' : Frame} {T' T : Ty} {o : Outcome}
    (htr : Transports Φ' Φ T' T) (h : OutcomeTy P A Φ' T' o) :
    OutcomeTy P A Φ T o := by
  cases o with
  | violation _ _ => trivial
  | val v =>
    have h1 : ValTy P A Φ' v T := hS.1 P A Φ' v T' T h htr.1
    refine hF.1 P A Φ' Φ v T ?_ h1
    by_cases hx : ∃ D, T = .elem (.row D) ∨ T = .list (.row D)
    · exact Or.inl (htr.2 hx)
    · exact Or.inr hx

/-- Forcing a thunk of a type gives an outcome of that type. -/
theorem forcesTyped (hS : ValTySub) (hF : ValTyFrame) : ForcesTyped := by
  intro c A Mi Φ t T rs o hsd hf ht
  cases hf with
  | ready =>
    cases ht with
    | ready h => exact h
  | @pending e Φ' _ h =>
    cases ht with
    | pending hf' ho ht' htr =>
      exact OutcomeTy.transport hS hF htr (hsd _ _ h _ _ _ _ hf' ho ht')

end Lemma.Ir
