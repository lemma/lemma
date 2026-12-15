module
public import Proofs.Plan.PremisesAssemble
public import Proofs.Plan.PremisesFactor
public import Proofs.Plan.PremisesSize

/-! `derived_factors` and `size_ty`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

theorem PremSizeTy_spec (hDim : Decide.dim) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A)
    (m : Usize) (ml : Nat) (hm : NatRep m ml) :
    plan.premises.size_ty rp m ⦃ r => ∃ t, r = some t ∧ TyRep t (P.sizeTy ml) ⦄ := by
  obtain ⟨hP, hW, hA, _, hRep, _⟩ := id hI
  unfold plan.premises.size_ty
  have hlen : rp.measures.val.length = P.measures.length := hP.2.1.length_eq
  by_cases hlt : m < alloc.vec.Vec.len rp.measures
  · have hs : m.val < rp.measures.val.length := hlt
    simp only [hlt, ↓reduceIte]
    step as ⟨md, hmd⟩
    have hmd' : rp.measures.val[m.val]? = some md := by rw [hmd, List.getElem?_eq_getElem hs]
    obtain ⟨dd, hdd, hdr⟩ := PremForall₂_getElem?' hP.2.1 ml md (by rw [← hm.1]; exact hmd')
    cases md with
    | Own =>
      cases dd with
      | own =>
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, spec_ok]
        exact ⟨_, rfl, by simp [Program.sizeTy, hdd, TyRep, ElemRep]⟩
      | derived _ => simp [MeasureDeclRep] at hdr
    | Derived fs =>
      cases dd with
      | own => simp [MeasureDeclRep] at hdr
      | derived fl =>
        simp only [Std.bind_ok, ↓reduceIte]
        obtain ⟨o, ho, ho2⟩ := hDim rp ra P A m ml hI hm
        rw [ho]
        cases o with
        | none =>
          exfalso
          exact ho2 (hRep.2.2.2 ml)
        | some v =>
          simp only [Std.bind_ok, spec_ok]
          exact ⟨_, rfl, by simp [Program.sizeTy, hdd, TyRep, ElemRep, MeasRep]; exact ho2⟩
  · have hno : P.measures[ml]? = none := by
      apply List.getElem?_eq_none
      have : ¬ m.val < rp.measures.val.length := hlt
      have := hm.1
      omega
    simp only [hlt, ↓reduceIte, spec_ok]
    exact ⟨_, rfl, by simp [Program.sizeTy, hno, TyRep, ElemRep]⟩

end Lemma.Link
