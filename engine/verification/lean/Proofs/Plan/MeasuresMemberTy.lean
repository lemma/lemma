module
public import Specification.Link.Plan
public import Proofs.Plan.Pl2Base
public import Proofs.Plan.OccAnn
public import Proofs.Plan.MeasuresShapeParts

/-! `member_ty` of `engine/src/core/plan/measures.rs`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- `member_ty` is `Program.memberTy`. -/
theorem lm_member_ty (rp : ir.program.Program) (P : Program) (hP : ProgramRep rp P)
    (d label : Usize) (dl l : Nat) (hd : NatRep d dl) (hl : NatRep label l) :
    plan.measures.member_ty rp d label ⦃ r => match r with
      | none => P.memberTy dl l = none
      | some t => ∃ T, TyRep t T ∧ P.memberTy dl l = some T ⦄ := by
  unfold plan.measures.member_ty
  by_cases hlt : d < alloc.vec.Vec.len rp.definitions
  · simp only [hlt, ↓reduceIte]
    have hlt' : d.val < rp.definitions.val.length := (vec_len_lt rp.definitions d).mp hlt
    have hlen := hP.1.length_eq
    have hdP : dl < P.definitions.length := by rw [← hd.1]; omega
    obtain ⟨D, hD⟩ : ∃ D, P.definitions[dl]? = some D := ⟨P.definitions[dl], by simp [hdP]⟩
    obtain ⟨rd, hrd, hdr⟩ := forall₂_getElem?' hP.1 (i := dl) (b := D) hD
    have hrd' : rp.definitions.val[d.val]? = some rd := by rw [hd.1]; exact hrd
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd']
    simp only [bind_ok]
    step with Meas.find_member_rep hdr label as ⟨o, ho⟩
    cases o with
    | none =>
      have : D.member l = none := by rw [← hl.1]; exact ho
      simp [Program.memberTy, hD, this]
    | some k =>
      obtain ⟨mr, md, hmr, hmd, hrep⟩ := ho
      simp only []
      rw [vec_idx k hmr]
      simp only [bind_ok]
      have : D.member l = some md := by rw [← hl.1]; exact hmd
      rw [spec_ok]
      exact ⟨md.ty, hrep.2.1, by simp [Program.memberTy, hD, this]⟩
  · simp only [hlt, ↓reduceIte, spec_ok]
    have hlen := hP.1.length_eq
    have : ¬ d.val < rp.definitions.val.length := fun h => hlt ((vec_len_lt rp.definitions d).mpr h)
    have : P.definitions[dl]? = none := by
      apply List.getElem?_eq_none; rw [← hd.1]; omega
    simp [Program.memberTy, this]

end Lemma.Link
