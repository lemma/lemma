module
public import Proofs.Plan.TypesOp1

/-! The sum, the difference and the multiple of dimensions of `op_type`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Tt_rep_comb {A B out : List (Usize × I64)} {dA dB : Dimension} {s : Bool}
    (hA : DimListRep A dA) (hB : DimListRep B dB) (hs : DimShape out)
    (hd : dimOf out = dA + sgn s • dB) : DimListRep out (dA + sgn s • dB) := by
  rw [Tt_dimRep_iff]
  refine ⟨hs, fun p hp => ?_, hd.symm⟩
  have h1 : (dA + sgn s • dB) p.1.val = p.2.val := by
    rw [← hd]; exact Lemma.Proofs.dimOf_mem hs hp
  have h2 : p.2.val ≠ 0 := hs.2 p hp
  by_cases hA' : dA p.1.val = 0
  · have : dB p.1.val ≠ 0 := by
      intro hB0
      apply h2
      rw [← h1]; simp [hA', hB0]
    obtain ⟨q, hq, hqk⟩ := (Tt_dim_support hB _).mp (Finsupp.mem_support_iff.mpr this)
    rw [← hqk]; exact (hB.2.1 q hq).1
  · obtain ⟨q, hq, hqk⟩ := (Tt_dim_support hA _).mp (Finsupp.mem_support_iff.mpr hA')
    rw [← hqk]; exact (hA.2.1 q hq).1

theorem Tt_rep_scale {A out : List (Usize × I64)} {dA : Dimension} {k : Int}
    (hA : DimListRep A dA) (hs : DimShape out) (hd : dimOf out = k • dA) :
    DimListRep out (k • dA) := by
  rw [Tt_dimRep_iff]
  refine ⟨hs, fun p hp => ?_, hd.symm⟩
  have h1 : (k • dA) p.1.val = p.2.val := by
    rw [← hd]; exact Lemma.Proofs.dimOf_mem hs hp
  have h2 : p.2.val ≠ 0 := hs.2 p hp
  have : dA p.1.val ≠ 0 := by
    intro h0; apply h2; rw [← h1]; simp [h0]
  obtain ⟨q, hq, hqk⟩ := (Tt_dim_support hA _).mp (Finsupp.mem_support_iff.mpr this)
  rw [← hqk]; exact (hA.2.1 q hq).1

theorem Tt_opres_ofDim {D : Dimension} {r : Option ir.syntax.Elem}
    (h : match r with
      | some e => ElemRep e (Elem.ofDim D)
      | none => ¬ D.Fits64) : Tt_OpRes (some (Elem.ofDim D)) r := by
  cases r with
  | some e => exact ⟨_, h, rfl⟩
  | none =>
    right
    intro E hE
    have hD : D ≠ 0 := fun h0 => h (by rw [h0]; intro m; simp)
    simp only [Elem.ofDim, hD, ↓reduceIte, Option.some.injEq] at hE
    exact ⟨D, hE.symm, h⟩

/-- The sum or the difference of two dimensions as `op_type` makes it. -/
theorem Tt_comb_res (a b : alloc.vec.Vec (Usize × I64)) (dA dB : Dimension)
    (ha : DimListRep a.val dA) (hb : DimListRep b.val dB) (sign : I128) (s : Bool)
    (hsign : sign.val = sgn s) :
    (do
      let o2 ← plan.types.dim_combine (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b) sign (alloc.vec.Vec.new (Usize × I64))
      let o ← plan.types.of_dim_opt o2
      ok (.Ok o,()) : CopyTrace.Call (Option ir.syntax.Elem) Unit) ⦃ r => checkedType (some (Elem.ofDim (dA + sgn s • dB))) r ⦄ := by
  have h1 := Tt_dim_length ha
  have h2 := Tt_dim_length hb
  obtain ⟨hsa, hka, hda⟩ := Tt_dimRep_iff.mp ha
  obtain ⟨hsb, hkb, hdb⟩ := Tt_dimRep_iff.mp hb
  have hdA : DimShape (alloc.vec.Vec.deref a).val := by simpa [alloc.vec.Vec.deref] using hsa
  have hdB : DimShape (alloc.vec.Vec.deref b).val := by simpa [alloc.vec.Vec.deref] using hsb
  have hlen : (alloc.vec.Vec.deref a).val.length + (alloc.vec.Vec.deref b).val.length < Usize.max := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]; have := measureLimit_twice; omega
  step with Tt_dim_combine (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b) sign s hsign hdA hdB
    hlen as ⟨o2, ho⟩
  cases o2 with
  | none =>
    simp only [plan.types.of_dim_opt, bind_ok, spec_ok, checkedType]
    apply Tt_opres_ofDim
    simpa [alloc.vec.Vec.deref, hda, hdb] using ho
  | some v =>
    simp only [plan.types.of_dim_opt]
    obtain ⟨hs, hd⟩ := ho
    have hrep : DimListRep v.val (dA + sgn s • dB) := by
      apply Tt_rep_comb ha hb hs
      simpa [alloc.vec.Vec.deref, hda, hdb] using hd
    step with Tt_of_dim v _ hrep as ⟨e, he⟩
    simp only [checkedType]
    apply Tt_opres_ofDim
    exact he

end Lemma.Link
