module
public import Proofs.Plan.TypesDim4
public import Proofs.Plan.TypesDim5

/-! The invariant of the loop of `dim_combine` after a step. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Tt_inv_A {A B out : List (Usize × I64)} {s : Bool} {i j : Nat} (hA : DimShape A)
    (hB : DimShape B) (hI : Tt_DInv A B s out true i j) (hi : i < A.length)
    (hc : B.length ≤ j ∨ ∃ hj : j < B.length, A[i].1.val < B[j].1.val) {e : I64} {u : Usize}
    (hu : A[i].1 = u) (he : e.val = A[i].2.val) :
    Tt_DInv A B s (out ++ [(u, e)]) true (i + 1) j := by
  obtain ⟨h1, h2, hsep, hm⟩ := hI
  have hI2 : MergeInv s A B out i j := by
    rcases hm with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (by simp)
  have hc' : ∀ q ∈ B.drop j, A[i].1.val < q.1.val := by
    intro q hq
    rcases hc with hc | ⟨hj, hlt⟩
    · rw [List.drop_of_length_le hc] at hq; simp at hq
    · rcases mem_drop_cases hj hq with rfl | hq
      · exact hlt
      · exact hlt.trans (hB.lt_drop hj hq)
  have hst := MergeInv.stepA hA hB hI2 hi hc
  have hAe : (u, e) = A[i] :=
    Prod.ext hu.symm (IScalar.eq_of_val_eq he)
  refine ⟨by omega, h2, Tt_Sep.stepA hA hsep hi hc', Or.inl ⟨rfl, ?_⟩⟩
  rw [hAe]; exact hst

theorem Tt_inv_B {A B out : List (Usize × I64)} {s : Bool} {i j : Nat} (hA : DimShape A)
    (hB : DimShape B) (hI : Tt_DInv A B s out true i j) (hj : j < B.length)
    (hc : A.length ≤ i ∨ ∃ hi : i < A.length, B[j].1.val < A[i].1.val) {e : I64} {u : Usize}
    (hu : u.val = B[j].1.val) (he : e.val = sgn s * B[j].2.val) :
    Tt_DInv A B s (out ++ [(u, e)]) true i (j + 1) := by
  obtain ⟨h1, h2, hsep, hm⟩ := hI
  have hI2 : MergeInv s A B out i j := by
    rcases hm with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (by simp)
  have hc' : ∀ q ∈ A.drop i, B[j].1.val < q.1.val := by
    intro q hq
    rcases hc with hc | ⟨hi, hlt⟩
    · rw [List.drop_of_length_le hc] at hq; simp at hq
    · rcases mem_drop_cases hi hq with rfl | hq
      · exact hlt
      · exact hlt.trans (hA.lt_drop hi hq)
  exact ⟨h1, by omega, Tt_Sep.stepB hB hsep hj hc', Or.inl ⟨rfl,
    MergeInv.stepB hA hB hI2 hj hc e u hu he⟩⟩

theorem Tt_inv_AB {A B out out' : List (Usize × I64)} {s : Bool} {i j : Nat} (hA : DimShape A)
    (hB : DimShape B) (hI : Tt_DInv A B s out true i j) (hi : i < A.length)
    (hj : j < B.length) (hk : A[i].1.val = B[j].1.val) (t : ℤ)
    (ht : t = A[i].2.val + sgn s * B[j].2.val)
    (hout : (t = 0 ∧ out' = out) ∨ ∃ e : I64, e.val = t ∧ t ≠ 0 ∧ out' = out ++ [(A[i].1, e)]) :
    Tt_DInv A B s out' true (i + 1) (j + 1) := by
  obtain ⟨h1, h2, hsep, hm⟩ := hI
  have hI2 : MergeInv s A B out i j := by
    rcases hm with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (by simp)
  exact ⟨hi, hj, Tt_Sep.stepAB hA hB hsep hi hj hk, Or.inl ⟨rfl,
    MergeInv.stepC hA hB hI2 hi hj hk t ht hout⟩⟩

theorem Tt_inv_fail_B {A B out : List (Usize × I64)} {s : Bool} {i j : Nat} (hA : DimShape A)
    (hB : DimShape B) (hI : Tt_DInv A B s out true i j) (hj : j < B.length)
    (hc : A.length ≤ i ∨ ∃ hi : i < A.length, B[j].1.val < A[i].1.val)
    (hn : ¬ (-(2 : Int) ^ 63 ≤ sgn s * B[j].2.val ∧ sgn s * B[j].2.val < 2 ^ 63)) :
    Tt_DInv A B s out false i (j + 1) := by
  obtain ⟨h1, h2, hsep, hm⟩ := hI
  have hc' : ∀ q ∈ A.drop i, B[j].1.val < q.1.val := by
    intro q hq
    rcases hc with hc | ⟨hi, hlt⟩
    · rw [List.drop_of_length_le hc] at hq; simp at hq
    · rcases mem_drop_cases hi hq with rfl | hq
      · exact hlt
      · exact hlt.trans (hA.lt_drop hi hq)
  refine ⟨h1, by omega, Tt_Sep.stepB hB hsep hj hc', Or.inr ⟨rfl, ?_⟩⟩
  obtain ⟨hz, hv⟩ := Tt_D_onlyB hB hA hsep hj hc'
  apply Tt_notFits (m := B[j].1.val)
  rw [Tt_Dval, hz, hv]
  simpa using hn

theorem Tt_inv_fail_AB {A B out : List (Usize × I64)} {s : Bool} {i j : Nat} (hA : DimShape A)
    (hB : DimShape B) (hI : Tt_DInv A B s out true i j) (hi : i < A.length)
    (hj : j < B.length) (hk : A[i].1.val = B[j].1.val)
    (hn : ¬ (-(2 : Int) ^ 63 ≤ A[i].2.val + sgn s * B[j].2.val ∧
      A[i].2.val + sgn s * B[j].2.val < 2 ^ 63)) :
    Tt_DInv A B s out false (i + 1) (j + 1) := by
  obtain ⟨h1, h2, hsep, hm⟩ := hI
  refine ⟨hi, hj, Tt_Sep.stepAB hA hB hsep hi hj hk, Or.inr ⟨rfl, ?_⟩⟩
  apply Tt_notFits (m := A[i].1.val)
  rw [Tt_Dval, Lemma.Proofs.dimOf_mem hA (List.getElem_mem hi), hk, Lemma.Proofs.dimOf_mem hB (List.getElem_mem hj)]
  exact hn

end Lemma.Link
