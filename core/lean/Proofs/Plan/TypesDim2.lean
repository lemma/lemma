module
public import Proofs.Plan.TypesDim1

/-! Package PT-T: the pure facts of the merge of two dimensions by `dim_combine`: what has been read
is below what is left (`Tt_Sep`), and the exponent of the measure that is being merged. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- What has been read of two lists is below what is left of them. -/
def Tt_Sep (A B : List (Usize × I64)) (i j : Nat) : Prop :=
  ∀ p, (p ∈ A.take i ∨ p ∈ B.take j) → ∀ q, (q ∈ A.drop i ∨ q ∈ B.drop j) → p.1.val < q.1.val

theorem Tt_Sep.start (A B : List (Usize × I64)) : Tt_Sep A B 0 0 := by
  intro p hp; simp at hp

theorem Tt_Sep.stepA {A B : List (Usize × I64)} {i j : Nat} (hA : DimShape A) (h : Tt_Sep A B i j)
    (hi : i < A.length) (hc : ∀ q ∈ B.drop j, A[i].1.val < q.1.val) :
    Tt_Sep A B (i + 1) j := by
  intro p hp q hq
  rw [List.take_succ_eq_append_getElem hi] at hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hq with hq | hq
  · have hq' := mem_drop_succ hi hq
    rcases hp with (hp | hp) | hp
    · exact h p (Or.inl hp) q (Or.inl hq')
    · rw [hp]; exact hA.lt_drop hi hq
    · exact h p (Or.inr hp) q (Or.inl hq')
  · rcases hp with (hp | hp) | hp
    · exact h p (Or.inl hp) q (Or.inr hq)
    · rw [hp]; exact hc q hq
    · exact h p (Or.inr hp) q (Or.inr hq)

theorem Tt_Sep.stepB {A B : List (Usize × I64)} {i j : Nat} (hB : DimShape B) (h : Tt_Sep A B i j)
    (hj : j < B.length) (hc : ∀ q ∈ A.drop i, B[j].1.val < q.1.val) :
    Tt_Sep A B i (j + 1) := by
  intro p hp q hq
  rw [List.take_succ_eq_append_getElem hj] at hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hq with hq | hq
  · rcases hp with hp | hp | hp
    · exact h p (Or.inl hp) q (Or.inl hq)
    · exact h p (Or.inr hp) q (Or.inl hq)
    · rw [hp]; exact hc q hq
  · have hq' := mem_drop_succ hj hq
    rcases hp with hp | hp | hp
    · exact h p (Or.inl hp) q (Or.inr hq')
    · exact h p (Or.inr hp) q (Or.inr hq')
    · rw [hp]; exact hB.lt_drop hj hq

theorem Tt_Sep.stepAB {A B : List (Usize × I64)} {i j : Nat} (hA : DimShape A) (hB : DimShape B)
    (h : Tt_Sep A B i j) (hi : i < A.length) (hj : j < B.length)
    (hk : A[i].1.val = B[j].1.val) : Tt_Sep A B (i + 1) (j + 1) := by
  intro p hp q hq
  rw [List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem hj] at hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hq with hq | hq
  · have hq' := mem_drop_succ hi hq
    rcases hp with (hp | hp) | (hp | hp)
    · exact h p (Or.inl hp) q (Or.inl hq')
    · rw [hp]; exact hA.lt_drop hi hq
    · exact h p (Or.inr hp) q (Or.inl hq')
    · rw [hp, ← hk]; exact hA.lt_drop hi hq
  · have hq' := mem_drop_succ hj hq
    rcases hp with (hp | hp) | (hp | hp)
    · exact h p (Or.inl hp) q (Or.inr hq')
    · rw [hp, hk]; exact hB.lt_drop hj hq
    · exact h p (Or.inr hp) q (Or.inr hq')
    · rw [hp]; exact hB.lt_drop hj hq

/-- The exponent of a measure of a shaped list. -/
theorem Tt_dimOf_mem {L : List (Usize × I64)} (h : DimShape L) {p : Usize × I64} (hp : p ∈ L) :
    dimOf L p.1.val = p.2.val := by
  rw [Tt_dimOf_apply h]
  unfold Tt_val
  rw [Tt_find_self (fun q => q.1.val) L p (List.pairwise_map.mpr h.1) hp]
  simp

theorem Tt_dimOf_notin {L : List (Usize × I64)} (h : DimShape L) {m : Nat}
    (hm : ∀ q ∈ L, q.1.val ≠ m) : dimOf L m = 0 := by
  rw [Tt_dimOf_apply h]
  unfold Tt_val
  have : L.find? (fun q => q.1.val == m) = none := by
    rw [List.find?_eq_none]; intro q hq; simpa using hm q hq
  simp [this]

/-- The exponent of the measure that is merged next, when only the first list has it. -/
theorem Tt_D_onlyA {A B : List (Usize × I64)} {i j : Nat} (hB : DimShape B) (hA : DimShape A)
    (h : Tt_Sep A B i j) (hi : i < A.length) (hc : ∀ q ∈ B.drop j, A[i].1.val < q.1.val) :
    dimOf B A[i].1.val = 0 ∧ dimOf A A[i].1.val = A[i].2.val := by
  refine ⟨Tt_dimOf_notin hB (fun q hq => ?_), Tt_dimOf_mem hA (List.getElem_mem hi)⟩
  have hmem : A[i] ∈ A.drop i := by rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self
  rw [← List.take_append_drop j B] at hq
  rcases List.mem_append.mp hq with hq | hq
  · have := h q (Or.inr hq) A[i] (Or.inl hmem)
    omega
  · have := hc q hq; omega

theorem Tt_D_onlyB {A B : List (Usize × I64)} {i j : Nat} (hB : DimShape B) (hA : DimShape A)
    (h : Tt_Sep A B i j) (hj : j < B.length) (hc : ∀ q ∈ A.drop i, B[j].1.val < q.1.val) :
    dimOf A B[j].1.val = 0 ∧ dimOf B B[j].1.val = B[j].2.val := by
  refine ⟨Tt_dimOf_notin hA (fun q hq => ?_), Tt_dimOf_mem hB (List.getElem_mem hj)⟩
  have hmem : B[j] ∈ B.drop j := by rw [List.drop_eq_getElem_cons hj]; exact List.mem_cons_self
  rw [← List.take_append_drop i A] at hq
  rcases List.mem_append.mp hq with hq | hq
  · have := h q (Or.inl hq) B[j] (Or.inr hmem)
    omega
  · have := hc q hq; omega

end Lemma.Link
