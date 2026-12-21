module
public import Proofs.Plan.PremisesOpen
public import Mathlib.Data.List.Perm.Subperm

/-! A unit has the declared factors precisely when their multiplicities agree. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

theorem perm_of_unit_counts {α : Type} [DecidableEq α] (a b : List α) :
    a.Perm b ↔ a.length = b.length ∧ ∀ x ∈ a, a.count x = b.count x := by
  constructor
  · intro h
    exact ⟨h.length_eq, fun x _ => h.count_eq x⟩
  · rintro ⟨len, counts⟩
    have sub : a.Subperm b := by
      apply List.subperm_iff_count.mpr
      intro x
      by_cases mem : x ∈ a
      · exact le_of_eq (counts x mem)
      · rw [List.count_eq_zero_of_not_mem mem]
        exact Nat.zero_le _
    obtain ⟨l, perm, incl⟩ := sub
    rw [incl.eq_of_length (perm.length_eq.trans len)] at perm
    exact perm.symm

attribute [local instance high] instBEqOfDecidableEq

def factorPair (f : ir.program.Factor) : Usize × I64 := (f.measure, f.exponent)

theorem count_next_pair {a : List (Usize × I64)} {i : Nat} (hi : i < a.length)
    (m : Usize) (e : I64) :
    (a.take (i + 1)).count (m,e) = (a.take i).count (m,e) +
      if a[i].1 = m ∧ a[i].2 = e then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.count_append, List.count_singleton, beq_iff_eq, Prod.ext_iff]

theorem counts_until {α : Type} [DecidableEq α] (a b : List α) (i : Nat) (h : i < a.length) :
    (∀ x ∈ a.take (i + 1), a.count x = b.count x) ↔
      (∀ x ∈ a.take i, a.count x = b.count x) ∧ a.count a[i] = b.count a[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp only [Option.toList_some, List.forall_mem_append, List.mem_singleton, forall_eq]

theorem count_pair_step (a : List (Usize × I64)) (j : Usize)
    (bound : a.length ≤ Usize.max) (inside : j.val < a.length)
    (m : Usize) (e : I64) (n : Usize) (hn : n.val = (a.take j.val).count (m,e)) :
    (if a[j.val].1 = m then
       if a[j.val].2 = e then n + 1#usize else ok n
     else ok n) ⦃ r => r.val = (a.take (j.val + 1)).count (m,e) ⦄ := by
  rw [count_next_pair inside]
  have count : n.val ≤ j.val := by
    rw [hn]
    exact List.count_le_length.trans (by simp)
  by_cases hm : a[j.val].1 = m
  · by_cases he : a[j.val].2 = e
    · simp only [hm, he, ↓reduceIte, and_self]
      step as ⟨r, hr⟩
      omega
    · simp [hm, he, hn]
  · simp [hm, hn]

theorem same_count_loop_spec (a : Slice ir.program.Factor) (b : Slice (Usize × I64))
    (m : Usize) (e : I64) (len : a.val.length = b.val.length) :
    plan.premises.same_count_loop a b m e 0#usize 0#usize 0#usize ⦃ r =>
      r.1.val = (a.val.map factorPair).count (m,e) ∧ r.2.val = b.val.count (m,e) ⦄ := by
  let pairs := a.val.map factorPair
  have plen : pairs.length = a.val.length := List.length_map _
  unfold plan.premises.same_count_loop plan.premises.same_count_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × Usize × Usize) => a.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ a.val.length ∧
      q.1.val = (pairs.take q.2.2.val).count (m,e) ∧
      q.2.1.val = (b.val.take q.2.2.val).count (m,e))
  · rintro ⟨actual, expected, j⟩ ⟨hj, ha, hb⟩
    simp only at hj ha hb ⊢
    by_cases inside : j < a.len
    · have hja : j.val < a.val.length := inside
      have hjb : j.val < b.val.length := by omega
      have hjp : j.val < pairs.length := by omega
      have stepA := count_pair_step pairs j (by rw [plen]; exact a.property) hjp m e actual ha
      have stepB := count_pair_step b.val j b.property hjb m e expected hb
      simp only [pairs, List.getElem_map, factorPair] at stepA
      simp only [inside, ↓reduceIte]
      step as ⟨x, hx⟩
      rw [hx]
      step with stepA as ⟨nextA, na⟩
      step as ⟨y, z, hy⟩
      rw [← hy] at stepB
      step with stepB as ⟨nextB, nb⟩
      step as ⟨j', hj'⟩
      rw [hj']
      exact ⟨by omega, na, nb, by omega⟩
    · have endA : j.val = a.val.length := by
        have : ¬ j.val < a.val.length := inside
        omega
      rw [show j.val = pairs.length by omega, List.take_length] at ha
      rw [endA, len, List.take_length] at hb
      simp only [inside, ↓reduceIte, spec_ok]
      exact ⟨ha,hb⟩
  · simp

theorem same_count_spec (a : Slice ir.program.Factor) (b : Slice (Usize × I64))
    (m : Usize) (e : I64) (len : a.val.length = b.val.length) :
    plan.premises.same_count a b m e ⦃ r =>
      r = true ↔ (a.val.map factorPair).count (m,e) = b.val.count (m,e) ⦄ := by
  unfold plan.premises.same_count
  step with same_count_loop_spec a b m e len as ⟨actual, expected, ha, hb⟩
  simp only [decide_eq_true_eq, ← ha, ← hb]
  exact ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩

theorem PremPermutation_spec (a : Slice ir.program.Factor) (b : Slice (Usize × I64)) :
    plan.premises.permutation a b ⦃ r => r = true ↔ (a.val.map factorPair).Perm b.val ⦄ := by
  let pairs := a.val.map factorPair
  have plen : pairs.length = a.val.length := List.length_map _
  unfold plan.premises.permutation plan.premises.permutation_loop plan.premises.permutation_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => a.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ a.val.length ∧ (q.1 = true ↔
      pairs.length = b.val.length ∧ ∀ x ∈ pairs.take q.2.val, pairs.count x = b.val.count x))
  · rintro ⟨ok1, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    by_cases valid : ok1 = true
    · obtain ⟨len, prev⟩ := h.mp valid
      by_cases inside : i < a.len
      · have hai : i.val < a.val.length := inside
        have hpi : i.val < pairs.length := by omega
        simp only [valid, inside, ↓reduceIte]
        step as ⟨x, hx⟩
        step with same_count_spec a b x.measure x.exponent (plen.symm.trans len) as ⟨equal, heq⟩
        step as ⟨next, hn⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hn, counts_until pairs b.val i.val hpi, heq]
        rw [and_iff_right len, and_iff_right prev]
        simp only [hx, pairs, List.getElem_map, factorPair]
      · have last : i.val = pairs.length := by
          have : ¬ i.val < a.val.length := inside
          omega
        rw [last, List.take_length] at prev
        simp only [valid, inside, ↓reduceIte, spec_ok, true_iff]
        exact (perm_of_unit_counts pairs b.val).mpr ⟨len, prev⟩
    · simp only [valid, Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
      intro perm
      exact valid (h.mpr ⟨perm.length_eq, fun x _ => perm.count_eq x⟩)
  · have same : a.len = b.len ↔ a.val.length = b.val.length := by
      constructor
      · intro h; simpa [Slice.len] using congrArg UScalar.val h
      · intro h; exact UScalar.eq_of_val_eq (by simpa [Slice.len] using h)
    simp [plen, same]

end Lemma.Link
