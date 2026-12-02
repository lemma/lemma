module
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Nodup

/-! A table of the things that a set of things holds, in an order in which the parts of a thing
come before it, with no thing twice. -/

@[expose] public section

namespace Lemma.Link.Encode

/-- The things of `S`, without repeats, ordered by size: a part of a thing has a smaller size, so it
comes before it. -/
theorem exists_table {α : Type} [DecidableEq α] (parts : α → List α) (size : α → ℕ)
    (hs : ∀ a, ∀ p ∈ parts a, size p < size a) (S : List α) (hS : ∀ a ∈ S, ∀ p ∈ parts a, p ∈ S) :
    ∃ (es : List α) (idx : α → ℕ), es.Nodup ∧ es.length ≤ S.length ∧ (∀ a, a ∈ es ↔ a ∈ S) ∧
      (∀ a ∈ es, ∃ h : idx a < es.length, es[idx a] = a) ∧ (∀ i (h : i < es.length), idx es[i] = i) ∧
      ∀ a ∈ es, ∀ p ∈ parts a, idx p < idx a := by
  let le : α → α → Bool := fun a b => decide (size a ≤ size b)
  let s := S.mergeSort le
  have hsort : List.Pairwise (fun a b => le a b = true) s :=
    List.pairwise_mergeSort (by intro a b c; simp [le]; omega) (by intro a b; simp [le]; omega) S
  have hnd := List.nodup_dedup s
  refine ⟨s.dedup, fun a => s.dedup.idxOf a, hnd, ?_, ?_, ?_, ?_, ?_⟩
  · calc s.dedup.length ≤ s.length := (List.dedup_sublist s).length_le
      _ = S.length := (List.mergeSort_perm S le).length_eq
  · intro a
    rw [List.mem_dedup]
    exact List.mem_mergeSort
  · intro a ha
    exact ⟨List.idxOf_lt_length_of_mem ha, List.getElem_idxOf _⟩
  · intro i h
    exact List.Nodup.idxOf_getElem hnd i h
  · intro a ha p hp
    have hpw : List.Pairwise (fun a b => le a b = true) s.dedup := hsort.sublist (List.dedup_sublist s)
    have hpm : p ∈ s.dedup := by
      rw [List.mem_dedup, List.mem_mergeSort]
      exact hS a (List.mem_mergeSort.mp (List.mem_dedup.mp ha)) p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpm
    show s.dedup.idxOf s.dedup[j] < s.dedup.idxOf s.dedup[i]
    rw [List.Nodup.idxOf_getElem hnd, List.Nodup.idxOf_getElem hnd]
    by_contra hge
    push Not at hge
    have hlt := hs _ _ hp
    rcases Nat.lt_or_ge i j with hij | hji
    · have := (List.pairwise_iff_getElem.mp hpw) i j hi hj hij
      simp only [le, decide_eq_true_eq] at this
      omega
    · have : i = j := by omega
      subst this
      omega

end Lemma.Link.Encode
