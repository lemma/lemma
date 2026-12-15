module
public import Proofs.Plan.TypesSets

/-! Package PT-T: `union_sets` of `engine/src/core/plan/types.rs` (`TypesUnionSets`): the merge of two
sorted sets, by the invariant that the output is the sorted union of what has been read, below
everything that is left. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The invariant of the merge, on the values: `O` is sorted, is the values read so far of `A` (the
first `i`) and `B` (the first `j`), and is below everything that is left. -/
def Tt_UInv (A B O : List Nat) (i j : Nat) : Prop :=
  O.Pairwise (· < ·) ∧
  (∀ x : Nat, x ∈ O ↔ ((∃ k, k < i ∧ A[k]? = some x) ∨ (∃ l, l < j ∧ B[l]? = some x))) ∧
  (∀ x ∈ O, (∀ k y : Nat, i ≤ k → A[k]? = some y → x < y) ∧
      (∀ l y : Nat, j ≤ l → B[l]? = some y → x < y))

theorem Tt_sorted {A : List Nat} (h : A.Pairwise (· < ·)) :
    ∀ k l y z : Nat, k < l → A[k]? = some y → A[l]? = some z → y < z := by
  intro k l y z hkl hy hz
  have hk : k < A.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hy; simp at hy
  have hl : l < A.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hz; simp at hz
  rw [List.getElem?_eq_getElem hk] at hy
  rw [List.getElem?_eq_getElem hl] at hz
  have := List.pairwise_iff_getElem.mp h k l hk hl hkl
  rw [Option.some.inj hy, Option.some.inj hz] at this
  exact this

theorem Tt_sorted_le {A : List Nat} (h : A.Pairwise (· < ·)) :
    ∀ k l y z : Nat, k ≤ l → A[k]? = some y → A[l]? = some z → y ≤ z := by
  intro k l y z hkl hy hz
  rcases Nat.lt_or_eq_of_le hkl with h1 | rfl
  · exact (Tt_sorted h k l y z h1 hy hz).le
  · rw [hy] at hz; exact (Option.some.inj hz).le

theorem Tt_ustep {A B O : List Nat} {i j i' j' x : Nat} (h : Tt_UInv A B O i j) (hi : i ≤ i')
    (hj : j ≤ j')
    (hx : (∃ k, i ≤ k ∧ k < i' ∧ A[k]? = some x) ∨ (∃ l, j ≤ l ∧ l < j' ∧ B[l]? = some x))
    (hadv : (∀ k : Nat, i ≤ k → k < i' → A[k]? = some x) ∧
      (∀ l : Nat, j ≤ l → l < j' → B[l]? = some x))
    (hrest : (∀ k y : Nat, i' ≤ k → A[k]? = some y → x < y) ∧
      (∀ l y : Nat, j' ≤ l → B[l]? = some y → x < y)) :
    Tt_UInv A B (O ++ [x]) i' j' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨h1, by simp, ?_⟩
    intro y hy z hz
    simp only [List.mem_singleton] at hz
    rw [hz]
    obtain ⟨hA, hB⟩ := h3 y hy
    rcases hx with ⟨k, hk1, _, hk3⟩ | ⟨l, hl1, _, hl3⟩
    · exact hA k x hk1 hk3
    · exact hB l x hl1 hl3
  · intro z
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (hz | hzx)
      · rcases (h2 z).mp hz with ⟨k, hk, hk'⟩ | ⟨l, hl, hl'⟩
        · exact Or.inl ⟨k, by omega, hk'⟩
        · exact Or.inr ⟨l, by omega, hl'⟩
      · rw [hzx]
        rcases hx with ⟨k, _, hk2, hk3⟩ | ⟨l, _, hl2, hl3⟩
        · exact Or.inl ⟨k, hk2, hk3⟩
        · exact Or.inr ⟨l, hl2, hl3⟩
    · rintro (⟨k, hk, hk'⟩ | ⟨l, hl, hl'⟩)
      · by_cases hki : k < i
        · exact Or.inl ((h2 z).mpr (Or.inl ⟨k, hki, hk'⟩))
        · right; have := hadv.1 k (by omega) hk; rw [hk'] at this; exact (Option.some.inj this)
      · by_cases hlj : l < j
        · exact Or.inl ((h2 z).mpr (Or.inr ⟨l, hlj, hl'⟩))
        · right; have := hadv.2 l (by omega) hl; rw [hl'] at this; exact (Option.some.inj this)
  · intro z hz
    simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | hzx
    · obtain ⟨hA, hB⟩ := h3 z hz
      exact ⟨fun k y hk hy => hA k y (by omega) hy, fun l y hl hy => hB l y (by omega) hy⟩
    · rw [hzx]; exact hrest

theorem Tt_lt_len {A : List Nat} {k y : Nat} (h : A[k]? = some y) : k < A.length := by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

theorem Tt_case_a {A B O : List Nat} {i j x : Nat} (h : Tt_UInv A B O i j)
    (hAs : A.Pairwise (· < ·)) (hx : A[i]? = some x)
    (hB : ∀ l y : Nat, j ≤ l → B[l]? = some y → x < y) :
    Tt_UInv A B (O ++ [x]) (i + 1) j := by
  refine Tt_ustep h (by omega) (by omega) (Or.inl ⟨i, by omega, by omega, hx⟩) ⟨?_, ?_⟩ ⟨?_, hB⟩
  · intro k hk1 hk2
    have : k = i := by omega
    rw [this]; exact hx
  · intro l hl1 hl2; omega
  · intro k y hk hy
    exact Tt_sorted hAs i k x y (by omega) hx hy

theorem Tt_case_b {A B O : List Nat} {i j x : Nat} (h : Tt_UInv A B O i j)
    (hBs : B.Pairwise (· < ·)) (hx : B[j]? = some x)
    (hA : ∀ k y : Nat, i ≤ k → A[k]? = some y → x < y) :
    Tt_UInv A B (O ++ [x]) i (j + 1) := by
  refine Tt_ustep h (by omega) (by omega) (Or.inr ⟨j, by omega, by omega, hx⟩) ⟨?_, ?_⟩ ⟨hA, ?_⟩
  · intro k hk1 hk2; omega
  · intro l hl1 hl2
    have : l = j := by omega
    rw [this]; exact hx
  · intro l y hl hy
    exact Tt_sorted hBs j l x y (by omega) hx hy

theorem Tt_case_ab {A B O : List Nat} {i j x : Nat} (h : Tt_UInv A B O i j)
    (hAs : A.Pairwise (· < ·)) (hBs : B.Pairwise (· < ·)) (hxa : A[i]? = some x)
    (hxb : B[j]? = some x) :
    Tt_UInv A B (O ++ [x]) (i + 1) (j + 1) := by
  refine Tt_ustep h (by omega) (by omega) (Or.inl ⟨i, by omega, by omega, hxa⟩) ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · intro k hk1 hk2
    have : k = i := by omega
    rw [this]; exact hxa
  · intro l hl1 hl2
    have : l = j := by omega
    rw [this]; exact hxb
  · intro k y hk hy
    exact Tt_sorted hAs i k x y (by omega) hxa hy
  · intro l y hl hy
    exact Tt_sorted hBs j l x y (by omega) hxb hy

end Lemma.Link
