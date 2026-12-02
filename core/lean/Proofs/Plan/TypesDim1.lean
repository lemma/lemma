module
public import Proofs.Plan.TypesSub
public import Proofs.Primitives.DimensionsMerge

/-! Package PT-T: dimensions as lists: `DimListRep` is `DimShape` and `dimOf`, and the values of a
shaped list. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The exponent of a measure in a list of measures and exponents. -/
def Tt_val (l : List (Usize × I64)) (m : Nat) : Int :=
  ((l.find? fun p => p.1.val == m).map fun p => p.2.val).getD 0

theorem Tt_dimOf_apply {l : List (Usize × I64)} (h : DimShape l) (m : Nat) :
    dimOf l m = Tt_val l m := by
  induction l with
  | nil => simp [dimOf, Tt_val]
  | cons p l ih =>
    have hs := h.1
    rw [List.pairwise_cons] at hs
    have ih' := ih ⟨hs.2, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩
    by_cases hm : p.1.val = m
    · have hnone : l.find? (fun q => q.1.val == m) = none := by
        rw [List.find?_eq_none]
        intro q hq
        have := hs.1 q hq
        simp; omega
      have : dimOf l m = 0 := by rw [ih']; simp [Tt_val, hnone]
      simp [dimOf, hm, this, Tt_val]
    · have : (Finsupp.single p.1.val p.2.val : Dimension) m = 0 := by
        simp [hm]
      simp only [dimOf, Finsupp.add_apply, this, zero_add, ih']
      simp [Tt_val, hm]

theorem Tt_dimRep_iff {l : List (Usize × I64)} {d : Dimension} :
    DimListRep l d ↔ DimShape l ∧ (∀ p ∈ l, p.1.val < nameLimit) ∧ d = dimOf l := by
  constructor
  · intro h
    have hsh : DimShape l := ⟨List.pairwise_map.mp h.1, fun p hp => (h.2.1 p hp).2⟩
    refine ⟨hsh, fun p hp => (h.2.1 p hp).1, ?_⟩
    apply Finsupp.ext
    intro m
    rw [h.2.2 m, Tt_dimOf_apply hsh]
    rfl
  · rintro ⟨hsh, hlt, rfl⟩
    refine ⟨List.pairwise_map.mpr hsh.1, fun p hp => ⟨hlt p hp, hsh.2 p hp⟩, fun m => ?_⟩
    rw [Tt_dimOf_apply hsh]
    rfl

end Lemma.Link
