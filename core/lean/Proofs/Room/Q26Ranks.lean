module
public import Mathlib.Data.List.Sort

/-! The ranks of a round of `member_counts`: the ranks of the keys up to the last one, from the
lowest, each once (`RanksOf`). A rank of a key is among the first `q` exactly when it is below the
rank at `q`. -/

@[expose] public section

namespace Lemma.Link.RoomQ

/-- `rs` are the ranks of `K` up to `R`, from the lowest, each once, and `R` is the last. -/
def RanksOf (K : Nat → Prop) (rs : List Nat) (R : Nat) : Prop :=
  rs.Pairwise (· < ·) ∧ (∀ r, r ∈ rs ↔ K r ∧ r ≤ R) ∧ rs.getLast? = some R

theorem ranksOf_take {K : Nat → Prop} {rs : List Nat} {R : Nat} (h : RanksOf K rs R) (q : Nat)
    (hq : q < rs.length) (r : Nat) (hr : K r) : r ∈ rs.take q ↔ r < rs[q] := by
  obtain ⟨hs, hm, -⟩ := h
  constructor
  · intro hin
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hin
    simp only [List.length_take] at hj
    rw [List.getElem_take]
    exact List.pairwise_iff_getElem.mp hs j q (by omega) hq (by omega)
  · intro hlt
    have hRq : rs[q] ≤ R := ((hm _).mp (List.getElem_mem hq)).2
    obtain ⟨j, hj, hjr⟩ := List.getElem_of_mem ((hm r).mpr ⟨hr, by omega⟩)
    have hjq : j < q := by
      by_contra hc
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hc) with h1 | h1
      · have := List.pairwise_iff_getElem.mp hs q j hq hj h1
        omega
      · subst h1; omega
    rw [← hjr]
    exact List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩

theorem ranksOf_all {K : Nat → Prop} {rs : List Nat} {R : Nat} (h : RanksOf K rs R) (r : Nat)
    (hr : K r) : r ∈ rs.take rs.length ↔ r ≤ R := by
  rw [List.take_length]
  exact (h.2.1 r).trans ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩

/-- The ranks with the next rank `R'` of `K`, the least above `R`. -/
theorem ranksOf_next {K : Nat → Prop} {rs : List Nat} {R R' : Nat} (h : RanksOf K rs R)
    (hK : K R') (hlt : R < R') (hmin : ∀ r, K r → R < r → R' ≤ r) :
    RanksOf K (rs ++ [R']) R' := by
  obtain ⟨hs, hm, hl⟩ := h
  refine ⟨?_, ?_, by simp⟩
  · rw [List.pairwise_append]
    refine ⟨hs, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    have := ((hm a).mp ha).2
    omega
  · intro r
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (h1 | rfl)
      · have := (hm r).mp h1; exact ⟨this.1, by omega⟩
      · exact ⟨hK, le_refl _⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : r ≤ R
      · exact Or.inl ((hm r).mpr ⟨h1, h3⟩)
      · have := hmin r h1 (by omega); exact Or.inr (by omega)

/-- The first rank `R` of `K`, the least. -/
theorem ranksOf_first {K : Nat → Prop} {R : Nat} (hK : K R) (hmin : ∀ r, K r → R ≤ r) :
    RanksOf K [R] R := by
  refine ⟨by simp, fun r => ?_, by simp⟩
  simp only [List.mem_singleton]
  constructor
  · rintro rfl; exact ⟨hK, le_refl _⟩
  · rintro ⟨h1, h2⟩; have := hmin r h1; omega

end Lemma.Link.RoomQ
