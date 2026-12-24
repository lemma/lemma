module
public import Proofs.Plan.ReportsSizes
public import Proofs.PlanRoom

/-! `AnnRepAll` from `AnnRep` and the evidence at the spots only (`Annotations.OnSpots`).

`AnnRep` says what the tables of the Rust hold at the spots of the program. `AnnRepAll` is what the
ranking reads: the evidence at every member and every unit. The two meet where the tables hold
entries at the spots only (`AnnAtSpots`) and the Lean evidence is the default elsewhere
(`Annotations.OnSpots`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir

namespace Lemma.Link

theorem memberRoot_none {ra : ir.annotations.Annotations} {P : Program} (hs : AnnAtSpots ra P)
    {d l : Nat} (hno : ∀ D, P.definitions[d]? = some D → D.member l = none) :
    memberRoot ra d l = none := by
  unfold memberRoot
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro e he hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨D, hD, m, hm, hl⟩ := hs.1 e he
  rw [hp.1] at hD
  have h0 := hno D hD
  unfold Definition.member at h0
  rw [List.find?_eq_none] at h0
  exact h0 m hm (by simpa [hl] using hp.2)

theorem unitRankOf_none {ra : ir.annotations.Annotations} {P : Program} (hs : AnnAtSpots ra P)
    {d m u : Nat} (hno : ∀ D, P.definitions[d]? = some D → ∀ t ∈ D.tables, t.measure = m →
      ∀ r ∈ t.rows, r.name ≠ u) : unitRankOf ra d m u = none := by
  unfold unitRankOf
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro e he hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨D, hD, t, ht, hm, r, hr, hu⟩ := hs.2.2 e he
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  rw [h1] at hD
  exact hno D hD t ht (by rw [hm, h2]) r hr (by rw [hu, h3])

/-- The evidence of the Rust stands for that of the Lean at every member and every unit. -/
theorem annRepAll_of {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hrep : AnnRep ra P A) (hs : AnnAtSpots ra P) (fit : Annotations.Fits P A) :
    AnnRepAll ra A := by
  refine ⟨fun d l => ?_, fun d m u => ?_⟩
  · by_cases h : ∀ D, P.definitions[d]? = some D → D.member l = none
    · rw [memberRoot_none hs h, fit.2.2.1 d l h]
      refine ⟨rfl, ?_⟩
      have := nodeLimit_large
      simp [default, Ann.size]
      omega
    · push Not at h
      obtain ⟨D, hD, hne⟩ := h
      obtain ⟨mm, hmm⟩ := Option.ne_none_iff_exists'.mp hne
      have hmem : mm ∈ D.members := List.mem_of_find?_eq_some hmm
      have hlab : mm.label = l := by simpa using List.find?_some hmm
      have := ((hrep d D hD).1 mm hmem)
      rw [← hlab]
      exact ⟨this, member_tree_lt fit hD hmem⟩
  · by_cases h : ∃ D, P.definitions[d]? = some D ∧ ∃ t ∈ D.tables, t.measure = m ∧
        ∃ r ∈ t.rows, r.name = u
    · obtain ⟨D, hD, t, ht, hm, r, hr, hu⟩ := h
      have := ((hrep d D hD).2 t ht r hr).2
      rw [hm, hu] at this
      exact this
    · have hno : ∀ D, P.definitions[d]? = some D → ∀ t ∈ D.tables, t.measure = m →
          ∀ r ∈ t.rows, r.name ≠ u := by
        intro D hD t ht hm r hr hu
        exact h ⟨D, hD, t, ht, hm, r, hr, hu⟩
      rw [unitRankOf_none hs hno]
      exact (fit.2.2.2 d m u hno).2

end Lemma.Link
