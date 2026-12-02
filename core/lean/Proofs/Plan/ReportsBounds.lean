module
public import Specification.Link.Plan
public import Proofs.Plan.ReportsSpotsTop
public import Proofs.Plan.ReportsSizes
public import Proofs.Plan.Pl2Base

/-! The number of spots of a representable program is below what a `usize` counts. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir

namespace Lemma.Link

theorem ann_size_pos (a : Ann) : 1 ≤ a.size := by
  cases a with
  | node r l n t ps => rw [Ann.size]; omega

theorem defs_map_eq_range (P : Program) (f : Definition → Nat) :
    P.definitions.map f = (List.range P.definitions.length).map
      (fun q => (P.definitions[q]?).elim 0 f) := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < P.definitions.length
  · simp [h]
  · simp [h]

theorem zipIdx_fst_sum (P : Program) (f : Definition → Nat) :
    (P.definitions.zipIdx.map fun p => f p.1).sum = (P.definitions.map f).sum := by
  have h := zipIdx_map_range P.definitions (fun D _ => f D) 0
  rw [h, defs_map_eq_range]

theorem members_le_spotNodes (P : Program) (A : Annotations) :
    (P.definitions.map fun D => D.members.length).sum ≤ Annotations.spotNodes P A := by
  unfold Annotations.spotNodes
  rw [← zipIdx_fst_sum P (fun D => D.members.length)]
  apply List.sum_le_sum
  intro p _
  have h1 : p.1.members.length ≤ (p.1.members.map fun m => (A.member p.2 m.label).size).sum := by
    have := List.length_le_sum_of_one_le (p.1.members.map fun m => (A.member p.2 m.label).size)
      (by intro x hx; obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx; exact ann_size_pos _)
    simpa using this
  omega

theorem sum_spotCountAt (P : Program) :
    ((List.range P.definitions.length).map (spotCountAt P)).sum =
      (P.definitions.map spotCount).sum := by
  rw [defs_map_eq_range P spotCount]
  congr 1

/-- The spots of a representable program are fewer than a `usize` counts. -/
theorem spots_bounds (P : Program) (A : Annotations) (hrep : P.Representable)
    (harep : Annotations.Representable P A) :
    1 + P.measures.length + ((List.range P.definitions.length).map (spotCountAt P)).sum ≤
      Usize.max ∧ P.measures.length ≤ nameLimit ∧ P.definitions.length ≤ nameLimit := by
  obtain ⟨hp, -, hc, -⟩ := hrep
  obtain ⟨hnd, hnm, -, -, hrows, -⟩ := hc
  have hmem := members_le_spotNodes P A
  have hsn := harep.2
  rw [sum_spotCountAt]
  have h1 : (P.definitions.map spotCount).sum =
      P.definitions.length + (P.definitions.map fun D => D.members.length).sum +
        (P.definitions.map fun D => (D.tables.map fun t => t.rows.length).sum).sum := by
    unfold spotCount
    have : ∀ D : Definition, 1 + D.members.length + (D.tables.flatMap tablePairs).length =
        1 + D.members.length + (D.tables.map fun t => t.rows.length).sum := by
      intro D
      rw [List.length_flatMap]
      simp [tablePairs]
    simp only [this]
    induction P.definitions with
    | nil => simp
    | cons D l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  rw [pl2_usize_max_64 hp]
  unfold nameLimit at *
  refine ⟨by omega, by omega, by omega⟩

end Lemma.Link
