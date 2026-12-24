module
public import Specification.Ir.ReportStorage
public import Specification.Link.Plan
public import Proofs.Plan.ReportsSpotsTop
public import Proofs.Plan.ReportsSizes
public import Proofs.Plan.Pl2Base
public import Proofs.Plan.Room64

/-! The number of spots of a representable program is below what a `usize` counts. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir

namespace Lemma.Link

theorem defs_map_eq_range (P : Program) (f : Definition → Nat) :
    P.definitions.map f = (List.range P.definitions.length).map
      (fun q => (P.definitions[q]?).elim 0 f) := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < P.definitions.length
  · simp [h]
  · simp [h]

theorem sum_spotCountAt (P : Program) :
    ((List.range P.definitions.length).map (spotCountAt P)).sum =
      (P.definitions.map spotCount).sum := by
  rw [defs_map_eq_range P spotCount]
  congr 1

theorem spot_slots_eq (P : Program) :
    1 + P.measures.length + ((List.range P.definitions.length).map (spotCountAt P)).sum =
      Execution.reportSlots P := by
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
  unfold Execution.reportSlots Program.memberCount Program.rowCount
  omega

/-- The spots of a representable program are fewer than a `usize` counts. -/
theorem spots_bounds (P : Program) (A : Annotations) (hrep : P.Fits)
    (harep : Annotations.Fits P A) :
    1 + P.measures.length + ((List.range P.definitions.length).map (spotCountAt P)).sum ≤
      Usize.max ∧ P.measures.length ≤ nameLimit ∧ P.definitions.length ≤ nameLimit := by
  have space := hrep.items
  unfold Program.memberCount Program.rowCount at space
  obtain ⟨hp, -, hc, -⟩ := hrep
  obtain ⟨hnd, hnm, -, -, hrows, -⟩ := hc
  have hmem := members_le_spotNodes P A
  have hsn := harep.2
  rw [spot_slots_eq]
  unfold Execution.reportSlots Program.memberCount Program.rowCount
  unfold nameLimit at *
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  refine ⟨by omega, by omega, by omega⟩

/-- Every prefix of the append-only report locations fits the reservation,
even when several declarations denote the same location. -/
theorem spot_prefix {P : Program} {out : alloc.vec.Vec plan.reports.Spot}
    (rel : List.Forall₂ SpotRep out.val P.spots)
    {written : List plan.reports.Spot} (before : List.IsPrefix written out.val) :
    written.length ≤ Execution.reportSlots P := by
  apply le_trans before.length_le
  rw [rel.length_eq,← spot_slots_eq]
  simp only [Program.spots,List.length_append,List.length_singleton,List.length_map,List.length_range]
  exact Nat.add_le_add_left (defsSpotsL_length_le P _) _

end Lemma.Link
