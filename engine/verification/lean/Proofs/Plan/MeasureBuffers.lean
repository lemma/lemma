module
public import Proofs.Plan.CheckedStorage

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.DiscoveryWriter

open CopyTrace

/-- Append the next distinct definition or measure index. -/
theorem Checks.word (queue : alloc.vec.Vec Usize) (item : Usize)
    (bound : queue.val.length < nodeLimit) :
    ∃ out, LocalRead (fun inst state => inst.MeasureBufferInst.word state queue item) out ∧
      out.val = queue.val ++ [item] := by
  exact Checks.enqueue queue item (by have := nodeLimit_room.1; omega) bound _
    InferenceLayout.measureQueue InferenceLayout.word (fun _ fits => fits.wordSize.trans (by decide))
    rfl (by intros; rfl) (fun physical h => physical.measureQueue queue h)
    (fun physical h => physical.measureQueue queue h)

/-- The breadth-first search reserves exactly one slot per distinct holder.
The empty case never reaches the search. -/
theorem Checks.words (count : Usize) (bound : count.val ≤ nameLimit) :
    LocalRead (fun inst state => inst.words state count) (alloc.vec.Vec.new Usize) := by
  refine Checks.fixed rfl (fun layout => ⟨freshEvents count.val layout.word.val,?_,?_⟩)
  · intro fits
    exact BinderLayout.fresh bound (fits.wordSize.trans (by decide))
  · intro M host m live state prior physical here passed
    exact checked_fresh physical.words physical.width ⟨here,passed⟩ count

abbrev DimensionRow := alloc.vec.Vec (Usize × plan.measures.Wide)

/-- A fresh dimension table has exactly one row per reachable declaration. -/
theorem Checks.dimensionTable (count : Usize) (bound : count.val ≤ nameLimit) :
    LocalRead (fun inst state => inst.premisesTableBufferSelfVecPairUsizeWideInst.fresh state count)
      (alloc.vec.Vec.new DimensionRow) := by
  refine Checks.fixed rfl (fun layout => ⟨freshEvents count.val layout.row.val,?_,?_⟩)
  · intro fits
    exact BinderLayout.fresh bound (fits.rowSize.trans (by decide))
  · intro M host m live state prior physical here passed
    exact checked_fresh physical.dimensionRows physical.width ⟨here,passed⟩ count

/-- A narrowed dimension has at most one coefficient per measure. The
storage for the result follows every allocation of the wide calculation. -/
theorem Checks.coefficients (count : Usize) (bound : count.val ≤ nameLimit) :
    LocalRead (fun inst state => inst.premisesTableBufferSelfPairUsizeI64Inst.fresh state count)
      (alloc.vec.Vec.new (Usize × I64)) := by
  refine Checks.fixed rfl (fun layout => ⟨freshEvents count.val layout.copies.sizes.dimension,?_,?_⟩)
  · intro fits
    exact BinderLayout.fresh bound (layout.copies.dimension.trans (by decide))
  · intro M host m live state prior physical here passed
    obtain ⟨stride,width,available⟩ := physical.copies.dimensions
    rw [← width]
    exact checked_fresh available physical.width ⟨here,passed⟩ count

end Lemma.Link.SC.DiscoveryWriter
