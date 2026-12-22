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
    (fun _ _ fits _ => fits.wordSize.trans (by decide)) rfl (by intros; rfl) (fun physical h => physical.measureQueue queue h)
    (fun physical h => physical.measureQueue queue h)

private theorem fresh_measure {s : InferenceLayout} {count stride : Nat}
    (size : count ≤ nodeLimit) (width : s.Fits → stride ≤ 24) :
    s.ReadSize false (freshEvents count stride) := by
  have wide : s.Fits → Addressable 64 (freshEvents count stride) :=
    fun fit => BinderLayout.fresh (size.trans (min_le_left _ _)) ((width fit).trans (by decide))
  refine ⟨wide,fun _ fit => ?_⟩
  rcases System.Platform.numBits_eq with bits | bits
  · have n : count ≤ 2 ^ 26 := by
      have := size.trans (min_le_right _ _)
      unfold wordLimit at this
      rw [bits] at this
      omega
    rw [bits]
    unfold freshEvents
    split <;> simp [Addressable]
    exact lt_of_le_of_lt (Nat.mul_le_mul n (width fit.toFits)) (by decide)
  · rw [bits]
    exact wide fit.toFits

/-- The breadth-first search reserves exactly one slot per distinct holder.
The empty case never reaches the search. -/
theorem Checks.words (count : Usize) (bound : count.val ≤ nodeLimit) :
    LocalRead (fun inst state => inst.words state count) (alloc.vec.Vec.new Usize) := by
  refine Checks.fixed rfl (fun layout => ⟨freshEvents count.val layout.word.val,?_,?_⟩)
  · exact fresh_measure bound (fun fits => fits.wordSize.trans (by decide))
  · intro M host m live state prior physical here passed
    exact checked_fresh physical.words physical.width ⟨here,passed⟩ count

abbrev DimensionRow := alloc.vec.Vec (Usize × plan.measures.Wide)

/-- A fresh dimension table has exactly one row per reachable declaration. -/
theorem Checks.dimensionTable (count : Usize) (bound : count.val ≤ nodeLimit) :
    LocalRead (fun inst state => inst.premisesTableBufferSelfVecPairUsizeWideInst.fresh state count)
      (alloc.vec.Vec.new DimensionRow) := by
  refine Checks.fixed rfl (fun layout => ⟨freshEvents count.val layout.row.val,?_,?_⟩)
  · exact fresh_measure bound (fun fits => fits.rowSize.trans (by decide))
  · intro M host m live state prior physical here passed
    exact checked_fresh physical.dimensionRows physical.width ⟨here,passed⟩ count

/-- A narrowed dimension has at most one coefficient per measure. The
storage for the result follows every allocation of the wide calculation. -/
theorem Checks.coefficients (count : Usize) (bound : count.val ≤ nodeLimit) :
    LocalRead (fun inst state => inst.premisesTableBufferSelfPairUsizeI64Inst.fresh state count)
      (alloc.vec.Vec.new (Usize × I64)) := by
  refine Checks.fixed rfl (fun layout => ⟨freshEvents count.val layout.copies.sizes.dimension,?_,?_⟩)
  · exact fresh_measure bound (fun _ => layout.copies.dimension.trans (by decide))
  · intro M host m live state prior physical here passed
    obtain ⟨stride,width,available⟩ := physical.copies.dimensions
    rw [← width]
    exact checked_fresh available physical.width ⟨here,passed⟩ count

end Lemma.Link.SC.DiscoveryWriter
