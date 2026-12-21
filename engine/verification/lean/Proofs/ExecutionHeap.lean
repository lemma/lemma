module
public import Specification.Ir.EvalStorage
public import Proofs.ExecutionRestart
public import Proofs.Plan.TypeStart
public import Proofs.Plan.ExpressionStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval CopyTrace PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event} {cell word : Usize}

/-- The initial heap has just the empty path. A checked call allocates
the cell, the cell index and the lookup index in that order. -/
theorem heap_start_checked (cells : FreshHost heap.Cell host m live cell)
    (slots : FreshHost Usize host m live word)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    {out : heap.Heap} (direct : heap.Heap.new = ok out) :
    (checked m live).Returns (prior ++ heapStart cell.val word.val)
      (heap.Heap.try_new host state) out := by
  obtain ⟨index,built,contents,_⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize 16#usize (by rfl))
  obtain ⟨v,clear,_,zeros⟩ := spec_imp_exists (clear_slots 16#usize)
  have same : v = index := by apply alloc.vec.Vec.ext; exact zeros.trans contents.symm
  subst v
  obtain ⟨lookup,created,_⟩ := spec_imp_exists TableSpec.new_spec
  simp only [heap.Heap.new,built,created,bind_ok] at direct
  unfold heapStart
  rw [List.append_assoc (freshEvents 1 cell.val), ← List.append_assoc]
  have first := checked_fresh cells width ⟨here,passed⟩ 1#usize
  apply first.thenCall (ys := freshEvents 16 word.val ++ freshEvents 16 word.val)
  · intro s start alive
    change plan.premises.TableBuffer.Blanket.fresh heap.Cell host state 1#usize = _ at start
    rw [← List.append_assoc]
    have second := checked_fresh slots width alive 16#usize
    apply second.thenCall
    · intro t buffered active
      change plan.premises.TableBuffer.Blanket.fresh Usize host s 16#usize = _ at buffered
      apply (checked_new_index slots active.1 active.2 width created).map
      · intro next call
        simp [heap.Heap.try_new,start,buffered,call,clear,direct,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch]
      · intro next reason call
        simp [heap.Heap.try_new,start,buffered,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    · intro next reason failed
      change plan.premises.TableBuffer.Blanket.fresh Usize host s 16#usize = _ at failed
      simp [heap.Heap.try_new,start,failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  · intro next reason failed
    change plan.premises.TableBuffer.Blanket.fresh heap.Cell host state 1#usize = _ at failed
    simp [heap.Heap.try_new,failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

theorem checked_heap (cells : FreshHost heap.Cell host m live cell)
    (slots : FreshHost Usize host m live word)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits) :
    let events := prior ++ heapStart cell.val word.val
    ∃ next, (∃ h, heap.Heap.try_new host state = ok (.Ok h,next) ∧
      heap.Heap.new = ok h ∧ RequestPaths h ∧ live next events ∧ Passed m events) ∨
      ∃ reason, heap.Heap.try_new host state = ok (.Err reason,next) ∧ GrowthStop m events reason := by
  obtain ⟨h,direct,valid⟩ := spec_imp_exists requestPaths_new
  obtain ⟨next,⟨call,success⟩ | ⟨reason,call,bytes,failure⟩⟩ :=
    heap_start_checked cells slots here passed width direct
  · exact ⟨next,.inl ⟨h,call,direct,valid,success⟩⟩
  · refine ⟨next,.inr ⟨reason,call,?_⟩⟩
    rcases failure with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

end Lemma.Ir.Execution
