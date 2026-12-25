module
public import Proofs.Query.ConditionBindLoop

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions query.machine PlanRoom plan.occurrences.Direct.Insts

variable {c : Ctx} {d : Region c} {ctx : eval.context.Ctx} {memo : outcome.Memo}
  {root : outcome.Place} {π : Place} {es : List Entry} {h : heap.Heap}
  {ms : Requireds} {W : query.world.World} {ps : List Place}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word slot stride flag : Usize} {bound : Nat}

abbrev directColumns (W : query.world.World) (ms : Requireds) (ctx : eval.context.Ctx)
    (h : heap.Heap) (memo : outcome.Memo) :=
  Answers.columns Lemma_irEvalTableIndexBuffer Lemma_irEvalCellsFrameBuffer
    Lemma_irEvalStepsApplicationBuffer (Lemma_irPlanPremisesTableBuffer _)
    (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanTypingSlot _) W.table ms.finished.slice
    ctx h memo ms.sets ()

theorem ScanHeap.initial (input : QueryInputs ctx h c memo es root π) :
    ScanHeap d ctx.program.exprs.nodes.val es h h (0#usize).val :=
  ⟨heapExtends_refl _,input.wf.2.2.1,fun small => small,Nat.le_add_right _ _⟩

/-- A direct scan can exhaust its heap index only outside the probe budget. -/
theorem SolvedRows.direct_columns_fallible (rows : SolvedRows d ctx.program.exprs.nodes.val W h ms ps)
    (input : QueryInputs ctx h c memo es root π)
    (sets : ms.sets.val.length < Usize.max) :
    directColumns W ms ctx h memo ⦃ r => match r.1 with
      | .Ok a => BuiltColumns d ctx.program.exprs.nodes.val es ms h r.2.1 a
      | .Err reason => reason = .Index ∧ heapRoom < h.cells.val.length + probeCells d es es.length + 1 ⦄ := by
  obtain ⟨dst,push,eq⟩ := gv_push_ok ms.sets .All sets
  let direct : Machine := ⟨Usize.numBits,by
    rw [Usize.numBits,UScalarTy.Usize_numBits_eq]
    have := System.Platform.numBits_eq
    omega,fun _ _ => true⟩
  have passed : Passed direct [] := by simp [Passed]
  have first := rows.first (es := es) (v := alloc.vec.Vec.new Usize) eq rfl
  unfold directColumns Answers.columns
  simp only [Lemma_irPlanTypingSlot.store,push,bind_ok,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,Lemma_irPlanPremisesTableBuffer.fresh]
  rcases rows.columns_loop_fallible (i := 0#usize) input (direct_scans direct)
      (.initial input) first (by simp) (state := ()) trivial passed with done | ⟨large,out,failed⟩
  · refine spec_mono done ?_
    rintro ⟨r,out,⟨⟩⟩ ⟨writes,fit,result⟩
    dsimp only at result ⊢
    rcases result with ⟨_,_,_,a,rfl,valid⟩ | ⟨_,denied⟩
    · exact valid
    · obtain ⟨_,_,_,_,impossible⟩ := (denied.denied passed fit).2
      cases impossible
  · unfold ScanBuffers.loopCall at failed
    erw [failed]
    rw [spec_ok]
    exact ⟨rfl,large⟩

/-- Direct storage performs the same scan loop without any possibility of refusal. -/
theorem SolvedRows.direct_columns (rows : SolvedRows d ctx.program.exprs.nodes.val W h ms ps)
    (input : QueryInputs ctx h c memo es root π)
    (sets : ms.sets.val.length < Usize.max)
    (space : h.cells.val.length + probeCells d es es.length + 1 ≤ heapRoom) :
    ∃ a out, directColumns W ms ctx h memo = ok (.Ok a,out,()) ∧
      BuiltColumns d ctx.program.exprs.nodes.val es ms h out a := by
  obtain ⟨⟨r,out,⟨⟩⟩,call,answer⟩ := spec_imp_exists (rows.direct_columns_fallible input sets)
  cases r with
  | Ok a => exact ⟨a,out,call,answer⟩
  | Err => exact ((Nat.not_lt.mpr space) answer.2).elim

set_option maxHeartbeats 600000 in
/-- The extra slot is stored before reserving the memo-to-solver map.
    Each subsequent scan starts with the actual prior allocation history. -/
theorem SolvedRows.checked_columns (rows : SolvedRows d ctx.program.exprs.nodes.val W h ms ps)
    (input : QueryInputs ctx h c memo es root π)
    (sets : ms.sets.val.length < Usize.max)
    (space : h.cells.val.length + probeCells d es es.length + 1 ≤ heapRoom)
    (b : BindBudget host m live word slot stride flag bound es ms)
    (limit : h.cells.val.length + probeCells d es es.length + 1 ≤ bound)
    (here : live state prior) (paid : Passed m prior) :
    Answers.columns (table.IndexBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
      (steps.ApplicationBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      W.table ms.finished.slice ctx h memo ms.sets state
      ⦃ BindResult m live prior d ctx.program.exprs.nodes.val es ms h (directColumns W ms ctx h memo) ⦄ := by
  obtain ⟨g,next,status⟩ := SlotsAt.write b.slots b.width here paid (v := ms.sets) .All sets
  have fit := g.push_layout b.sets
  unfold directColumns Answers.columns
  rcases status with ⟨dst,store,push,alive,grants⟩ | ⟨reason,store,failed⟩
  case inr =>
    obtain rfl := (failed.denied paid fit).1
    simp only [store,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact ⟨_,fit,.inr ⟨rfl,failed⟩⟩
  simp only [store,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,Lemma_irPlanPremisesTableBuffer.fresh]
  have count : memo.entries.len.val = es.length := input.memo.1.length_eq
  have bytes := b.indices
  rw [← count] at bytes
  have freshFit : Addressable m.bits (freshEvents memo.entries.len.val word.val) := by
    rw [count]
    by_cases zero : es.length = 0 <;> simp [Addressable,freshEvents,zero,b.indices]
  obtain ⟨later,fresh⟩ := supply_row b.rows alive grants b.width memo.entries.len (by rwa [← b.width])
  rcases fresh with ⟨supply,active,pass⟩ | ⟨supply,denied⟩
  · simp only [supply,uncurry,bind_ok]
    have eq := Replay.vec_push_ok_val push
    have first := rows.first (es := es) (v := alloc.vec.Vec.new Usize) eq rfl
    refine spec_mono (rows.columns_loop (i := 0#usize) input space (b.scans input limit)
      (.initial input) first (by simp) active pass) ?_
    exact fun _ result => (result.prepend freshFit).prepend fit
  · simp only [supply,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact BindResult.prepend ⟨_,freshFit,.inr ⟨rfl,denied⟩⟩ fit

end Lemma.Ir.Execution.Conditions
