module
public import Proofs.Machine.TotalRoom

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Ir.Execution

variable {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine}
    {live : M → List Event → Prop} {word entry place cell item : Usize}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    {state : M} {prior : List Event}

/-- Total evaluation from a response may find an existing root instance.
The family used for the previous evaluation need not be the program root.
Only the heap is reused. The caller publishes the new memo on success. -/
theorem total_with_host_spec (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    (access : TotalStorage host m live word entry place)
    (frames : FrameHost host m live cell word)
    (entries : FreshHost eval.outcome.Entry host m live item)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (small : CellsSmall heap)
    (fits : c.Fits) (precision : c.δ = δRust) (setup : Setup c c.ann) (law : TotalLaw c E) :
    eval.total_with_host host ctx heap state ⦃ r => match r.1 with
      | .Err reason => (Stopped (workFromCells c E heap.cells.val.length) reason ∨
          ExplainFailure m prior reason) ∧ (TotalRoom host m c E (workFromCells c E heap.cells.val.length) →
          item.val ≤ 32 → TotalRefused m prior reason)
      | .Ok pair => TotalResult ctx r.2 c pair.1 heap ∧
          ∃ history, prior <+: history ∧ live pair.2 history ∧ Passed m history ⦄ := by
  have startBound : heap.cells.val.length + rootMembers c + 1 ≤ workFromCells c E heap.cells.val.length := by
    unfold workFromCells machineWork answerWork
    omega
  have fitsCell (room : TotalRoom host m c E (workFromCells c E heap.cells.val.length)) :
      (heap.cells.val.length + rootMembers c + 1) * 96 < 2 ^ (m.bits - 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) room.buffers
  unfold eval.total_with_host
  obtain ⟨check,start,status⟩ := start_room_spec hrep fits
  rw [start,bind_ok]
  cases check with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    have stop : Stopped (workFromCells c E heap.cells.val.length) reason :=
      ⟨status.1,by have := status.2; omega⟩
    exact ⟨.inl stop,fun room _ => (room.index width stop).elim⟩
  | Ok =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,HeapSpec.lift_ok]
  obtain ⟨⟨decision,h,s⟩,create,xs,cost,post⟩ := spec_imp_exists
    (total_instance access width here paid hrep hwf small status)
  simp only [create,bind_ok,uncurry]
  cases decision with
  | Err reason =>
    simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    refine ⟨.inr (.growth post),fun room _ => TotalRefused.growth post paid ?_⟩
    exact cost.layout (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) (fitsCell room))
      (by simpa using total_chunk_room width)
  | Ok inst =>
  obtain ⟨alive,pass,ext,len,wf,rep,valid⟩ := post
  obtain ⟨raw,atRoot,spec⟩ :=
    total_roots access frames width alive pass hrep hwf status fits setup len wf rep valid
  obtain ⟨⟨decision,h2,roots,s2⟩,build,post⟩ := spec_imp_exists spec
  simp only [bind_ok,atRoot,build,uncurry]
  cases decision with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    constructor
    · obtain ⟨before,events,pre,_,failed,_⟩ := post
      exact .inr ((ExplainFailure.growth failed).earlier ((List.prefix_append _ _).trans pre))
    · intro room _
      exact TotalRefused.earlier (post.denied
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) (fitsCell room))) (List.prefix_append _ _)
  | Ok =>
  obtain ⟨events,pre,alive2,pass2,ext2,len2,wf2,valid2,ps,order,count,cover⟩ := post
  have earlier : prior <+: events := (List.prefix_append _ _).trans pre
  obtain ⟨memo,empty,_⟩ := spec_imp_exists Lemma.Bytes.memo_new_slots_spec
  have init : eval.outcome.Memo.with_capacity roots.len = ok memo := empty
  obtain ⟨s3,⟨newMemo,alive3,pass3⟩ | ⟨reason,newMemo,failed⟩⟩ :=
    MemoSpec.checked_new width entries access.slots alive2 pass2 roots.len init
  · obtain ⟨⟨result,final,out⟩,call,post⟩ := spec_imp_exists
      (checked_total_run hS hC hdet access width alive3 pass3 hrep hwf fits precision setup law
        (HeapSpec.heapExtends_trans ext ext2) wf2 valid2 (by omega) order count cover init)
    simp only [bind_ok,newMemo,uncurry,call]
    cases result with
    | Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      refine ⟨?_,fun room _ => (post.refused width room).earlier (earlier.trans (List.prefix_append _ _))⟩
      rcases TotalStop.from_prefix post with stop | failure
      · exact .inl stop
      · exact .inr (failure.earlier (earlier.trans (List.prefix_append _ _)))
    | Ok next =>
      obtain ⟨history,trace,aliveFinal,passFinal⟩ := post.1
      obtain ⟨suffix,rfl⟩ := trace.extends_prefix
      simp only [bind_ok,spec_ok]
      refine ⟨post.2,_,?_,aliveFinal,passFinal⟩
      exact (earlier.trans (List.prefix_append _ _)).trans (List.prefix_append _ suffix)
  · simp [newMemo,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    refine ⟨.inr ((ExplainFailure.growth failed).earlier earlier),fun room size =>
      TotalRefused.earlier (TotalRefused.growth failed pass2 ?_) earlier⟩
    apply memoStart_layout
    · have rootsCount : roots.len.val ≤ rootMembers c := by
        dsimp only at order
        rw [alloc.vec.Vec.len_val]
        change roots.val.length ≤ _
        rw [order.length_eq]
        exact count
      exact lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) (fitsCell room)
    · exact lt_of_le_of_lt (Nat.mul_le_mul (by decide : 16 ≤ 65536)
        (le_trans access.wordSize (by decide : 8 ≤ 16))) (total_chunk_room width)

/-- The state paired with the memo by the actual traversal must account for
every allocation since the caller entered total evaluation. -/
def TotalContinuation (host : eval.storage.Storage M) (m : Execution.Machine)
    (live : M → List Event → Prop) (state : M) (prior : List Event)
    (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (memo : eval.outcome.Memo)
    (out : eval.heap.Heap) : Prop :=
  ∃ next history, eval.total_with_host host ctx heap state = ok (.Ok (memo,next),out) ∧
    prior <+: history ∧ live next history ∧ Passed m history

theorem checked_total_resume (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    (access : TotalStorage host m live word entry place)
    (frames : FrameHost host m live cell word)
    (entries : FreshHost eval.outcome.Entry host m live item)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (small : CellsSmall heap)
    (fits : c.Fits) (precision : c.δ = δRust) (setup : Setup c c.ann) (law : TotalLaw c E) :
    eval.try_total host ctx heap state ⦃ r => match r.1 with
      | .Err reason => (Stopped (workFromCells c E heap.cells.val.length) reason ∨
          ExplainFailure m prior reason) ∧ (TotalRoom host m c E (workFromCells c E heap.cells.val.length) →
          item.val ≤ 32 → TotalRefused m prior reason)
      | .Ok memo => TotalResult ctx r.2 c memo heap ∧
          TotalContinuation host m live state prior ctx heap memo r.2 ⦄ := by
  obtain ⟨⟨decision,out⟩,call,post⟩ := spec_imp_exists (total_with_host_spec hS hC hdet
    access frames entries width here paid hrep hwf small fits precision setup law)
  unfold eval.try_total
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases decision with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] using post
  | Ok pair =>
    obtain ⟨memo,next⟩ := pair
    obtain ⟨answer,history,pre,alive,pass⟩ := post
    simp only [bind_ok,spec_ok]
    exact ⟨answer,next,history,call,pre,alive,pass⟩

theorem checked_total_cost (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    (access : TotalStorage host m live word entry place)
    (frames : FrameHost host m live cell word)
    (entries : FreshHost eval.outcome.Entry host m live item)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (small : CellsSmall heap)
    (fits : c.Fits) (precision : c.δ = δRust) (setup : Setup c c.ann) (law : TotalLaw c E) :
    eval.try_total host ctx heap state ⦃ r => match r.1 with
      | .Err reason => (Stopped (workFromCells c E heap.cells.val.length) reason ∨
          ExplainFailure m prior reason) ∧ (TotalRoom host m c E (workFromCells c E heap.cells.val.length) →
          item.val ≤ 32 → TotalRefused m prior reason)
      | .Ok memo => TotalResult ctx r.2 c memo heap ⦄ := by
  refine spec_mono (checked_total_resume hS hC hdet access frames entries width here paid
    hrep hwf small fits precision setup law) ?_
  rintro ⟨result,h⟩ post
  cases result with
  | Err => exact post
  | Ok => exact post.1

theorem checked_total_from (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    (access : TotalStorage host m live word entry place)
    (frames : FrameHost host m live cell word)
    (entries : FreshHost eval.outcome.Entry host m live item)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (small : CellsSmall heap)
    (fits : c.Fits) (precision : c.δ = δRust) (setup : Setup c c.ann) (law : TotalLaw c E) :
    eval.try_total host ctx heap state ⦃ r => match r.1 with
      | .Err reason => Stopped (workFromCells c E heap.cells.val.length) reason ∨
          ExplainFailure m prior reason
      | .Ok memo => TotalResult ctx r.2 c memo heap ⦄ := by
  refine spec_mono (checked_total_cost hS hC hdet access frames entries width here paid
    hrep hwf small fits precision setup law) ?_
  rintro ⟨result,h⟩ post
  cases result with
  | Err => exact post.1
  | Ok => exact post

end Lemma.Machine
