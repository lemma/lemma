module
public import Proofs.Reasons.ScopeStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC

open plan.reports

variable {M : Type} {host : eval.storage.Storage M} {m : Machine} {state : M}
  {prior : List Event} {live : M → List Event → Prop} {stride word : Usize} {g : Growth}

/-- Reserve the entire child path before copying the parent. On refusal neither
the parent nor the queue has been touched. -/
theorem checked_child_path (physical : FreshHost Usize host m live word)
    (source : alloc.vec.Vec Usize) (k : Usize) (small : source.val.length < Usize.max)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits) :
    let history := prior ++ freshEvents (source.val.length + 1) word.val
    ∃ next, (∃ path, source.push k = ok path ∧
        ReportBuffer.Blanket.child_path host state source.deref k = ok (.Ok path,next) ∧
        live next history ∧ Passed m history) ∨
      (∃ reason, ReportBuffer.Blanket.child_path host state source.deref k = ok (.Err reason,next) ∧
        (reason = .Refused ∨ reason = .Layout) ∧
        ∀ rest, ResourceFailureAt m (history ++ rest)
          (stopAt (source.val.length + 1) word reason)) := by
  have length : (Slice.len source.deref).val = source.val.length := by
    simp [alloc.vec.Vec.deref]
  have add := Usize.checked_add_bv_spec (Slice.len source.deref) 1#usize
  cases inc : (Slice.len source.deref).checked_add 1#usize <;> rw [inc] at add
  · change Usize.max < (Slice.len source.deref).val + 1 at add
    omega
  rename_i count
  have hc : count.val = source.val.length + 1 := by rw [← length]; exact add.2.1
  obtain ⟨⟨result,next,cells⟩,call,same,post⟩ := spec_imp_exists
    (fresh_reserve_checked physical count here passed width)
  change cells = alloc.vec.Vec.new Usize at same
  subst cells
  refine ⟨next,?_⟩
  simp only [ReportBuffer.Blanket.child_path,eval.storage.reserve_index,
    eval.storage.reserve_index_for,inc,lift,bind_ok,← eval.storage.reserve.eq_def,call,uncurry]
  cases result with
  | Err reason =>
    obtain ⟨kind,fail⟩ := post
    right
    refine ⟨reason,?_,kind,by simpa only [hc] using fail⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok =>
    obtain ⟨alive,success,backed⟩ := post
    obtain ⟨v,copy,contents⟩ := spec_imp_exists
      (extend_usize_spec (alloc.vec.Vec.new Usize) source.deref (by
        simp [alloc.vec.Vec.new,deref_val]))
    have same : v = source := by
      apply alloc.vec.Vec.ext
      simpa [alloc.vec.Vec.new,deref_val] using contents
    subst v
    obtain ⟨path,push,_⟩ := spec_imp_exists (alloc.vec.Vec.push_spec source k small)
    left
    exact ⟨path,push,by simp [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,copy,push],
      by simpa only [hc] using alive,by simpa only [hc] using success⟩

/-- The append protocol of the report buffer discards the returned index.
The three traversal vectors share this operation by definitional equality. -/
def slotWrite {α : Type} (allocator : eval.storage.Storage M) (s : M)
    (queue : alloc.vec.Vec α) (value : α) :
    Result (core.result.Result Unit eval.storage.Stop × M × alloc.vec.Vec α) := do
  let (r,s',v) ← eval.storage.append allocator s queue value
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ => ok (.Ok (),s',v)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let reason ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame eval.storage.Stop) residual
    ok (reason,s',v)

theorem checked_slot_at {available : Nat} {α : Type} {queue : alloc.vec.Vec α}
    (physical : AtCapacity available host m live stride state prior queue) (pos : α)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (small : queue.val.length < Usize.max) :
    let history := prior ++ appendEvents available stride.val queue.val.length
    ∃ next, (∃ v, queue.push pos = ok v ∧
        slotWrite host state queue pos = ok (.Ok (),next,v) ∧
        live next history ∧ Passed m history) ∨
      (∃ reason, slotWrite host state queue pos = ok (.Err reason,next,queue) ∧
        WriteStop m history reason) := by
  obtain ⟨⟨result,next,v⟩,call,post⟩ := spec_imp_exists
    (AtCapacity.append_checked physical pos here passed width small)
  refine ⟨next,?_⟩
  simp only [slotWrite,call,uncurry,bind_ok]
  cases result with
  | Err reason =>
    obtain ⟨kind,same,fail⟩ := post
    change v = queue at same
    right
    refine ⟨reason,?_,?_⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,same,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    specialize fail []
    rw [List.append_nil] at fail
    rcases kind with rfl | rfl
    · exact ⟨_,.inl ⟨rfl,fail⟩⟩
    · exact ⟨_,.inr ⟨rfl,fail⟩⟩
  | Ok =>
    obtain ⟨_,push,alive,success,_⟩ := post
    left
    exact ⟨v,push,by simp [core.result.Result.Insts.CoreOpsTry.branch,bind_ok],alive,success⟩

theorem checked_slot {α : Type} {queue : alloc.vec.Vec α}
    (physical : g.At host m live stride state prior queue) (pos : α)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (small : queue.val.length < Usize.max) :
    let history := prior ++ g.push stride.val queue.val.length
    ∃ next, (∃ v, queue.push pos = ok v ∧
        slotWrite host state queue pos = ok (.Ok (),next,v) ∧
        live next history ∧ Passed m history) ∨
      (∃ reason, slotWrite host state queue pos = ok (.Err reason,next,queue) ∧
        WriteStop m history reason) :=
  checked_slot_at physical pos here passed width small

/-- A position is inserted precisely at the first free queue slot. On failure
the queue returned by the host is exactly the original queue. -/
theorem checked_position {queue : alloc.vec.Vec plan.scope_reasons.AnnPos}
    (physical : g.At host m live stride state prior queue) (pos : plan.scope_reasons.AnnPos)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (small : queue.val.length < Usize.max) :
    let history := prior ++ g.push stride.val queue.val.length
    ∃ next, (∃ v, queue.push pos = ok v ∧
        ReportBuffer.Blanket.position host state queue pos = ok (.Ok (),next,v) ∧
        live next history ∧ Passed m history) ∨
      (∃ reason, ReportBuffer.Blanket.position host state queue pos = ok (.Err reason,next,queue) ∧
        WriteStop m history reason) :=
  checked_slot physical pos here passed width small

end Lemma.Link.SC
