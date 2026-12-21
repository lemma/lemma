module
public import Proofs.Plan.Pl2Base
public import Proofs.Reasons.PositionStorage
public import Proofs.Reasons.Discovery

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC

open plan.reports plan.typing_reasons

variable {M : Type} {host : eval.storage.Storage M} {m : Machine} {state : M}
  {prior : List Event} {live : M → List Event → Prop} {stride word : Usize} {g : Growth}

/-- A denied queue slot returns the original queue, including when a
successful path allocation preceded the denial. -/
def pathSlot {E : Type} (storage : eval.storage.Storage M) (state : M)
    (queue : alloc.vec.Vec E) (source : alloc.vec.Vec Usize) (index : Usize)
    (item : alloc.vec.Vec Usize → E) := do
  let (r,next) ← ReportBuffer.Blanket.child_path storage state source.deref index
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue path => slotWrite storage next queue (item path)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let reason ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame eval.storage.Stop) residual
    ok (reason,next,queue)

theorem checked_path_slot {E : Type} (physical : FreshHost Usize host m live word)
    (queue : alloc.vec.Vec E) (source : alloc.vec.Vec Usize) (index : Usize)
    (item : alloc.vec.Vec Usize → E) (short : source.val.length < Usize.max)
    (space : queue.val.length < Usize.max)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (observe : ∀ mid, let seen := prior ++ freshEvents (source.val.length + 1) word.val
                      live mid seen → Passed m seen → g.At host m live stride mid seen queue) :
    let history := prior ++ freshEvents (source.val.length + 1) word.val ++
      g.push stride.val queue.val.length
    let run := pathSlot host state queue source index item
    ∃ next, (∃ path v, source.push index = ok path ∧
        queue.push (item path) = ok v ∧ run = ok (.Ok (),next,v) ∧
        live next history ∧ Passed m history) ∨
      (∃ reason, run = ok (.Err reason,next,queue) ∧ WriteStop m history reason) := by
  unfold pathSlot
  obtain ⟨mid,⟨path,extended,copy,liveMid,passedMid⟩ | ⟨reason,denied,kind,failed⟩⟩ :=
    checked_child_path physical source index short here passed width
  · rw [copy]
    obtain ⟨next,⟨v,push,call,liveNext,passedNext⟩ | ⟨reason,refused,stop⟩⟩ :=
      checked_slot (observe mid liveMid passedMid) (item path)
        liveMid passedMid width space
    · exact ⟨next,.inl ⟨path,v,extended,push,by simpa [core.result.Result.Insts.CoreOpsTry.branch] using call,liveNext,passedNext⟩⟩
    · exact ⟨next,.inr ⟨reason,by simpa [core.result.Result.Insts.CoreOpsTry.branch] using refused,stop⟩⟩
  · refine ⟨mid,.inr ⟨reason,?_,?_⟩⟩
    · simp [denied,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rcases kind with rfl | rfl
      · exact ⟨_,.inl ⟨rfl,failed _⟩⟩
      · exact ⟨_,.inr ⟨rfl,failed _⟩⟩

theorem checked_pending_child (physical : FreshHost Usize host m live word)
    (queue : alloc.vec.Vec Pending) (parent index expr : Usize)
    {ready : M} (head : Option ir.syntax.Ty) (scope : plan.typing.Scope) (alive : Bool) (source : Pending)
    (hit : queue.val[parent.val]? = some source) (short : source.path.val.length < Usize.max)
    (space : queue.val.length < Usize.max)
    (call : ReportBuffer.Blanket.child_scope host state source.scope head = ok (.Ok scope,ready))
    (here : live ready prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (observe : ∀ mid, let seen := prior ++ freshEvents (source.path.val.length + 1) word.val
                      live mid seen → Passed m seen → g.At host m live stride mid seen queue) :
    let history := prior ++ freshEvents (source.path.val.length + 1) word.val ++
      g.push stride.val queue.val.length
    let run := push_child (ReportBuffer.Blanket host) state queue parent index expr head alive
    ∃ next, (∃ path v, source.path.push index = ok path ∧
        queue.push {expr,scope,path,alive} = ok v ∧ run = ok (.Ok (),next,v) ∧
        live next history ∧ Passed m history) ∨
      (∃ reason, run = ok (.Err reason,next,queue) ∧ WriteStop m history reason) := by
  simp only [push_child,alloc.vec.Vec.index_slice_index,vec_idx parent hit,call,bind_ok,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch]
  exact checked_path_slot physical queue source.path index
    (fun path => {expr,scope,path,alive}) short space here passed width observe

end Lemma.Link.SC
