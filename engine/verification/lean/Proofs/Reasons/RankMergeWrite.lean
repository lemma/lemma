module
public import Proofs.Reasons.ScopeSequence
public import Proofs.Reasons.RankingProgress

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open DiscoveryWriter DiagnosticAction plan.reports

variable {M : Type} {w : Writer M} {out : ReportsVec}

theorem Tracks.slot (kind : DiagnosticSlot) (width : w.machine.bits = Usize.numBits) (invalid : w.invalid)
    (queue : alloc.vec.Vec (slotType kind)) (item : slotType kind)
    (room : queue.val.length < slotLimit kind) (space : queue.val.length < Usize.max)
    {left : core.result.Result Unit eval.storage.Stop × Unit × alloc.vec.Vec (slotType kind) → Emission Unit}
    {right : core.result.Result Unit eval.storage.Stop × M × alloc.vec.Vec (slotType kind) → Emission M}
    (stops : ∀ reason s, right (.Err reason,s,queue) = ok (.Err reason,s))
    (tail : ∀ v, queue.push item = ok v →
      w.Tracks out (left (.Ok (),(),v)) (fun s => right (.Ok (),s,v))) :
    w.Tracks out (Std.bind (do let v ← queue.push item; ok (core.result.Result.Ok (),(),v)) left)
      (fun state => Std.bind (slotWrite w.host state queue item) right) := by
  intro result direct
  obtain ⟨v,push,_⟩ := Lemma.Proofs.spec_imp_exists (alloc.vec.Vec.push_spec queue item space)
  simp only [push,bind_ok] at direct
  obtain ⟨final,eq,rest⟩ := tail v push result direct
  refine ⟨final,eq,?_⟩
  intro base
  let action := DiagnosticAction.slot kind (w.slotGrowth kind base) (w.slotSize kind).val queue.val.length
  let seen := base ++ (w.slotGrowth kind base).push (w.slotSize kind).val queue.val.length
  obtain ⟨later,span,valid,schedule,emit⟩ := rest seen
  refine ⟨action :: later,span,?_,?_,?_⟩
  · intro g ps atQueue
    exact valid g ps ((List.mem_cons.mp atQueue).resolve_left (by simp [action]))
  · refine ⟨⟨rfl,invalid,rfl,room⟩,?_⟩
    simpa only [history,action,events,List.append_nil,seen] using schedule
  intro state obs here passed
  have split : w.history base out.val.length (action :: later) =
      w.history seen out.val.length later := by
    simp [history,action,events,seen]
  rw [split]
  have next := obs.2
  simp only [history,events,List.append_nil] at next
  obtain ⟨mid,⟨buffer,write,run,alive,success⟩ | ⟨reason,run,failed⟩⟩ :=
    checked_slot (obs.1 queue rfl state here passed) item here passed width space
  · rw [push,ok.injEq] at write
    subst buffer
    simp only [run,bind_ok]
    exact emit mid next alive success
  · refine ⟨mid,.inr ⟨reason,?_,failed.append _⟩⟩
    simp only [run,bind_ok,stops]

theorem Tracks.merge_slot (width : w.machine.bits = Usize.numBits) (invalid : w.invalid)
    (queue : RankFailures) (item : RankFailure)
    (room : queue.val.length < 2 * nodeLimit) (space : queue.val.length < Usize.max)
    {left : core.result.Result Unit eval.storage.Stop × Unit × RankFailures → Emission Unit}
    {right : core.result.Result Unit eval.storage.Stop × M × RankFailures → Emission M}
    (stops : ∀ reason s, right (.Err reason,s,queue) = ok (.Err reason,s))
    (tail : ∀ v, queue.push item = ok v →
      w.Tracks out (left (.Ok (),(),v)) (fun s => right (.Ok (),s,v))) :
    w.Tracks out (Std.bind (directReports.rank_failure () queue item) left)
      (fun state => Std.bind ((ReportBuffer.Blanket w.host).rank_failure state queue item) right) := by
  exact Tracks.slot .merge width invalid queue item room space stops tail

end Lemma.Link.SC.Writer
