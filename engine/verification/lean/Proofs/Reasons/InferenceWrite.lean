module
public import Proofs.Reasons.ScopeSequence
public import Proofs.Reasons.InferenceCalls
public import Proofs.Reasons.ScopePath

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open DiagnosticAction plan.reports

variable {M : Type} {w : Writer M} {out : ReportsVec}

abbrev Inferred (M : Type) := core.result.Result (Option ir.syntax.Ty) eval.storage.Stop × M

open DiscoveryWriter

/-- A diagnostic can check several operands before selecting its next action.
All temporary storage requests stay in the order of the inference calls. -/
theorem Tracks.check {nested : Bool} {α : Type} {run : ReadCall α} {value : α} (calls : Checks run value nested)
    {left : (core.result.Result α eval.storage.Stop × Unit) → Emission Unit}
    {right : (core.result.Result α eval.storage.Stop × M) → Emission M}
    (stops : ∀ reason mid, right (.Err reason,mid) = ok (.Err reason,mid))
    (tail : w.Tracks out (left (.Ok value,())) (fun mid => right (.Ok value,mid))) :
    w.Tracks out (Std.bind (run directReports ()) left) (fun state => Std.bind
      (run (ReportBuffer.Blanket w.host) state) right) := by
  intro result direct
  simp only [calls.1,bind_ok] at direct
  obtain ⟨final,eq,rest⟩ := tail result direct
  refine ⟨final,eq,?_⟩
  intro base
  obtain ⟨req,room,run⟩ := calls.scheduled.requests (nested := nested)
    (fun p => calls.observed p.toObservedHost (fun _ => p)) w.host w.machine w.live
  let requests := req (w.inference base).val base
  let seen := base ++ requests
  obtain ⟨later,span,valid,schedule,emit⟩ := rest seen
  refine ⟨.inference requests :: later,span,?_,?_,?_⟩
  · intro g ps atQueue
    exact valid g ps ((List.mem_cons.mp atQueue).resolve_left (by simp))
  · refine ⟨room _ (w.inference base).property base,?_⟩
    simpa only [history,events,List.append_nil,seen] using schedule
  intro state obs here passed
  have split : w.history base out.val.length (.inference requests :: later) =
      w.history seen out.val.length later := by simp [history,events,seen]
  rw [split]
  have next := obs.2
  simp only [history,events,List.append_nil] at next
  obtain ⟨mid,⟨call,alive,success⟩ | ⟨reason,call,failed⟩⟩ := run _ base obs.1 state here passed
  · simp only [call,bind_ok]
    exact emit mid next alive success
  · refine ⟨mid,.inr ⟨reason,?_,WriteStop.append failed _⟩⟩
    simp only [call,bind_ok,stops]

theorem Tracks.infer {members : eval.table.KeyTable}
    {rp : ir.program.Program} {s : plan.typing.Scope} {l : Usize} {value : Option ir.syntax.Ty}
    (typed : plan.typing.least_with (some members) rp s l = ok value)
    (writes : PlanRoom.InputWrites (some members) rp s none l value)
    {left : Inferred Unit → Emission Unit} {right : Inferred M → Emission M}
    (stops : ∀ reason mid, right (.Err reason,mid) = ok (.Err reason,mid))
    (tail : w.Tracks out (left (.Ok value,())) (fun mid => right (.Ok value,mid))) :
    w.Tracks out (Std.bind (directReports.infer () members rp s none l) left) (fun state => Std.bind
      ((ReportBuffer.Blanket w.host).infer state members rp s none l) right) := by
  exact Tracks.check (Checks.infer typed writes) stops tail

end Lemma.Link.SC.Writer
