module
public import Proofs.Reasons.ScopeWriter

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

variable {M : Type} {w : Writer M}

abbrev Output (M : Type) := core.result.Result Unit eval.storage.Stop × M × ReportsVec

private def resume (next : Output M → Emission M)
    (pair : core.result.Result ReportsVec eval.storage.Stop × M) : Emission M :=
  match pair.1 with
  | .Ok v => next (.Ok (),pair.2,v)
  | .Err reason => ok (.Err reason,pair.2)

private theorem flat_then {inst : plan.reports.ReportBuffer M} (out : ReportsVec)
    (r : plan.reports.Report) (s : M) (next : Output M → Emission M)
    (stop : ∀ reason state v, next (.Err reason,state,v) = ok (.Err reason,state)) :
    Std.bind (inst.report s out r) next = Std.bind (flat inst out r s) (resume next) := by
  unfold flat
  rw [Std.bind_assoc]
  apply congrArg (Std.bind _)
  funext x
  rcases x with ⟨result,state,v⟩
  cases result <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from,resume,stop]

/-- Sequence a new report slot with the rest of the traversal. A refused
slot bypasses the rest, preserving the host returned by the refused write. -/
theorem Tracks.push (width : w.machine.bits = Usize.numBits)
    {out : ReportsVec} {r : plan.reports.Report} (empty : reasonPath r.reason = [])
    {left : Output Unit → Emission Unit} {right : Output M → Emission M}
    (stopL : ∀ reason state v, left (.Err reason,state,v) = ok (.Err reason,state))
    (stopR : ∀ reason state v, right (.Err reason,state,v) = ok (.Err reason,state))
    (next : ∀ v, w.Tracks v (left (.Ok (),(),v)) (fun s => right (.Ok (),s,v))) :
    w.Tracks out (Std.bind (directReports.report () out r) left)
      (fun s => Std.bind ((plan.reports.ReportBuffer.Blanket w.host).report s out r) right) := by
  rw [flat_then out r () left stopL]
  conv => arg -1; ext s; rw [flat_then out r s right stopR]
  apply Tracks.bind (tracks_flat width out r empty)
  · intros; rfl
  · intro v _
    exact next v

end Lemma.Link.SC.Writer
