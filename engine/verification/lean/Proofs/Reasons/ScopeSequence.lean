module
public import Proofs.Reasons.ScopeHistory
public import Proofs.Heap.Bind

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open HeapSpec

/-- The error branch of a report write returns the host at the refused slot. -/
macro "typing_stop" : tactic => `(tactic|
  (intros
   simp [uncurry, core.result.Result.Insts.CoreOpsTry.branch,
     core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
     core.convert.FromSame.from]))


variable {M : Type} {w : Writer M}

/-- A successful direct traversal determines the prefix and all requested
writes of the checked traversal, including when a later write fails. -/
def Tracks (w : Writer M) (out : ReportsVec) (direct : Emission Unit)
    (run : M → Emission M) : Prop :=
  ∀ result, direct = ok (result,()) → ∃ v, result = .Ok v ∧ w.Follows out v run

theorem Tracks.read {out : ReportsVec} {α : Type} {x : Result α}
    {left : α → Emission Unit} {right : M → α → Emission M}
    (tail : ∀ a, x = ok a → w.Tracks out (left a) (fun s => right s a)) :
    w.Tracks out (Std.bind x left) (fun s => Std.bind x (right s)) := by
  intro result direct
  obtain ⟨a,step,more⟩ := (bind_eq_ok ..).mp direct
  simp only [step,bind_ok]
  exact tail a step result more

theorem Tracks.bind {out : ReportsVec} {op : Emission Unit} {run : M → Emission M}
    {left : core.result.Result ReportsVec eval.storage.Stop × Unit → Emission Unit}
    {right : core.result.Result ReportsVec eval.storage.Stop × M → Emission M}
    (first : w.Tracks out op run)
    (stops : ∀ reason s, right (.Err reason,s) = ok (.Err reason,s))
    (tail : ∀ v, op = ok (.Ok v,()) → w.Tracks v (left (.Ok v,())) (fun s => right (.Ok v,s))) :
    w.Tracks out (Std.bind op left) (fun s => Std.bind (run s) right) := by
  intro result direct
  obtain ⟨⟨r,⟨⟩⟩,step,more⟩ := (bind_eq_ok ..).mp direct
  obtain ⟨mid,rfl,observed⟩ := first r step
  obtain ⟨v,eq,rest⟩ := tail mid step result more
  refine ⟨v,eq,observed.thenRun rest ?_ ?_⟩
  · intro s next made
    simp only [made,bind_ok]
  · intro s next reason denied
    simp only [denied,bind_ok,stops]

theorem tracks_stay (w : Writer M) (out : ReportsVec) :
    w.Tracks out (ok (.Ok out,())) (fun s => ok (.Ok out,s)) := by
  intro result direct
  exact ⟨out,(congrArg Prod.fst (ok_injective direct)).symm,w.stays out⟩

theorem tracks_add (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits)
    (out : ReportsVec) (spot : plan.reports.Spot) (start : Usize) (holds : Bool)
    (fault : plan.scope_reasons.Fault) (path : alloc.vec.Vec Usize) :
    w.Tracks out (plan.scope_reasons.add directReports ((),out) (spot,start) holds fault path.deref)
      (fun s => plan.scope_reasons.add (plan.reports.ReportBuffer.Blanket w.host)
        (s,out) (spot,start) holds fault path.deref) :=
  fun _ => follows_add physical width

end Lemma.Link.SC.Writer
