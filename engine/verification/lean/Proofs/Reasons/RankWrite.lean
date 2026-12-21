module
public import Proofs.Reasons.ScopeWriter
import Proofs.Steps.Replay

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

variable {M : Type} {w : Writer M}

/-- A report with a path first acquires its own copy. Only a successful
copy reaches the report vector, even when that vector has spare capacity. -/
def owned (inst : plan.reports.ReportBuffer M) (out : ReportsVec)
    (path : alloc.vec.Vec Usize) (mk : alloc.vec.Vec Usize → plan.reports.Report)
    (state : M) : Emission M := do
  let (result,next) ← inst.path state path.deref
  match result with
  | .Err reason => ok (.Err reason,next)
  | .Ok copy => flat inst out (mk copy) next

theorem follows_owned (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) {out v : ReportsVec}
    (path : alloc.vec.Vec Usize) (mk : alloc.vec.Vec Usize → plan.reports.Report)
    (payload : reasonPath (mk path).reason = path.val)
    (push : alloc.vec.Vec.push out (mk path) = ok v) :
    w.Follows out v (owned (plan.reports.ReportBuffer.Blanket w.host) out path mk) := by
  have contents := Replay.vec_push_ok_val push
  have small := v.property
  rw [contents,List.length_append,List.length_singleton] at small
  apply single contents
  intro base state atWrite here passed
  dsimp only at atWrite
  rw [payload] at atWrite
  unfold Arrives
  rw [payload]
  simp only [diagnosticEvents,diagnosticPath,Bool.not_false,Bool.and_self,ite_true,← List.append_assoc]
  obtain ⟨mid,copy | failed⟩ := checked_path physical path here passed width
  · obtain ⟨made,alive,success⟩ := copy
    obtain ⟨next,written | stopped⟩ :=
      checked_report (atWrite mid alive) (mk path) alive success width small
    · obtain ⟨other,added,write,after,pass⟩ := written
      rw [push,ok.injEq] at added
      subst other
      exact ⟨next,.inl ⟨by simp [owned,flat,made,write,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch],after,pass⟩⟩
    · obtain ⟨reason,write,why,failure⟩ := stopped
      specialize failure []
      rw [List.append_nil] at failure
      refine ⟨next,.inr ⟨reason,by simp [owned,flat,made,write,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],?_⟩⟩
      rcases why with rfl | rfl
      · exact ⟨_,.inl ⟨rfl,failure⟩⟩
      · exact ⟨_,.inr ⟨rfl,failure⟩⟩
  · obtain ⟨reason,denied,why,failure⟩ := failed
    refine ⟨mid,.inr ⟨reason,by simp [owned,denied,uncurry],?_⟩⟩
    rcases why with rfl | rfl
    · exact ⟨_,.inl ⟨rfl,failure _⟩⟩
    · exact ⟨_,.inr ⟨rfl,failure _⟩⟩

theorem direct_path (path : alloc.vec.Vec Usize) :
    plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.path () path.deref = ok (.Ok path,()) := by
  obtain ⟨v,copy,contents⟩ := Lemma.Proofs.spec_imp_exists (to_vec_usize_spec (alloc.vec.Vec.deref path))
  have same : v = path := by
    apply alloc.vec.Vec.ext
    rw [contents,Lemma.Proofs.deref_val]
  subst v
  simp [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.path,copy]

theorem tracks_owned (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits) (out : ReportsVec)
    (path : alloc.vec.Vec Usize) (mk : alloc.vec.Vec Usize → plan.reports.Report)
    (payload : reasonPath (mk path).reason = path.val) :
    w.Tracks out (owned directReports out path mk ())
      (owned (plan.reports.ReportBuffer.Blanket w.host) out path mk) := by
  intro result direct
  simp only [owned,direct_path,flat,bind_ok,uncurry,
    plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.report,
    Std.bind_assoc,core.result.Result.Insts.CoreOpsTry.branch] at direct
  obtain ⟨v,push,eq⟩ := (HeapSpec.bind_eq_ok ..).mp direct
  exact ⟨v,(congrArg Prod.fst (ok_injective eq)).symm,
    follows_owned physical width path mk payload push⟩

end Lemma.Link.SC.Writer
