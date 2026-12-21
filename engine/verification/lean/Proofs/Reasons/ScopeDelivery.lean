module
public import Proofs.Reasons.AssembleReports

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC

abbrev Verdict := core.result.Result Unit ReportsVec
abbrev Admission := core.result.Result Verdict eval.storage.Stop

/-- Only a rejection has diagnostic output. A successful admission and
a room stop each have the empty suffix. -/
noncomputable def diagnosticOutput (ordinary : Result Admission) : ReportsVec :=
  match okOpt ordinary with
  | some (.Ok (.Err rs)) => rs
  | _ => alloc.vec.Vec.new plan.reports.Report

theorem diagnostic_finish {v : Verdict} {rs : ReportsVec}
    (call : plan.finish rs = ok v) : diagnosticOutput (ok (.Ok v)) = rs := by
  unfold plan.finish at call
  by_cases empty : rs.val = []
  · simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, empty] at call
    subst v
    apply alloc.vec.Vec.ext
    rw [empty]
    rfl
  · simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, empty] at call
    subst v
    rfl

theorem written_of_run {d : PlanData} {P : Program} {A : Annotations}
    (rep : PlanRep d P A) (inputs : PlanInputs d.program d.annotations P A)
    {rs : ReportsVec} {sh : plan.Shared} {all : alloc.vec.Vec plan.reports.Spot}
    (ordinary : plan.reports d.program d.annotations = ok rs)
    (created : plan.Shared.new d.program d.annotations = ok sh)
    (spots : plan.spots d.program sh.members (alloc.vec.Vec.new plan.reports.Spot) = ok all) :
    ReportsWritten P A d.program d.annotations sh all rs := by
  obtain ⟨v,run,_,_,_,x,y,make,listed,trace⟩ :=
    reports_checked d P A rep inputs.2.2.2.2.1 inputs.2.2.2.2.2.1 inputs.2.2.2.2.2.2
  rw [ordinary,ok.injEq] at run
  rw [created,ok.injEq] at make
  subst v x
  rw [spots,ok.injEq] at listed
  subst y
  exact trace

end Lemma.Link.SC
