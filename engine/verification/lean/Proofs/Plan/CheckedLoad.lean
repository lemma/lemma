module
public import Proofs.Plan.CheckedPreparation
import Proofs.Plan.Decisions

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom
open HeapSpec SC

variable {M α : Type} {host : eval.storage.Storage M} {m : Machine}
  {state : M} {prior : List Event} {live : M → List Event → Prop}
  {word entry header root stride app spot node : Usize} {g : CollectionGrowth} {growth : Growth}

private theorem WithLayout.outcome {base extra history : List Event}
    {ordinary : Result (core.result.Result α eval.storage.Stop)}
    {checked : Result (core.result.Result α eval.storage.Stop × M)}
    (same : WithLayout base extra m live history ordinary checked)
    {r : core.result.Result α eval.storage.Stop} (returns : ordinary = ok r) :
    (∃ next, checked = ok (r,next) ∧ live next history ∧ Passed m history) ∨
    ∃ reason next, checked = ok (.Err reason,next) ∧ GrowthStop m history reason := by
  rcases same with success | ⟨next,bytes,err,_,_,fail⟩
  · obtain ⟨next,done | ⟨err,fail⟩⟩ := success r returns
    · exact .inl ⟨next,done⟩
    · exact .inr ⟨.Refused,next,err,fail⟩
  · exact .inr ⟨.Layout,next,err,bytes,fail⟩

/-- A stop identifies the call that returned it. Each later call must receive
the actual state returned by the preceding successful call. -/
def StoppedLoad (host : eval.storage.Storage M) (state : M) (d : PlanData)
    (reason : eval.storage.Stop) : Prop :=
  (∃ next, plan.try_plan host d.program d.annotations state = ok (.Err reason,next)) ∨
  ∃ planned, plan.try_plan host d.program d.annotations state = ok (.Ok (.Ok ()),planned) ∧
    ((∃ next, plan.input_lists.try_missing_list_fallback host d.program d.annotations planned =
      ok (.Err reason,next)) ∨
    ∃ listed next, plan.input_lists.try_missing_list_fallback host d.program d.annotations planned =
      ok (.Ok none,listed) ∧
      eval.context.Prepared.try_new host d.program d.annotations listed = ok (.Err reason,next))

/-- When the ordinary calls admit and prepare this program, the checked calls
return the same prepared value with the complete grant history or encounter
the first refusal or layout failure on that history. -/
theorem checkedLoad {buffers preparedBuffers : SearchBuffers} {d : PlanData} {P : Program} {A : Annotations}
    {p : eval.context.Prepared} (physical : PlannerHost host m live word entry header root stride app spot)
    (observations : WalkReady host m live prior d.program d.annotations P A word entry root stride g)
    {policy : DiagnosticBuffers}
    (writes : (diagnosticWriter host m live (prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations P A word entry header root stride app spot g)
      word policy P A).Observed d.program d.annotations
        (alloc.vec.Vec.new plan.reports.Report))
    (capacity : LoadReady host host m live live prior d.program d.annotations
      P A word entry header root stride app spot node g policy growth buffers preparedBuffers)
    (here : live state prior) (passed : Passed m prior)
    (rep : PlanRep d P A) (hp : P.Representable) (ha : Annotations.Representable P A)
    (verdict : plan.plan d.program d.annotations = ok (.Ok (.Ok ())))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok (.Ok none))
    (prepared : eval.context.Prepared.new d.program d.annotations = ok (.Ok p)) :
    let events := roomEvents d.program d.annotations word entry
    let base := prior ++ events ++
      reportStorage d.program d.annotations P A word entry header root stride app spot g
    let checks := (diagnosticWriter host m live base word policy P A).diagnosticStorage
      d.program d.annotations (alloc.vec.Vec.new plan.reports.Report)
    let listed := base ++ checks ++ events ++ lookupStorage d.program d.annotations P word entry buffers true
    let indexed := listed ++ events ++ lookupStorage d.program d.annotations P word entry preparedBuffers false
    let history := indexed ++ (sizeStorage growth node word d.program d.annotations ++
      postUnits d.program d.annotations word entry preparedBuffers)
    (∃ s t u, plan.try_plan host d.program d.annotations state = ok (.Ok (.Ok ()),s) ∧
      plan.input_lists.try_missing_list_fallback host d.program d.annotations s = ok (.Ok none,t) ∧
      eval.context.Prepared.try_new host d.program d.annotations t = ok (.Ok p,u) ∧
      live u history ∧ Passed m history) ∨
    ∃ reason, StoppedLoad host state d reason ∧ GrowthStop m history reason := by
  obtain ⟨r,run,result⟩ := planRefines_of roomRefines d P A rep hp ha
  rw [verdict,ok.injEq] at run
  subst r
  have accepted : Accepted P A := result.1
  have one := checked_accepted physical observations writes here passed rep hp ha verdict
  rcases one.outcome verdict with ⟨s,first,hs,ps⟩ | ⟨reason,next,stop,fail⟩
  · have two := (checked_calls physical hs ps rep hp ha).2 buffers capacity.1 accepted
    obtain ⟨t,⟨second,ht,pt⟩ | ⟨err,fail⟩⟩ := two _ lists
    · have three := checked_prepare physical.counting capacity.2 ht pt rep hp ha accepted
      rcases three.outcome prepared with ⟨u,third,hu,pu⟩ | ⟨reason,next,stop,fail⟩
      · exact .inl ⟨s,t,u,first,second,third,hu,pu⟩
      · exact .inr ⟨reason,.inr ⟨s,first,.inr ⟨t,next,second,stop⟩⟩,fail⟩
    · refine .inr ⟨.Refused,.inr ⟨s,first,.inl ⟨t,err⟩⟩,?_⟩
      apply GrowthStop.extend
      apply GrowthStop.extend
      apply GrowthStop.extend
      exact fail
  · exact .inr ⟨reason,.inl ⟨next,stop⟩,
      ((((fail.extend _).extend _).extend _).extend _).extend _⟩

end Lemma.Link.PlanRoom
