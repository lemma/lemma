module
public import Proofs.Plan.CheckedCalls
public import Proofs.Reasons.ScopeLayout
import Proofs.Plan.Room

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom
open HeapSpec SC

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {state : M} {prior : List Event} {live : M → List Event → Prop}
  {word entry header root stride app spot : Usize} {g : CollectionGrowth}

/-- On a 64-bit target the checked planner returns the full verdict, including
the ordered diagnostics on rejection, whenever the host grants its writes. -/
theorem diagnostic_grants64 {d : PlanData} {P : Program} {A : Annotations}
    (physical : PlannerHost host m live word entry header root stride app spot)
    (observations : WalkReady host m live prior d.program d.annotations P A word entry root stride g)
    {reportsPolicy : SC.DiagnosticBuffers}
    (writes : (SC.diagnosticWriter host m live (prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations P A word entry header root stride app spot g)
      word reportsPolicy P A).Observed d.program d.annotations
        (SC.diagnosticOutput (plan.plan d.program d.annotations)))
    (here : live state prior) (passed : Passed m prior)
    (rep : PlanRep d P A) (hp : P.Representable) (ha : Annotations.Representable P A)
    (wide : Usize.numBits = 64) (small : reportsPolicy.size.val ≤ 128)
    (positionSize : reportsPolicy.position.val ≤ Usize.numBits)
    {v : Verdict} (call : plan.plan d.program d.annotations = ok (.Ok v)) :
    let history := prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations P A word entry header root stride app spot g ++
      (SC.diagnosticWriter host m live (prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations P A word entry header root stride app spot g)
      word reportsPolicy P A).diagnosticStorage d.program d.annotations
        (SC.diagnosticOutput (plan.plan d.program d.annotations))
    (∃ next, plan.try_plan host d.program d.annotations state = ok (.Ok v,next) ∧ live next history) ↔
      Granted m history := by
  have proof := (checked_calls physical here passed rep hp ha).1 g observations reportsPolicy writes
  constructor
  · rintro ⟨next,okCall,_⟩
    exact (passed_iff.mp (proof.success call okCall).2.2).2.2
  intro grants
  rcases proof with same | ⟨next,n,err,prefixOk,failure,_⟩
  · obtain ⟨next,run,alive,_⟩ := same.of_grants call grants
    exact ⟨next,run,alive⟩
  have layouts : Addressable m.bits ((SC.diagnosticWriter host m live (prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations P A word entry header root stride app spot g)
      word reportsPolicy P A).diagnosticStorage d.program d.annotations
        (SC.diagnosticOutput (plan.plan d.program d.annotations))) := by
    rw [physical.counting.width,call]
    obtain ⟨res,room,fit⟩ := roomRefines _ _ _ _ rep.1 rep.2.1 rep.2.2.1 rep.2.2.2.1 hp ha
    unfold plan.plan at call
    cases res with
    | Err stop =>
      simp [room,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at call
    | Ok result =>
      cases result
      simp only [room,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at call
      obtain ⟨value,hv,eq⟩ := (bind_eq_ok ..).mp call
      cases ok_injective eq
      unfold plan.verdict at hv
      obtain ⟨reports,run,finish⟩ := (bind_eq_ok ..).mp hv
      rw [diagnostic_finish finish]
      have inputs : PlanInputs d.program d.annotations P A :=
        ⟨rep.1,rep.2.1,rep.2.2.1,rep.2.2.2.1,fit⟩
      let base := prior ++ roomEvents d.program d.annotations word entry ++
        reportStorage d.program d.annotations P A word entry header root stride app spot g
      have trace := diagnostic_delivery base reportsPolicy physical.counting.words
        physical.counting.width rep inputs room run
      apply DiagnosticAction.layout
      · have result := report_writes_layout64 rep hp ha fit.1 fit.2.1 fit.2.2 wide
          physical.counting.small small reportsPolicy.growth run
        rw [trace.1.events] at result
        exact result
      · intro growth queue mem
        exact (trace.2.1 growth queue mem).2 growth _ _ physical.counting.small positionSize
      · intro kind s writes mem
        rw [wide]
        exact trace.2.2.1.layout physical.counting.small kind (reportsPolicy.entrySize kind)
          (reportsPolicy.failureSize kind) s writes mem
      · intro kind growth stride count mem
        rw [wide]
        exact trace.2.2.1.slot_layout (reportsPolicy.failureSize .ranking) kind growth stride count mem
      · intro req mem
        rw [wide]
        exact trace.2.2.1.inference_layout req mem
  obtain ⟨before,e,after,eq,stop,pass⟩ := failure
  cases e with
  | allocate bytes =>
    have mem : Event.allocate bytes ∈ _ := List.mem_append_right before
      (List.mem_cons_self (a := Event.allocate bytes) (l := after))
    rw [← eq] at mem
    have fits := (passed_iff.mp prefixOk).2.1.append layouts
    simp [Event.check,fits.2 bytes mem] at stop
  | _ => simp [Event.check] at stop

end Lemma.Link.PlanRoom
