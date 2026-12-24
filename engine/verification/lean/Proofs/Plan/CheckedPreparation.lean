module
public import Proofs.Plan.CheckedCalls
public import Proofs.Plan.SiteLayout
import Proofs.ListsRefines
import Proofs.Plan.Decisions

/-! Admission and preparation preserve one host history from the first
planning request through the final prepared context. -/

@[expose] public section

open Lemma.Link Lemma.Ir

namespace Lemma.Proofs

section
open Aeneas Aeneas.Std Result Execution PlanRoom

variable {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine}
    {live : M → List Event → Prop} {word entry header root stride app spot : Usize} {g : Execution.CollectionGrowth}
    {initial : M} {prior : List Event} {d : PlanData} {P : Program} {A : Annotations}

/-- The checked planner accepts exactly the same programs and preserves the
complete report set. A stopped call identifies the first denied buffer or
a work demand too large for the target. -/
theorem checkedPlan (physical : PlannerHost host m live word entry header root stride app spot)
    (observations : WalkReady host m live prior d.program d.annotations P A word entry root stride g)
    {reportsPolicy : SC.DiagnosticBuffers}
    (writes : (SC.diagnosticWriter host m live (prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations P A word entry header root stride app spot g)
      word reportsPolicy P A).Observed d.program d.annotations
        (SC.diagnosticOutput (plan.plan d.program d.annotations)))
    (here : live initial prior) (passed : Passed m prior)
    (rep : PlanRep d P A) (sized : PlanSized d.program d.annotations P A)
    (hp : P.Representable) (ha : Annotations.Representable P A) :
    let events := prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations P A word entry header root stride app spot g ++
      (SC.diagnosticWriter host m live (prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations P A word entry header root stride app spot g)
      word reportsPolicy P A).diagnosticStorage d.program d.annotations
        (SC.diagnosticOutput (plan.plan d.program d.annotations))
    (runChecked m events (planWork P A) (plan.try_plan host d.program d.annotations initial)).Meets
      m (events ++ demand (planWork P A)) (fun verdict =>
        (verdict = .Ok () ↔ Accepted P A) ∧
        ∀ rs, verdict = .Err rs → (∃ xs, List.Forall₂ ReportRep rs.val xs) ∧
          ∀ xs, List.Forall₂ ReportRep rs.val xs →
            xs.Nodup ∧ xs ≠ [] ∧ (∀ x, x ∈ xs ↔ x ∈ Reports P A) ∧
              xs.Pairwise (Report.Before P A)) := by
  obtain ⟨r,old,post⟩ := planRefines_of roomRefines d P A rep hp ha
  apply ((checked_calls physical here passed rep hp ha).1 g observations reportsPolicy writes).meets physical.counting.width old
  cases r with
  | Err reason => exact ⟨post.1,post.2 sized⟩
  | Ok verdict =>
    cases verdict with
    | Ok u =>
      cases u
      exact ⟨⟨fun _ => post.1,fun _ => rfl⟩,fun _ h => nomatch h⟩
    | Err rs =>
      exact ⟨iff_of_false (by simp) post.1,fun _ h => by cases h; exact post.2⟩

theorem checkedLists {buffers : SearchBuffers}
    (search : ListReady host m live prior d.program d.annotations P word entry buffers)
    (physical : PlannerHost host m live word entry header root stride app spot)
    (here : live initial prior) (passed : Passed m prior)
    (rep : PlanRep d P A) (sized : PlanSized d.program d.annotations P A)
    (hp : P.Representable) (ha : Annotations.Representable P A) (accepted : Accepted P A) :
    let events := prior ++ roomEvents d.program d.annotations word entry ++
      lookupStorage d.program d.annotations P word entry buffers true
    (runChecked m events (planWork P A)
      (plan.input_lists.try_missing_list_fallback host d.program d.annotations initial)).Meets
      m (events ++ demand (planWork P A)) (fun found =>
        (found = none ↔ ListsNeverMissing P A) ∧
        (∀ d l, found = some (d, l) → MissingAt P d.val (P.InputMember A d.val) l.val) ∧
        found.map (fun p => (p.1.val, p.2.val)) = P.firstMissingList A) := by
  obtain ⟨r,old,post⟩ := listsRefines_of roomRefines d P A rep hp ha accepted
  apply ((checked_calls physical here passed rep hp ha).2 buffers search accepted).meets physical.counting.width old
  cases r with
  | Err reason => exact ⟨post.1,post.2 sized⟩
  | Ok => exact post

theorem checkedPrepared {data : CtxData} {c : Ctx}
    {node : Usize} {growth : Execution.Growth}
    {buffers : SearchBuffers}
    (storage : PrepareReady host m live prior data.program data.annotations c.prog word entry node growth buffers)
    (physical : PlannerHost host m live word entry header root stride app spot)
    (here : live initial prior) (passed : Passed m prior)
    (rep : CtxDataRep data c) (sized : PlanSized data.program data.annotations c.prog c.ann)
    (hc : c.Representable) (accepted : Accepted c.prog c.ann) :
    let events := prior ++ roomEvents data.program data.annotations word entry ++
      lookupStorage data.program data.annotations c.prog word entry buffers false ++
      (sizeStorage growth node word data.program data.annotations ++ postUnits data.program data.annotations word entry buffers)
    (runChecked m events (planWork c.prog c.ann)
      (eval.context.Prepared.try_new host data.program data.annotations initial)).Meets
      m (events ++ demand (planWork c.prog c.ann)) (fun prepared => c.Fits ∧
        ∃ ctx, eval.context.Ctx.new prepared data.request = ok ctx ∧
          CtxRep ctx data.heap c ∧ WfCtx ctx data.heap) := by
  have input : PlanRep ⟨data.program,data.annotations⟩ c.prog c.ann :=
    ⟨rep.1,rep.2.1,rep.2.2.1,rep.2.2.2.1,rep.2.2.2.2.1⟩
  obtain ⟨r,old,post⟩ := Encode.newRefines_of roomRefines data c rep hc accepted
  apply (checked_prepare physical.counting storage here passed input hc.1 hc.2.1 accepted).meets physical.counting.width old
  cases r with
  | Err reason => exact ⟨post.1,post.2 sized⟩
  | Ok => exact post

end

open Aeneas Aeneas.Std Result Execution PlanRoom in
/-- Each successful admission stage supplies the history for the next. The
prepared value is exactly the one used by the context and evaluation proofs. -/
theorem checkedPreparation {M : Type} {host : eval.storage.Storage M}
    {m : Execution.Machine} {live : M → List Event → Prop} {word entry header root stride app spot : Usize} {g : Execution.CollectionGrowth}
    {N : Type} {prepare : eval.storage.Storage N} {readyAt : N → List Event → Prop}
    {transfer : M → N} {ready : N} {initial planned listed : M} {prior : List Event} {d : CtxData} {c : Ctx}
    {p : eval.context.Prepared}
    {node : Usize} {growth : Execution.Growth}
    {buffers preparedBuffers : SearchBuffers}
    (observations : WalkReady host m live prior d.program d.annotations c.prog c.ann word entry root stride g)
    {reportsPolicy : SC.DiagnosticBuffers}
    (writes : (SC.diagnosticWriter host m live (prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations c.prog c.ann word entry header root stride app spot g)
      word reportsPolicy c.prog c.ann).Observed d.program d.annotations
        (SC.diagnosticOutput (plan.plan d.program d.annotations)))
    (handover : Transfers live readyAt transfer)
    (counting : CountingHost prepare m readyAt word entry)
    (capacity : LoadReady host prepare m live readyAt prior d.program d.annotations
      c.prog c.ann word entry header root stride app spot node g reportsPolicy growth buffers preparedBuffers)
    (physical : PlannerHost host m live word entry header root stride app spot)
    (here : live initial prior) (passed : Passed m prior)
    (rep : CtxDataRep d c) (hc : c.Representable)
    (verdict : plan.try_plan host d.program d.annotations initial = ok (.Ok (.Ok ()),planned))
    (lists : plan.input_lists.try_missing_list_fallback host d.program d.annotations planned =
      ok (.Ok none,listed))
    (prepared : eval.context.Prepared.try_new prepare d.program d.annotations (transfer listed) =
      ok (.Ok p,ready)) :
    let events := roomEvents d.program d.annotations word entry
    let history := prior ++ events ++ reportStorage d.program d.annotations c.prog c.ann word entry header root stride app spot g ++
      (SC.diagnosticWriter host m live (prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations c.prog c.ann word entry header root stride app spot g)
      word reportsPolicy c.prog c.ann).diagnosticStorage d.program d.annotations
        (alloc.vec.Vec.new plan.reports.Report) ++ events ++
      lookupStorage d.program d.annotations c.prog word entry buffers true ++ events ++
      lookupStorage d.program d.annotations c.prog word entry preparedBuffers false ++
      (sizeStorage growth node word d.program d.annotations ++ postUnits d.program d.annotations word entry preparedBuffers)
    readyAt ready history ∧ Passed m history ∧
    plan.plan d.program d.annotations = ok (.Ok (.Ok ())) ∧
    plan.input_lists.missing_list_fallback d.program d.annotations = ok (.Ok none) ∧
    eval.context.Prepared.new d.program d.annotations = ok (.Ok p) ∧
    Accepted c.prog c.ann ∧ ListsNeverMissing c.prog c.ann ∧ c.Fits ∧
    ∃ ctx, eval.context.Ctx.new p d.request = ok ctx ∧ CtxRep ctx d.heap c ∧ WfCtx ctx d.heap := by
  let data : PlanData := ⟨d.program,d.annotations⟩
  have input : PlanRep data c.prog c.ann :=
    ⟨rep.1,rep.2.1,rep.2.2.1,rep.2.2.2.1,rep.2.2.2.2.1⟩
  obtain ⟨r,old,valid⟩ := planRefines_of roomRefines data c.prog c.ann input hc.1 hc.2.1
  obtain ⟨first,live1,pass1⟩ :=
    ((checked_calls physical here passed input hc.1 hc.2.1).1 g observations reportsPolicy writes).success old verdict
  rw [first] at live1 pass1
  rw [first,ok.injEq] at old
  subst r
  have accepted : Accepted c.prog c.ann := valid.1
  obtain ⟨q,priorList,found⟩ := listsRefines_of roomRefines data c.prog c.ann input hc.1 hc.2.1 accepted
  obtain ⟨second,live2,pass2⟩ :=
    ((checked_calls physical live1 pass1 input hc.1 hc.2.1).2 buffers capacity.1 accepted).success priorList lists
  rw [second,ok.injEq] at priorList
  subst q
  obtain ⟨r,make,post⟩ := Encode.newRefines_of roomRefines d c rep hc accepted
  obtain ⟨third,live3,pass3⟩ :=
    (checked_prepare counting capacity.2 (handover live2) pass2 input hc.1 hc.2.1 accepted).success make prepared
  change eval.context.Prepared.new d.program d.annotations = ok (.Ok p) at third
  rw [third,ok.injEq] at make
  subst r
  exact ⟨live3,pass3,first,second,third,accepted,found.1.mp rfl,post⟩

end Lemma.Proofs
