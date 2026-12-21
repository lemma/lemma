module
public import Specification.Link.Plan
public import Specification.Link.ReasonsScope
public import Specification.Link.ReasonsTyping
public import Specification.Link.ReasonsRanking
public import Proofs.Reasons.AssembleStep
public import Proofs.Reasons.AssembleHoldsAll

/-! The kind steps of `plan::reports` at a spot: each function of a kind, given what the assembly has
(the shared data of `Shared::new`, the decisions, the capacity of the reports), appends exactly the
reports of its kind at the spot (`KindStep`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- What the loop of `plan::reports` has at every spot: the plan data, the shared data, and the
capacity of the reports. -/
structure AsmEnv (d : PlanData) (P : Program) (A : Annotations)
    (sh : plan.Shared) : Prop where
  rep : PlanRep d P A
  prog : P.Fits
  ann : Annotations.Fits P A
  data : DataRoom d.program d.annotations
  shNew : plan.Shared.new d.program d.annotations = .ok sh
  env : Env d.program d.annotations P A sh
  cap : ∀ ys : List Report, ys.Nodup → (∀ y ∈ ys, y ∈ Reports P A) → ys.length ≤ Usize.max / 2

theorem AsmEnv.inputs {d : PlanData} {P : Program} {A : Annotations}
    {sh : plan.Shared} (X : AsmEnv d P A sh) : PlanInputs d.program d.annotations P A :=
  ⟨X.rep.1, X.rep.2.1, X.rep.2.2.1, X.rep.2.2.2.1, X.prog, X.ann, X.data⟩


theorem not_kindBefore_scope (k' : Rejection) : ¬ KindBefore k' .scope := by
  rintro ⟨i, j, hi, hj, hij⟩
  have : j = 0 := by
    have h := (List.getElem?_eq_some_iff.mp hj)
    obtain ⟨hl, he⟩ := h
    simp only [rejectionOrder] at hl he
    match j, hl, he with
    | 0, _, _ => rfl
    | 1, _, he => simp at he
    | 2, _, he => simp at he
  omega

theorem scopeStep (hS : Decide.reasonsScope) {d : PlanData} {P : Program} {A : Annotations}
    {sh : plan.Shared} (X : AsmEnv d P A sh) (s : plan.reports.Spot) (S : Spot)
    (hs : SpotRep s S) (hin : InProg P S) (out : alloc.vec.Vec plan.reports.Report)
    (hout : out.val.length ≤ Usize.max / 2) :
    ∃ v, plan.reasons.scope_reasons plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer
      d.program d.annotations sh s out () = ok (.Ok v,()) ∧ KindStep P A S .scope out (ok v) := by
  obtain ⟨b, hb, hbi⟩ := holds_spec X.env s S hs hin plan.reports.Rejection.Scope
    (fun k' hk' => absurd hk' (not_kindBefore_scope k'))
  obtain ⟨out', hout', new, hnew, h1, h2, h3⟩ := hS d.program d.annotations sh P A s S out
    X.inputs X.env.hsh.sealed X.env.hsh.indexes hs hout ⟨b, hb.1, hbi⟩
  refine ⟨out', hout', out', new, rfl, hnew, fun r hr => ?_, fun x hx hxs hxk => h2 x hx hxk hxs, h3⟩
  obtain ⟨x, hx, hrx, hk, hsp⟩ := h1 r hr
  exact ⟨x, hx, hsp, hk, hrx⟩

theorem typingStep (hT : Decide.reasonsTyping) {d : PlanData} {P : Program} {A : Annotations}
    {sh : plan.Shared} (X : AsmEnv d P A sh) (s : plan.reports.Spot) (S : Spot)
    (hs : SpotRep s S) (out : alloc.vec.Vec plan.reports.Report)
    (hout : out.val.length ≤ Usize.max / 2) :
    ∃ v, plan.reasons.typing_reasons plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer
      d.program d.annotations sh s out () = ok (.Ok v,()) ∧ KindStep P A S .typing out (ok v) := by
  obtain ⟨out', hout', new, hnew, h1, h2, h3⟩ := hT d P A X.rep X.prog X.ann X.data sh X.shNew
    s S hs out hout
  refine ⟨out', hout', out', new, rfl, hnew, fun r hr => ?_, fun x hx hxs hxk => h2 x hx hxk hxs, h3⟩
  obtain ⟨x, hx, hk, hsp, hrx⟩ := h1 r hr
  exact ⟨x, hx, hsp, hk, hrx⟩

theorem inProgram_of_inProg {P : Program} {S : Spot} (h : InProg P S) : Lemma.Link.Spot.InProgram P S := by
  cases S with
  | program => trivial
  | measure m => trivial
  | definition d => trivial
  | member d l =>
    obtain ⟨D, hD, -⟩ := h
    exact (List.getElem?_eq_some_iff.mp hD).1
  | size d m u =>
    obtain ⟨D, hD, -⟩ := h
    exact (List.getElem?_eq_some_iff.mp hD).1

theorem rankingStep (hR : Decide.reasonsRanking) {d : PlanData} {P : Program} {A : Annotations}
    {sh : plan.Shared} (X : AsmEnv d P A sh) (s : plan.reports.Spot) (S : Spot)
    (hs : SpotRep s S) (hin : InProg P S) (out : alloc.vec.Vec plan.reports.Report)
    (hout : out.val.length ≤ Usize.max / 2) :
    ∃ v, plan.reasons.ranking_reasons plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer
      d.program d.annotations sh s out () = ok (.Ok v,()) ∧ KindStep P A S .ranking out (ok v) := by
  obtain ⟨out', hout', new, hnew, h1, h2, h3⟩ := hR d P A X.rep X.prog X.ann X.data sh X.env.hsh.indexes s S out
    hs (inProgram_of_inProg hin) hout
  exact ⟨out', hout', out', new, rfl, hnew, h1, fun x hx hxs hxk => h2 x hx hxs hxk, h3⟩

end Lemma.Link
