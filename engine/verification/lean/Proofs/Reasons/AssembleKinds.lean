module
public import Specification.Link.Plan
public import Specification.Link.ReasonsScope
public import Specification.Link.ReasonsTyping
public import Specification.Link.ReasonsLengths
public import Specification.Link.ReasonsSize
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
structure AsmEnv (d : PlanData) (P : Program) (A : Annotations) (L : Limits)
    (sh : plan.Shared) : Prop where
  rep : PlanRep d P A L
  prog : P.Representable
  ann : Annotations.Representable P A
  lim : L.Representable
  shNew : plan.Shared.new d.program d.annotations d.limits = .ok sh
  env : Env d.program d.annotations P A L d.limits sh
  cap : ∀ ys : List Report, ys.Nodup → (∀ y ∈ ys, y ∈ Reports P A L) → ys.length < 2 ^ 40

theorem AsmEnv.inputs {d : PlanData} {P : Program} {A : Annotations} {L : Limits}
    {sh : plan.Shared} (X : AsmEnv d P A L sh) : PlanInputs d.program d.annotations P A :=
  ⟨X.rep.1, X.rep.2.1, X.rep.2.2.1, X.rep.2.2.2.1, X.prog, X.ann⟩

theorem AsmEnv.occs {d : PlanData} {P : Program} {A : Annotations} {L : Limits}
    {sh : plan.Shared} (X : AsmEnv d P A L sh) :
    List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
      List.Forall₂ (OccurrenceRep d.program d.annotations) v.val (p.1.occs A p.2 0)) sh.occs.val
      P.definitions.zipIdx :=
  occsRep_zipIdx X.env.hsh.occs

theorem AsmEnv.frames {d : PlanData} {P : Program} {A : Annotations} {L : Limits}
    {sh : plan.Shared} (X : AsmEnv d P A L sh) :
    List.Forall₂ (fun (f : U128) (q : Nat) => f.val = Nat.min (P.framesOf A L.rows q) planCap)
      sh.frames.val (List.range P.definitions.length) :=
  X.env.hsh.frames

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
    | 3, _, he => simp at he
    | 4, _, he => simp at he
    | 5, _, he => simp at he
  omega

theorem scopeStep (hS : Decide.reasonsScope) {d : PlanData} {P : Program} {A : Annotations}
    {L : Limits} {sh : plan.Shared} (X : AsmEnv d P A L sh) (s : plan.reports.Spot) (S : Spot)
    (hs : SpotRep s S) (hin : InProg P S) (out : alloc.vec.Vec plan.reports.Report)
    (hout : out.val.length < 2 ^ 40) :
    KindStep P A L S .scope out (plan.reasons.scope_reasons d.program d.annotations d.limits sh s out) := by
  obtain ⟨b, hb, hbi⟩ := holds_spec X.env s S hs hin plan.reports.Rejection.Scope
    (fun k' hk' => absurd hk' (not_kindBefore_scope k'))
  obtain ⟨out', hout', new, hnew, h1, h2, h3⟩ := hS d.program d.annotations d.limits sh P A L s S out
    X.inputs X.rep.2.2.2.2.2 X.occs X.env.hsh.sealed hs (by omega) ⟨b, hb, hbi⟩
  refine ⟨out', new, hout', hnew, fun r hr => ?_, fun x hx hxs hxk => h2 x hx hxk hxs, h3⟩
  obtain ⟨x, hx, hrx, hk, hsp⟩ := h1 r hr
  exact ⟨x, hx, hsp, hk, hrx⟩

theorem typingStep (hT : Decide.reasonsTyping) {d : PlanData} {P : Program} {A : Annotations}
    {L : Limits} {sh : plan.Shared} (X : AsmEnv d P A L sh) (s : plan.reports.Spot) (S : Spot)
    (hs : SpotRep s S) (out : alloc.vec.Vec plan.reports.Report)
    (hout : out.val.length < 2 ^ 40) :
    KindStep P A L S .typing out (plan.reasons.typing_reasons d.program d.annotations sh s out) := by
  obtain ⟨out', hout', new, hnew, h1, h2, h3⟩ := hT d P A L X.rep X.prog X.ann X.lim sh X.shNew
    s S hs out (by omega)
  refine ⟨out', new, hout', hnew, fun r hr => ?_, fun x hx hxs hxk => h2 x hx hxk hxs, h3⟩
  obtain ⟨x, hx, hk, hsp, hrx⟩ := h1 r hr
  exact ⟨x, hx, hsp, hk, hrx⟩

theorem lengthsStep (hL : Decide.reasonsLengths) {d : PlanData} {P : Program} {A : Annotations}
    {L : Limits} {sh : plan.Shared} (X : AsmEnv d P A L sh)
    (crowded : Bool) (hcr : crowded = true ↔ P.TooManyOccurrences A) (s : plan.reports.Spot) (S : Spot)
    (hs : SpotRep s S) (out : alloc.vec.Vec plan.reports.Report)
    (hout : out.val.length < 2 ^ 40) :
    KindStep P A L S .lengths out
      (plan.reasons.lengths_reasons d.program d.annotations d.limits sh crowded s out) := by
  obtain ⟨out', hout', new, hnew, h1, h2, h3⟩ := hL d P A L X.rep X.prog X.ann X.lim sh
    ⟨X.occs, X.env.hsh.apps, X.frames⟩ crowded hcr s S hs out (by omega)
  refine ⟨out', new, hout', hnew, fun r hr => ?_, fun x hx hxs hxk => h2 x hx hxk hxs, h3⟩
  obtain ⟨x, hx, hk, hsp, hrx⟩ := h1 r hr
  exact ⟨x, hx, hsp, hk, hrx⟩

theorem usize_room {d : PlanData} {P : Program} {A : Annotations} {L : Limits}
    {sh : plan.Shared} (X : AsmEnv d P A L sh) (out : alloc.vec.Vec plan.reports.Report)
    (hout : out.val.length < 2 ^ 40) (k : Rejection) (S : Spot) :
    ∀ ys : List Report, ys.Nodup →
      (∀ y ∈ ys, y ∈ Reports P A L ∧ y.kind = k ∧ y.spot = S) →
      out.val.length + ys.length ≤ Usize.max := by
  intro ys hnd hys
  have h1 := X.cap ys hnd (fun y hy => (hys y hy).1)
  rw [pl2_usize_max_64 X.prog.1]
  omega

theorem sizeStep (hS : Decide.reasonsSize) {d : PlanData} {P : Program} {A : Annotations}
    {L : Limits} {sh : plan.Shared} (X : AsmEnv d P A L sh) (s : plan.reports.Spot) (S : Spot)
    (hs : SpotRep s S) (out : alloc.vec.Vec plan.reports.Report)
    (hout : out.val.length < 2 ^ 40) :
    KindStep P A L S .size out (plan.reasons.size_reasons d.program d.annotations sh s out) := by
  obtain ⟨out', new, hout', hnew, h1, h2, h3⟩ := hS d P A L X.rep X.prog X.ann X.lim sh
    ⟨X.occs, X.frames⟩ s S hs out (usize_room X out hout .size S)
  refine ⟨out', new, hout', hnew, fun r hr => ?_, fun x hx hxs hxk => h2 x hx hxk hxs, h3⟩
  obtain ⟨x, hx, hk, hsp, hrx⟩ := h1 r hr
  exact ⟨x, hx, hsp, hk, hrx⟩

theorem stepsStep (hS : Decide.reasonsSteps) {d : PlanData} {P : Program} {A : Annotations}
    {L : Limits} {sh : plan.Shared} (X : AsmEnv d P A L sh) (s : plan.reports.Spot) (S : Spot)
    (hs : SpotRep s S) (out : alloc.vec.Vec plan.reports.Report)
    (hout : out.val.length < 2 ^ 40) :
    KindStep P A L S .steps out (plan.reasons.steps_reasons d.program d.annotations d.limits sh s out) := by
  obtain ⟨out', new, hout', hnew, h1, h2, h3⟩ := hS d P A L X.rep X.prog X.ann X.lim sh
    ⟨X.occs, X.frames⟩ s S hs out (usize_room X out hout .steps S)
  refine ⟨out', new, hout', hnew, fun r hr => ?_, fun x hx hxs hxk => h2 x hx hxk hxs, h3⟩
  obtain ⟨x, hx, hk, hsp, hrx⟩ := h1 r hr
  exact ⟨x, hx, hsp, hk, hrx⟩

end Lemma.Link
