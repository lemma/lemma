module
public import Proofs.Reasons.ScopeSpot
public import Proofs.Reports.FailsComplete
public import Proofs.Plan.TypingRustFinal
public import Proofs.Plan.TypesOp8
public import Proofs.Plan.TypingNarrowPrincipal
public import Specification.Link.ReasonsScope
public import Proofs.CommonRust
public import Proofs.Reasons.TypingDecisions

/-! `Decide.reasonsScope`: `scope_reasons` of `engine/src/core/plan/reasons.rs` gives exactly the reports of the
kind scope that `Reports` holds at the spot. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.SC

open Classical


theorem scope_failures_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A) (sh : plan.Shared)
    (hSe : SealedRep sh.facts.sealed.val P A) (indexes : ReportIndexes rp ra P A sh)
    (spot : plan.reports.Spot) (s : Spot) (hspot : SpotRep spot s)
    (out : alloc.vec.Vec plan.reports.Report) (hout0 : out.val.length ≤ Usize.max / 2)
    (hnH : ¬ Spot.Holds P A .scope s) :
    plan.scope_reasons.scope_failures directReports rp ra sh spot ((),out) ⦃ result =>
      ∃ out', result = (.Ok out',()) ∧
      ∃ new, out'.val = out.val ++ new ∧ ScOut (RLt (rowAt P A .scope s)) spot new (QScope P A s) ⦄ := by
  cases spot with
  | Program =>
    cases s <;> simp only [SpotRep] at hspot
    unfold plan.scope_reasons.scope_failures
    obtain ⟨v,push,correct⟩ := Lemma.Proofs.spec_imp_exists (scope_failures_program P A out hout0 hnH)
    simp only [scopeReport] at push
    simp only [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.report,
      push,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
    exact ⟨v,rfl,correct⟩
  | Measure m =>
    cases s <;> simp only [SpotRep] at hspot
    simp [Spot.Holds] at hnH
  | Definition d =>
    cases s <;> simp only [SpotRep] at hspot
    rename_i dl
    unfold plan.scope_reasons.scope_failures
    obtain ⟨v,push,correct⟩ := Lemma.Proofs.spec_imp_exists (scope_failures_definition P A d dl out hout0 hnH)
    simp only [scopeReport] at push
    simp only [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.report,
      push,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
    exact ⟨v,rfl,correct⟩
  | Member d l =>
    cases s <;> simp only [SpotRep] at hspot
    exact scope_failures_member Lemma.Link.tyDec_leastType hin sh hSe indexes d l _ _ hspot.1
      hspot.2 out hout0 hnH
  | Size d m u =>
    cases s <;> simp only [SpotRep] at hspot
    exact scope_failures_size Lemma.Link.tyDec_leastType hin sh hSe indexes d m u _ _ _
      hspot.1 hspot.2.1 hspot.2.2 out hout0 hnH


/-- From the reasons that the reports stand for to the statement of `Decide.reasonsScope`. -/
theorem scope_final (P : Program) (A : Annotations) (spot : plan.reports.Spot)
    (s : Spot) (hs : SpotRep spot s) (new : List plan.reports.Report) (Q : Reason → Prop)
    (h : ScOut (RLt (rowAt P A .scope s)) spot new Q) (hQ : ∀ c, Q c ↔ QScope P A s c) :
    (∀ r ∈ new, ∃ x ∈ Reports P A, ReportRep r x ∧ x.kind = .scope ∧ x.spot = s) ∧
    (∀ x ∈ Reports P A, x.kind = .scope → x.spot = s → ∃ r ∈ new, ReportRep r x) ∧
    new.Pairwise (fun r r' => ∀ x y, ReportRep r x → ReportRep r' y → Report.Before P A x y) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hsec : ∀ c, ¬ Spot.Secondary P A .scope s c := fun c => by
    simp [Spot.Secondary]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨hsp, hk, hsc, c, hQc, hrep⟩ := h1 r hr
    obtain ⟨hf, hfw⟩ := (hQ c).mp hQc
    refine ⟨⟨s, .scope, c, false⟩, ⟨hf, hfw, ?_⟩, ?_, rfl, rfl⟩
    · simp only [Bool.false_eq_true, false_iff]
      exact hsec c
    · refine ⟨?_, ?_, hrep, hsc⟩
      · rw [hsp]; exact hs
      · rw [hk]; rfl
  · intro x hx hxk hxs
    obtain ⟨hf, hfw, hxsec⟩ := hx
    rw [hxk, hxs] at hf
    rw [hxk, hxs] at hxsec
    have hq : Q x.reason := (hQ _).mpr ⟨hf, by rw [hxs] at hfw; exact hfw⟩
    obtain ⟨r, hr, hrep⟩ := h2 _ hq
    obtain ⟨hsp, hk, hsc, -⟩ := h1 r hr
    have hy2 : x.secondary = false := by
      by_contra hne
      have : x.secondary = true := by simpa using hne
      exact hsec _ (hxsec.mp this)
    refine ⟨r, hr, ?_, ?_, hrep, ?_⟩
    · rw [hsp, hxs]; exact hs
    · rw [hk, hxk]; rfl
    · rw [hsc, hy2]
  · refine List.Pairwise.imp_of_mem (fun {r r'} hr hr' hrr' x y hx hy => ?_) h3
    have at_spot {r : plan.reports.Report} {x : Report} (hr : r ∈ new) (hx : ReportRep r x) :
        x.spot = s ∧ x.kind = .scope := by
      obtain ⟨hsp,hk,-⟩ := h1 r hr
      exact ⟨SpotRep.unique (hsp ▸ hx.1) hs,by rw [← hx.2.1,hk]; rfl⟩
    exact before_of_rLt (at_spot hr hx) (at_spot hr' hy) (hrr' _ _ hx.2.2.1 hy.2.2.1)

end Lemma.Link.SC

namespace Lemma.Link

open Lemma.Ir Classical

/-- `Decide.reasonsScope`. -/
theorem reasonsScope_proof : Decide.reasonsScope := by
  intro rp ra sh P A spot s out hin hSe indexes hspot hout0 hhold
  have hout0 : out.val.length ≤ Usize.max / 2 := by
    have := nodeLimit_room.1
    have := nodeLimit_large
    omega
  obtain ⟨b, hb, hiff⟩ := hhold
  unfold plan.reasons.scope_reasons
  rw [hb]
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte]
    refine ⟨out, rfl, [], by simp, ?_, ?_, List.Pairwise.nil⟩
    · intro r hr; exact absurd hr (by simp)
    · intro x hx hk hs
      exfalso
      have hH := hiff.mp hbt
      have hf := hx.1
      rw [hk, hs] at hf
      exact (failsComplete P A .scope s).mpr ⟨_, hf⟩ hH
  · have hbF : b = false := by simpa using hbt
    have hnH : ¬ Spot.Holds P A .scope s := fun h => hbt (hiff.mpr h)
    simp only [hbF, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_, hout', out', rfl, new, hq, hS⟩ := Lemma.Proofs.spec_imp_exists (SC.scope_failures_spec hin sh hSe indexes spot s hspot out hout0 hnH)
    refine ⟨out', hout', new, hq, SC.scope_final P A spot s hspot new _ hS (fun c => Iff.rfl)⟩

end Lemma.Link
