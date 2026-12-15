module
public import Proofs.Reasons.ScopeSpot
public import Proofs.Reports.FailsComplete
public import Proofs.Plan.TypingRustFinal
public import Proofs.Plan.TypesOp8
public import Proofs.Plan.TypingNarrowPrincipal
public import Specification.Link.ReasonsScope

/-! `Decide.reasonsScope`: `scope_reasons` of `engine/src/core/plan/reasons.rs` gives exactly the reports of the
kind scope that `Reports` holds at the spot. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.SC

open Classical

/-- `Decide.opType`, as `Decisions.lean` has it. -/
theorem scopeR_opType : Decide.opType :=
  opType_of_bounded (fun lit l hrep k hk => by
    subst hk
    obtain ⟨q, _, _, _, hb⟩ := hrep
    exact hb)

theorem scopeR_platform64 {rp ra P A} (hI : PlanInputs rp ra P A) : Platform64 :=
  hI.2.2.2.2.1.1

/-- `Decide.leastType`, as `Decisions.lean` has it. -/
theorem scopeR_leastType : Decide.leastType :=
  fun rp ra P A s expr Γ e hI => leastType_proof
    (tmNeeds_of (scopeR_platform64 hI) scopeR_opType
      (combine_final (scopeR_platform64 hI) scopeR_opType)) rp ra P A s expr Γ e hI


theorem scope_failures_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A) (L : Limits) (sh : plan.Shared)
    (hocc : List.Forall₂
      (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) sh.occs.val
      P.definitions.zipIdx) (hSe : SealedRep sh.facts.sealed.val P A)
    (spot : plan.reports.Spot) (s : Spot) (hspot : SpotRep spot s)
    (out : alloc.vec.Vec plan.reports.Report) (hout0 : out.val.length ≤ 2 ^ 62)
    (hnH : ¬ Spot.Holds P A L .scope s) :
    plan.scope_reasons.scope_failures rp ra sh spot out ⦃ out' =>
      ∃ new, out'.val = out.val ++ new ∧ ScOut spot new (QScope P A L s) ⦄ := by
  have hmax := pl2_usize_max_64 hin.2.2.2.2.1.1
  cases spot with
  | Program =>
    cases s <;> simp only [SpotRep] at hspot
    unfold plan.scope_reasons.scope_failures
    dsimp only
    exact scope_failures_program P A L out hout0 hmax hnH
  | Measure m =>
    cases s <;> simp only [SpotRep] at hspot
    simp [Spot.Holds] at hnH
  | Definition d =>
    cases s <;> simp only [SpotRep] at hspot
    rename_i dl
    unfold plan.scope_reasons.scope_failures
    dsimp only
    exact scope_failures_definition P A L d dl out hout0 hmax hnH
  | Member d l =>
    cases s <;> simp only [SpotRep] at hspot
    exact scope_failures_member scopeR_leastType TypesCloneTy_proof hin L sh hocc hSe d l _ _ hspot.1
      hspot.2 out hout0 hnH
  | Size d m u =>
    cases s <;> simp only [SpotRep] at hspot
    exact scope_failures_size scopeR_leastType TypesCloneTy_proof hin L sh hocc hSe d m u _ _ _
      hspot.1 hspot.2.1 hspot.2.2 out hout0 hnH


/-- From the reasons that the reports stand for to the statement of `Decide.reasonsScope`. -/
theorem scope_final (P : Program) (A : Annotations) (L : Limits) (spot : plan.reports.Spot)
    (s : Spot) (hs : SpotRep spot s) (new : List plan.reports.Report) (Q : Reason → Prop)
    (h : ScOut spot new Q) (hQ : ∀ c, Q c ↔ QScope P A L s c) :
    (∀ r ∈ new, ∃ x ∈ Reports P A L, ReportRep r x ∧ x.kind = .scope ∧ x.spot = s) ∧
    (∀ x ∈ Reports P A L, x.kind = .scope → x.spot = s → ∃ r ∈ new, ReportRep r x) ∧
    new.Pairwise (fun r r' => ∀ x, ReportRep r x → ¬ ReportRep r' x) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hsec : ∀ c, ¬ Spot.Secondary P A L .scope s c := fun c => by
    simp [Spot.Secondary]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨hsp, hk, hsc, c, hQc, hrep⟩ := h1 r hr
    obtain ⟨hf, hfi, hfw⟩ := (hQ c).mp hQc
    refine ⟨⟨s, .scope, c, false⟩, ⟨hf, hfi, hfw, ?_⟩, ?_, rfl, rfl⟩
    · simp only [Bool.false_eq_true, false_iff]
      exact hsec c
    · refine ⟨?_, ?_, hrep, hsc⟩
      · rw [hsp]; exact hs
      · rw [hk]; rfl
  · intro x hx hxk hxs
    obtain ⟨hf, hfi, hfw, hxsec⟩ := hx
    rw [hxk, hxs] at hf
    rw [hxk, hxs] at hxsec
    have hq : Q x.reason := (hQ _).mpr ⟨hf, hfi, by rw [hxs] at hfw; exact hfw⟩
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
  · refine List.Pairwise.imp_of_mem (fun {r r'} hr hr' hrr' y hry hry' => ?_) h3
    exact hrr' y.reason hry.2.2.1 hry'.2.2.1

end Lemma.Link.SC

namespace Lemma.Link

open Lemma.Ir Classical

/-- `Decide.reasonsScope`. -/
theorem reasonsScope_proof : Decide.reasonsScope := by
  intro rp ra rl sh P A L spot s out hin hlim hocc hSe hspot hout0 hhold
  obtain ⟨b, hb, hiff⟩ := hhold
  unfold plan.reasons.scope_reasons
  rw [hb]
  simp only [bind_ok]
  by_cases hbt : b = true
  · simp only [hbt, ↓reduceIte]
    refine ⟨out, rfl, [], by simp, ?_, ?_, List.Pairwise.nil⟩
    · intro r hr; exact absurd hr (by simp)
    · intro x hx hk hs
      exfalso
      have hH := hiff.mp hbt
      have hf := hx.1
      rw [hk, hs] at hf
      exact (failsComplete P A L .scope s).mpr ⟨_, hf⟩ hH
  · have hbF : b = false := by simpa using hbt
    have hnH : ¬ Spot.Holds P A L .scope s := fun h => hbt (hiff.mpr h)
    simp only [hbF, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨out', hout', new, hq, hS⟩ := scopeA_spec_ex (SC.scope_failures_spec hin L sh hocc hSe spot s hspot out hout0 hnH)
    refine ⟨out', hout', new, hq, SC.scope_final P A L spot s hspot new _ hS (fun c => Iff.rfl)⟩

end Lemma.Link
