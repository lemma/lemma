module
public import Proofs.Reasons.TypingBase
public import Proofs.Plan.ReportsShared
public import Proofs.Plan.PremisesRequest

/-! What the reasons of the typing read of `Shared`: the occurrences of every definition (the count of
`TooManyOccurrences`) and the facts of the applications (`all_applications_bind`, `request_makes`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- The shared data of the checks stand for the Lean data. -/
structure TypingShared (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (sh : plan.Shared) : Prop where
  occs : List.Forall₂
    (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
      List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) sh.occs.val P.definitions.zipIdx
  facts : PremFactsOk rp ra P A sh.facts

/-- `Shared::new` ends, and its result stands for the Lean data. -/
theorem typing_shared_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (L : Limits) (rl : plan.reports.Limits)
    (hin : PlanInputs rp ra P A) (hL : LimitsRep rl L) (sh : plan.Shared)
    (hsh : plan.Shared.new rp ra rl = .ok sh) : TypingShared rp ra P A sh := by
  obtain ⟨F, hF, hF1, hF2, hF3, hF4, hF5⟩ := PremFacts_lean Produce.applications_proof hin
  have hFO : PremFactsOk rp ra P A F := ⟨hF1, hF2, hF3, hF4, hF5⟩
  have hreq : ∀ (d : Usize) (dl : Nat), NatRep d dl → dl < P.definitions.length →
      Decides (plan.premises.Facts.request_rows F rp d) (P.RequestRows A dl) := by
    intro d dl hd hdl
    have hs := PremRequestRows_spec rp F hF4 d
    refine PremDecides_of_spec (spec_mono hs ?_)
    intro b hb
    rw [hb, hd.1, PremRequestRows_lean hin.1 hFO dl]
  unfold plan.Shared.new at hsh
  dsimp only at hsh
  rw [hF] at hsh
  simp only [bind_ok] at hsh
  obtain ⟨res, hres, hocr, hrrr⟩ := Lemma.Proofs.spec_imp_exists
    (shared_loop_spec rp ra P A hin Produce.definitionOccurrences_proof F hreq)
  rw [hres] at hsh
  simp only [bind_ok] at hsh
  obtain ⟨oc, rr⟩ := res
  simp only at hocr hrrr
  change (do
      let frames ← plan.lengths.frames_of_all rp oc.deref rr.deref rl.rows
      ok ({ occs := oc, facts := F, frames := frames } : plan.Shared)) = ok sh at hsh
  obtain ⟨fr, hfr1, -⟩ := Decide.framesOfAll_proof rp ra P A (alloc.vec.Vec.deref oc)
    (alloc.vec.Vec.deref rr) rl.rows L.rows hin hL.2 (by simpa using occsRep_zipIdx hocr)
    (by simpa using hrrr)
  rw [hfr1] at hsh
  simp only [bind_ok] at hsh
  have hsh' : sh = ({ occs := oc, facts := F, frames := fr } : plan.Shared) := by
    simpa using hsh.symm
  subst hsh'
  exact ⟨occsRep_zipIdx hocr, hFO⟩

/-- `too_many_occurrences` decides `Program.TooManyOccurrences`. -/
theorem typing_too_many_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) (A : Annotations) (hprog : ProgramRep rp P) (sh : plan.Shared)
    (hocc : List.Forall₂
      (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
        List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) sh.occs.val
      P.definitions.zipIdx) :
    plan.typing_reasons.too_many_occurrences rp sh ⦃ r => r = true ↔ P.TooManyOccurrences A ⦄ := by
  have := SC.too_many_spec rp ra P A hprog sh hocc
  unfold plan.typing_reasons.too_many_occurrences
  unfold plan.scope_reasons.too_many_occurrences at this
  exact this

end Lemma.Link
