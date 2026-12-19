module
public import Proofs.Reasons.RankingChar
public import Proofs.Reasons.Scope
public import Specification.Link.ReasonsRanking
public import Proofs.Plan.ReportsAnnAll

/-! `Decide.reasonsRanking`: `ranking_reasons` of `engine/src/core/plan/reasons.rs` gives exactly the reports of
the kind ranking that `Reports` holds at the spot. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir

namespace Lemma.Link

open Classical

/-- `Decide.typedAs`, as `Decisions.lean` has it. -/
theorem rkR_typedAs : Decide.typedAs :=
  fun rp ra P A s expr ty Γ e T hI =>
    typedAs_proof (tmNeeds_of (SC.scopeR_platform64 hI) SC.scopeR_opType
      (combine_final (SC.scopeR_platform64 hI) SC.scopeR_opType)) rp ra P A s expr ty Γ e T hI

/-- `Decide.reasonsRanking`. -/
theorem reasonsRanking_proof : Decide.reasonsRanking := by
  intro d P A hPlan hP hAr spot s out hspot hInP hout
  have hout : out.val.length ≤ 2 ^ 62 := by
    have := pl2_usize_max_64 hP.1
    omega
  have hin : PlanInputs d.program d.annotations P A :=
    ⟨hPlan.1, hPlan.2.1, hPlan.2.2.1, hPlan.2.2.2.1, hP, hAr⟩
  have hAll : AnnRepAll d.annotations A := annRepAll_of hPlan.2.2.1 hPlan.2.2.2.2 hAr.2.2
  have hLt : Decide.leastType := SC.scopeR_leastType
  have hTy : Decide.typedAs := rkR_typedAs
  unfold plan.reasons.ranking_reasons
  cases spot with
    | Program =>
      cases s <;> simp only [SpotRep] at hspot
      refine ⟨out, rfl, [], by simp, by simp, ?_, List.Pairwise.nil⟩
      intro x hx hxs hxk
      have hf := hx.1
      rw [hxk, hxs] at hf
      simp [Spot.Fails] at hf
    | Measure m =>
      cases s <;> simp only [SpotRep] at hspot
      refine ⟨out, rfl, [], by simp, by simp, ?_, List.Pairwise.nil⟩
      intro x hx hxs hxk
      have hf := hx.1
      rw [hxk, hxs] at hf
      simp [Spot.Fails] at hf
    | Definition dd =>
      cases s <;> simp only [SpotRep] at hspot
      refine ⟨out, rfl, [], by simp, by simp, ?_, List.Pairwise.nil⟩
      intro x hx hxs hxk
      have hf := hx.1
      rw [hxk, hxs] at hf
      simp [Spot.Fails] at hf
    | Member dd l =>
      cases s <;> simp only [SpotRep] at hspot
      rename_i dl ll
      obtain ⟨hd, hl⟩ := hspot
      have hdl : dl < P.definitions.length := hInP
      obtain ⟨D, hDl⟩ : ∃ D, P.definitions[dl]? = some D := ⟨P.definitions[dl], by simp [hdl]⟩
      obtain ⟨out', hout', new, hq, fs, hRk, hcase⟩ := Lemma.Proofs.spec_imp_exists
        (rr_member_reasons hLt hTy hin hAll dd l dl ll hd hl D hDl out hout)
      have hnd : fs.Pairwise (fun a b => a.1 ≠ b.1) := by
        rcases hcase with ⟨m, -, -, hRO⟩ | ⟨rfl, -⟩
        · exact hRO.1
        · exact List.Pairwise.nil
      have hfin := rk_final (P := P) (A := A) (sp := plan.reports.Spot.Member dd l) (s := Spot.member dl ll) ⟨hd, hl⟩ hRk hnd
        (fun x => (rk_member_char hDl hcase x).trans
          ⟨Or.inl, fun h => h.elim id (fun h => by simp at h)⟩)
      exact ⟨out', hout', new, hq, hfin⟩
    | Size dd m u =>
      cases s <;> simp only [SpotRep] at hspot
      rename_i dl ml ul
      obtain ⟨hd, hm, hu⟩ := hspot
      have hdl : dl < P.definitions.length := hInP
      obtain ⟨D, hDl⟩ : ∃ D, P.definitions[dl]? = some D := ⟨P.definitions[dl], by simp [hdl]⟩
      have hRD : (D.tables.map fun tb => tb.rows.length).sum < nameLimit := by
        have h1 := hP.2.2.1.2.2.2.2.1
        have h2 : (D.tables.map fun tb => tb.rows.length).sum ≤
            (P.definitions.map fun D => (D.tables.map fun t => t.rows.length).sum).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨D, List.mem_of_getElem? hDl, rfl⟩)
        omega
      obtain ⟨out', hout', new, hq, U, fs, hRk, hU, hAgg⟩ := Lemma.Proofs.spec_imp_exists
        (rr_size_reasons_of hLt hTy hin hAll dd m u dl ml ul hd hm hu D hDl hRD out hout)
      have hfin := rk_final (P := P) (A := A) (sp := plan.reports.Spot.Size dd m u) (s := Spot.size dl ml ul) ⟨hd, hm, hu⟩ hRk
        hAgg.1 (fun x => rk_size_char hDl hU hAgg x)
      exact ⟨out', hout', new, hq, hfin⟩

end Lemma.Link
