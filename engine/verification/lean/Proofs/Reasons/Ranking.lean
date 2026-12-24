module
public import Proofs.Reasons.RankingChar
public import Proofs.Reasons.Scope
public import Specification.Link.ReasonsRanking
public import Proofs.Plan.ReportsAnnAll
public import Proofs.Plan.DecisionsOnly

/-! `Decide.reasonsRanking`: `ranking_reasons` of `engine/src/core/plan/reasons.rs` gives exactly the reports of
the kind ranking that `Reports` holds at the spot. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir

namespace Lemma.Link

open Classical

/-- `Decide.reasonsRanking`. -/
theorem reasonsRanking_proof : Decide.reasonsRanking := by
  intro d P A hPlan hP hAr dataRoom sh indexes spot s out hspot hInP hout
  have hout : out.val.length ≤ Usize.max / 2 := by
    have := nodeLimit_room.1
    have := nodeLimit_large
    omega
  have hin : PlanInputs d.program d.annotations P A :=
    ⟨hPlan.1, hPlan.2.1, hPlan.2.2.1, hPlan.2.2.2.1, hP, hAr, dataRoom⟩
  have hAll : AnnRepAll d.annotations A := annRepAll_of hPlan.2.2.1 hPlan.2.2.2.2 hAr
  have hTy : Decide.typedAs := typedAs_final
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
      obtain ⟨result, hout', out', rfl, new, hq, fs, hRk, hcase⟩ := Lemma.Proofs.spec_imp_exists
        (rr_member_reasons hTy hin hAll sh indexes dd l dl ll hd hl D hDl out hout)
      have hnd : fs.Pairwise fun a b =>
          RLt (rowAt P A .ranking (.member dl ll)) (.rank a.1) (.rank b.1) := by
        rcases hcase with ⟨m, -, -, hRO⟩ | ⟨rfl, -⟩
        · exact hRO.1.imp fun before => .inr ⟨rfl, .inr ⟨rfl, .inl before⟩⟩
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
      obtain ⟨result, hout', out', rfl, new, hq, U, fs, hRk, hU, hAgg⟩ := Lemma.Proofs.spec_imp_exists
        (rr_size_reasons_of hTy hin hAll sh indexes dd m u dl ml ul hd hm hu D hDl out hout)
      have hfin := rk_final (P := P) (A := A) (sp := plan.reports.Spot.Size dd m u) (s := Spot.size dl ml ul) ⟨hd, hm, hu⟩ hRk
        hAgg.1 (fun x => rk_size_char hDl hU hAgg x)
      exact ⟨out', hout', new, hq, hfin⟩

end Lemma.Link
