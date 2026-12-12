module
public import Proofs.Plan.PremisesAssemble
public import Proofs.Plan.PremisesInstance
public import Proofs.Plan.PremisesRequest
public import Proofs.Plan.PremisesFactsLean
public import Proofs.Plan.ReportsShared
public import Proofs.Plan.ScopeMain
public import Proofs.Plan.TypingRustFinal
public import Proofs.Plan.TypesOp8
public import Proofs.Plan.TypingNarrowPrincipal
public import Proofs.Plan.ScopeFitsB
public import Proofs.Plan.BoundFramesAll
public import Proofs.Plan.OccWalk
public import Proofs.Plan.OccDef
public import Proofs.Plan.OccApps
public import Proofs.Plan.PremisesSizeOk
public import Proofs.Plan.MeasuresOk8
public import Proofs.Plan.MeasuresShape
public import Proofs.Plan.MeasuresDimTop

/-! The decisions of the Rust that the reasons of the typing use, with no hypothesis
(`Proofs/Plan/Decisions.lean`, but for `PlanRefines`, which needs the reports of the first kind). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

theorem tyDec_opType : Decide.opType :=
  opType_of_bounded (fun lit l hrep k hk => by
    subst hk
    obtain ⟨q, _, _, _, hb⟩ := hrep
    exact hb)

theorem tyDec_tmNeeds (hp : Platform64) : TMNeeds :=
  tmNeeds_of hp tyDec_opType (combine_final hp tyDec_opType)

theorem tyDec_leastType : Decide.leastType :=
  fun rp ra P A s expr Γ e hI => leastType_proof (tyDec_tmNeeds hI.2.2.2.2.1.1)
    rp ra P A s expr Γ e hI

theorem tyDec_typedAs : Decide.typedAs :=
  fun rp ra P A s expr ty Γ e T hI => typedAs_proof (tyDec_tmNeeds hI.2.2.2.2.1.1)
    rp ra P A s expr ty Γ e T hI

/-- `Decide.facts` (`facts_proof` of `Proofs/Plan/ReportsOfDecisions.lean`). -/
theorem tyDec_facts : Decide.facts := by
  intro rp ra P A hI
  obtain ⟨F, hF, hF1, hF2, hF3, hF4, hF5⟩ := PremFacts_lean Produce.applications_proof hI
  have hFO : PremFactsOk rp ra P A F := ⟨hF1, hF2, hF3, hF4, hF5⟩
  refine ⟨F, hF, hF1, PremFacts_sealed Produce.applications_proof hI F hF, fun d dl hd hdl => ?_,
    fun d mi dl D m hd hD hm hfit => ?_⟩
  · have hs := PremRequestRows_spec rp F hF4 d
    refine PremDecides_of_spec (spec_mono hs ?_)
    intro b hb
    rw [hb, hd.1, PremRequestRows_lean hI.1 hFO dl]
  · exact PremDecides_of_spec
      (PremMemberOkWith_spec tyWf_proof tyDec_typedAs Produce.occurrences_proof hI hFO d mi dl D m hfit hd hD hm)

end Lemma.Link
