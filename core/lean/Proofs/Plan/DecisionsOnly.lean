module
public import Proofs.Plan.PremisesAssemble
public import Proofs.Plan.PremisesInstance
public import Proofs.Plan.PremisesRequest
public import Proofs.Plan.PremisesFactsLean
public import Proofs.Plan.ScopeMain
public import Proofs.Plan.RankingFinal
public import Proofs.Plan.TypingRustFinal
public import Proofs.Plan.TypesOp8
public import Proofs.Plan.TypingNarrowPrincipal
public import Proofs.Plan.AcyclicMain
public import Proofs.Plan.ScopeFitsB
public import Proofs.Plan.LengthsLong
public import Proofs.Plan.LengthsTotalOk
public import Proofs.Plan.BoundFramesAll
public import Proofs.Plan.BoundSum
public import Proofs.Plan.BoundSize
public import Proofs.Plan.OccWalk
public import Proofs.Plan.OccDef
public import Proofs.Plan.OccApps
public import Proofs.Plan.PremisesSizeOk

/-! Every decision of the Rust (`Decisions`), with no hypothesis (`PlanRefines` is `Decisions.lean`).

The proofs of the families are those of `Proofs/Plan/*`; the hypotheses that they leave
(`Platform64`, `Decide.opType`, `Typer.Combine`, `TMNeeds`) are discharged here: `Platform64` comes
from `P.Representable` of the `PlanInputs` of each conjunct, `Decide.opType` from the bound that
`LitRep.Whole` carries (`opType_of_bounded`), `Typer.Combine` from `combine_final`, `TMNeeds` from
`tmNeeds_of`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

/-- `Decide.opType`: every literal of `LitRep.Whole` is below `2^64`. -/
theorem opType_proof : Decide.opType :=
  opType_of_bounded (fun lit l hrep k hk => by
    subst hk
    obtain ⟨q, _, _, _, hb⟩ := hrep
    exact hb)

/-- The platform of a representable program has 64 bit words. -/
theorem platform64_of {rp ra P A} (hI : PlanInputs rp ra P A) : Platform64 :=
  hI.2.2.2.2.1.1

/-- The needs of the typer's machine, on a platform with 64 bit words. -/
theorem tmNeeds_proof (hp : Platform64) : TMNeeds :=
  tmNeeds_of hp opType_proof (combine_final hp opType_proof)

/-- `Decide.leastType`, with no hypothesis. -/
theorem leastType_final : Decide.leastType :=
  fun rp ra P A s expr Γ e hI => leastType_proof (tmNeeds_proof (platform64_of hI))
    rp ra P A s expr Γ e hI

/-- `Decide.typedAs`, with no hypothesis. -/
theorem typedAs_final : Decide.typedAs :=
  fun rp ra P A s expr ty Γ e T hI => typedAs_proof (tmNeeds_proof (platform64_of hI))
    rp ra P A s expr ty Γ e T hI

/-- `Decide.ranked`, with no hypothesis. -/
theorem ranked_final : Decide.ranked :=
  fun rp ra P A d expr a dl e x hI => Decide.ranked_proof (tmNeeds_proof (platform64_of hI))
    rp ra P A d expr a dl e x hI

/-- `Decide.facts`, from the decisions of the typing and the occurrences. -/
theorem facts_proof : Decide.typedAs → Decide.tyWf → Produce.occurrences →
    Produce.applications → Decide.facts := by
  intro hTyped hTyWf hOcc hApps rp ra P A hI
  obtain ⟨F, hF, hF1, hF2, hF3, hF4, hF5⟩ := PremFacts_lean hApps hI
  have hFO : PremFactsOk rp ra P A F := ⟨hF1, hF2, hF3, hF4, hF5⟩
  refine ⟨F, hF, hF1, PremFacts_sealed hApps hI F hF, fun d dl hd hdl => ?_,
    fun d mi dl D m hd hD hm hfit => ?_⟩
  · have hs := PremRequestRows_spec rp F hF4 d
    refine PremDecides_of_spec (spec_mono hs ?_)
    intro b hb
    rw [hb, hd.1, PremRequestRows_lean hI.1 hFO dl]
  · exact PremDecides_of_spec
      (PremMemberOkWith_spec hTyWf hTyped hOcc hI hFO d mi dl D m hfit hd hD hm)

/-- Every decision of the Rust. -/
theorem decisions : Decisions :=
  ⟨Produce.occurrences_proof, Produce.definitionOccurrences_proof, Produce.applications_proof,
    Decide.fits_proof, Decide.resolves_proof_of leastType_final,
    Decide.scopeOk_proof_of leastType_final, Decide.namesDistinct_proof, Decide.acyclic_proof,
    ranked_final, leastType_final, typedAs_final, tySub_proof, tyWf_proof, Decide.dim_proof,
    Decide.measureOk_proof, Decide.shapeOk_proof, Decide.programRootOk_proof,
    memberOk_proof typedAs_final tyWf_proof Produce.occurrences_proof Produce.applications_proof,
    sizeOk_proof typedAs_final Decide.dim_proof Produce.occurrences_proof,
    Decide.long_proof, Decide.totalOk_proof, Decide.framesOfAll_proof, Decide.programBound_proof,
    Decide.tooLarge_proof, Decide.stepsHold_proof,
    facts_proof typedAs_final tyWf_proof Produce.occurrences_proof Produce.applications_proof⟩

end Lemma.Link
