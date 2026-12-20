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

end Lemma.Link
