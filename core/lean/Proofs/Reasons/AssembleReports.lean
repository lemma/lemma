module
public import Proofs.Reasons.AssembleLoop
public import Proofs.Reasons.AssembleCapacity
public import Proofs.Reasons.Scope
public import Proofs.Reasons.Typing
public import Proofs.Reasons.Lengths
public import Proofs.Reasons.Size
public import Proofs.Reasons.Ranking
public import Proofs.Plan.DecisionsOnly

/-! `Decide.reports`: the reports of `plan::reports` are exactly those of `Reports`, each once. From
the reasons of the six kinds at a spot, the decisions of the Rust, and the capacity of the reports. -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

/-- `Decide.reports`, from the reasons of the kind ranking (the other five are proven). -/
theorem reports_of_ranking (hRank : Decide.reasonsRanking) : Decide.reports :=
  reports_of_steps (hyps_of decisions) (fun P A L hP hA => reports_capacity P A L hP hA)
    reasonsScope_proof reasonsTyping_proof reasonsLengths_proof reasonsSize_proof
    reasonsSteps_proof (rankingStep_of hRank)

/-- `Decide.reports`, with no hypothesis. -/
theorem reports_proof : Decide.reports :=
  reports_of_ranking reasonsRanking_proof

end Lemma.Link
