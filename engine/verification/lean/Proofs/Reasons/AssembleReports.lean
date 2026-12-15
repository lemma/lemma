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

/-- `Decide.reports`, from the reasons of the kind ranking and the decision of the room. -/
theorem reports_of_ranking (hRank : Decide.reasonsRanking) (hRoom : Decide.room) :
    Decide.reports :=
  reports_of_steps (hyps_of decisions hRoom.1) (fun P A L hP hA => reports_capacity P A L hP hA)
    reasonsScope_proof reasonsTyping_proof reasonsLengths_proof reasonsSize_proof
    hRoom.2 (rankingStep_of hRank)

/-- `Decide.reports`, from the decision of the room of the query: the Rust does not decide nor
report it yet (`Decide.room`, part PL). -/
theorem reports_proof (hRoom : Decide.room) : Decide.reports :=
  reports_of_ranking reasonsRanking_proof hRoom

end Lemma.Link
