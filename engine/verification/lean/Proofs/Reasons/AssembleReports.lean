module
public import Proofs.Reasons.AssembleLoop
public import Proofs.Reasons.AssembleCapacity
public import Proofs.Reasons.Scope
public import Proofs.Reasons.Typing
public import Proofs.Reasons.Ranking
public import Proofs.Plan.DecisionsOnly

/-! `Decide.reports`: the reports of `plan::reports` are exactly those of `Reports`, each once. From
the reasons of the three kinds at a spot, the decisions of the Rust, and the capacity of the
reports. -/

@[expose] public section

open Lemma.Ir

namespace Lemma.Link

theorem reports_proof : Decide.reports :=
  reports_of_steps (hyps_of decisions) (fun P A hP hA => reports_capacity P A hP hA)
    reasonsScope_proof reasonsTyping_proof reasonsRanking_proof

end Lemma.Link
