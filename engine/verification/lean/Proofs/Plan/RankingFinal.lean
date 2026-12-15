module
public import Proofs.Plan.RankingMain
public import Proofs.Plan.TypingMachineMain

/-! `Decide.ranked`: `ranked` of `engine/src/core/plan/ranking.rs` decides `Ranked`. It rests on the
decisions of the typer (`Decide.leastType`, `Decide.typedAs`), which `TMNeeds` gives. -/

@[expose] public section

namespace Lemma.Link

theorem Decide.ranked_proof (Nd : TMNeeds) : Decide.ranked :=
  Decide.ranked_proof_of (leastType_proof Nd) (typedAs_proof Nd)

end Lemma.Link
