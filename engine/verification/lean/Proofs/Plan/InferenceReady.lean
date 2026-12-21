module
public import Proofs.Plan.TypingRustFinal
public import Proofs.Plan.TypesOp8

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

theorem tyDec_opType : Decide.opType :=
  opType_of_bounded (fun lit l hrep k hk => by
    subst hk
    obtain ⟨q, _, _, _, hb⟩ := hrep
    exact hb)

theorem tyDec_tmNeeds : TMNeeds :=
  tmNeeds_of tyDec_opType (combine_final tyDec_opType)

theorem tyDec_leastType : Decide.leastType :=
  leastType_proof tyDec_tmNeeds

end Lemma.Link
