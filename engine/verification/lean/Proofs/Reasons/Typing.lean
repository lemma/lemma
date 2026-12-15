module
public import Proofs.Reasons.TypingAssemble
public import Proofs.Reasons.TypingMeasureProgram
public import Proofs.Reasons.TypingMeasureSpot
public import Proofs.Reasons.TypingShapeSpot
public import Proofs.Reasons.TypingMemberSpot
public import Proofs.Reasons.TypingSizeSpot
public import Proofs.Reasons.TypingNoTypeLoop

/-! `Decide.reasonsTyping`: `plan::reasons::typing_reasons` ends, and appends exactly the reports of
`Reports P A L` of the kind typing at the spot. -/

@[expose] public section

namespace Lemma.Link

theorem reasonsTyping_proof : Decide.reasonsTyping :=
  reasonsTyping_of_pieces programPiece_proof measurePiece_proof definitionPiece_proof
    memberPiece_proof sizePiece_proof noTypeSpec_proof

end Lemma.Link

