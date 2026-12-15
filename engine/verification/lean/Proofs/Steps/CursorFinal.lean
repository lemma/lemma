module
public import Proofs.Steps.CursorDispatch
public import Proofs.Steps.GivenCursor

/-! Package CURSOR (part G): `StepCursor`, from the cursor of every rule but `given`
(`Cursor.stepCursor_of_given`) and the cursor of `given` (`givenCursorAt_proof`). -/

@[expose] public section

namespace Lemma.Link

theorem stepCursor_proof : StepCursor := Cursor.stepCursor_of_given givenCursorAt_proof

end Lemma.Link
