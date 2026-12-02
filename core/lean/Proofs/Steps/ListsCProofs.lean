module
public import Proofs.Steps.ListsCQuantRule

/-! Package S3 (part C): `StepRefines.find` and `StepRefines.anyAll`. -/

@[expose] public section

namespace Lemma.Link

theorem StepRefines.find_proof : StepRefines.find := Lists.stepAt_find

theorem StepRefines.anyAll_proof : StepRefines.anyAll := Lists.stepAt_anyAll

end Lemma.Link
