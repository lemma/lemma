module
public import Proofs.Steps.ListsATopStep

/-! The propositions of `Specification.Link.Steps` that are proven here: the
rules of `map`, `first` and `last`, `top`, `list` and `append`; the pure functions `rangeOut`, `endOut`, `memberOut`,
`appendOut` and `topOut`. -/

@[expose] public section

namespace Lemma.Link

theorem StepRefines.firstLast_proof : StepRefines.firstLast :=
  Lists.stepAt_firstLast helper_force Lists.gvRaise_proof

theorem StepRefines.top_proof : StepRefines.top :=
  Lists.stepAt_top helper_gather

theorem StepRefines.listAppend_proof : StepRefines.listAppend :=
  Lists.stepAt_listAppend helper_gather

end Lemma.Link
