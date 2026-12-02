module
public import Proofs.Steps.ListsATopStep

/-! Package S3 (part A): the propositions of `Specification.Link.Steps` that are proven here: the
rules of `map`, `first` and `last`, `top`, `list` and `append`; the pure functions `rangeOut`, `endOut`, `memberOut`,
`appendOut` and `topOut`. -/

@[expose] public section

namespace Lemma.Link

theorem Pure.rangeOut_proof : Pure.rangeOut := Lists.pure_rangeOut
theorem Pure.endOut_proof : Pure.endOut := Lists.pure_endOut
theorem Pure.memberOut_proof : Pure.memberOut := Lists.pure_memberOut
theorem Pure.appendOut_proof : Pure.appendOut := Lists.pure_appendOut
theorem Pure.topOut_proof : Pure.topOut := Lists.pure_topOut

theorem StepRefines.map_proof : StepRefines.map := Lists.stepAt_map

theorem StepRefines.firstLast_proof : StepRefines.firstLast :=
  Lists.stepAt_firstLast Helper.force_proof Lists.gvRaise_proof

theorem StepRefines.top_proof : StepRefines.top :=
  Lists.stepAt_top Helper.gather_proof Pure.strict_proof

theorem StepRefines.listAppend_proof : StepRefines.listAppend :=
  Lists.stepAt_listAppend Helper.gather_proof Pure.strict_proof

end Lemma.Link
