module
public import Proofs.Steps.StepProject
public import Proofs.Steps.StepViolate
public import Proofs.Steps.StepJunction
public import Proofs.Steps.StepChoose

/-! The propositions of `Specification.Link.Steps` that are proven here. `Pure.junction`
and `Pure.orderedRange` (and every rule that adds a cell) are proven for a heap with room, which
`PureEnv` and `StepEnv` do not yet say: `pure_junction_room`,
`stepAt_leaf_room`, `stepAt_nameBinder_room`, `stepAt_project_room` (`S1StepAt` is `StepAt` with the
premise `S1Room heap`). -/

@[expose] public section

namespace Lemma.Link

theorem StepRefines.leaf_proof : StepRefines.leaf := fun ctx heap c memo es place π henv hπ hf hn hh _ =>
  stepAt_leaf_room ctx heap c memo es place π henv henv.2.2.2.2.2.2.2.1 hπ hf hn hh

theorem StepRefines.nameBinder_proof : StepRefines.nameBinder :=
  fun ctx heap c memo es place π henv hπ hf hn hh _ =>
  stepAt_nameBinder_room ctx heap c memo es place π henv henv.2.2.2.2.2.2.2.1 hπ hf hn hh

theorem StepRefines.project_proof : StepRefines.project :=
  fun ctx heap c memo es place π henv hπ hf hn hh _ =>
  stepAt_project_room ctx heap c memo es place π henv henv.2.2.2.2.2.2.2.1 hπ hf hn hh

end Lemma.Link
