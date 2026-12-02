module
public import Proofs.Steps.StepProject
public import Proofs.Steps.StepViolate
public import Proofs.Steps.StepJunction
public import Proofs.Steps.StepChoose

/-! Package S1: the propositions of `Specification.Link.Steps` that are proven here. `Pure.junction`
and `Pure.orderedRange` (and every rule that adds a cell) are proven for a heap with room, which
`PureEnv` and `StepEnv` do not yet say: `pure_junction_room`, `pure_orderedRange_room`,
`stepAt_leaf_room`, `stepAt_nameBinder_room`, `stepAt_project_room` (`S1StepAt` is `StepAt` with the
premise `S1Room heap`). -/

@[expose] public section

namespace Lemma.Link

theorem Pure.dedup_proof : Pure.dedup := pure_dedup
theorem Pure.sourcesNeeded_proof : Pure.sourcesNeeded := pure_sourcesNeeded
theorem Pure.sourcesMayYet_proof : Pure.sourcesMayYet := pure_sourcesMayYet
theorem Pure.needed_proof : Pure.needed := pure_needed
theorem Pure.mayYet_proof : Pure.mayYet := pure_mayYet
theorem Pure.strict_proof : Pure.strict := pure_strict
theorem Pure.scOf_proof : Pure.scOf := pure_scOf
theorem Pure.opCmp_proof : Pure.opCmp := pure_opCmp
theorem Helper.force_proof : Helper.force := helper_force
theorem Helper.gather_proof : Helper.gather := helper_gather

theorem Pure.junction_proof : Pure.junction := by
  intro ctx heap c b os os' henv h
  obtain ⟨o, heap', h1, h2, h3, _, _, h4⟩ := pure_junction_room ctx heap c b os os' henv
    henv.2.2.2.2.1 h
  exact ⟨o, heap', h1, h2, h3, h4⟩

theorem Pure.orderedRange_proof : Pure.orderedRange := by
  intro ctx heap c a b x y henv hx hy
  exact pure_orderedRange_room ctx heap c a b x y henv henv.2.2.2.2.1 hx hy

theorem StepRefines.leaf_proof : StepRefines.leaf := fun ctx heap c L memo es place π henv hπ hf hn hh _ =>
  stepAt_leaf_room ctx heap c L memo es place π henv henv.2.2.2.2.2.2.2.1 hπ hf hn hh

theorem StepRefines.nameBinder_proof : StepRefines.nameBinder :=
  fun ctx heap c L memo es place π henv hπ hf hn hh _ =>
  stepAt_nameBinder_room ctx heap c L memo es place π henv henv.2.2.2.2.2.2.2.1 hπ hf hn hh

theorem StepRefines.project_proof : StepRefines.project :=
  fun ctx heap c L memo es place π henv hπ hf hn hh _ =>
  stepAt_project_room ctx heap c L memo es place π henv henv.2.2.2.2.2.2.2.1 hπ hf hn hh

end Lemma.Link
