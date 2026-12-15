module
public import Proofs.Apply.Rule
public import Proofs.Apply.UnitRule
public import Proofs.F1.StepPrim
public import Proofs.Steps.GivenFinal
public import Proofs.Steps.ListsAProofs
public import Proofs.Steps.ListsBProofs
public import Proofs.Steps.ListsCProofs
public import Proofs.Steps.PureProofs
public import Proofs.Steps.StepChoose
public import Proofs.Steps.StepJunction
public import Proofs.Steps.StepKeyedFinal
public import Proofs.Steps.StepLookup
public import Proofs.Steps.StepStrict
public import Proofs.Steps.StepViolate

/-! `stepRefines`: the rule of every place refines the Lean, from the proofs of the 22 families. Its
own module, so that a user of it (the query's `abstract_step`, Proofs/Query/RustAStep.lean) does not
depend on all of Proofs/Theorems.lean. -/

@[expose] public section

open Lemma.Link Lemma.Ir

namespace Lemma.Proofs

/-- The rule of every place refines the Lean: the 22 families, each proven. -/
theorem stepRefines : StepRefines :=
  ⟨StepRefines.leaf_proof, StepRefines.nameBinder_proof, StepRefines.project_proof,
    stepRefines_apply_proof, StepRefines.given_proof, stepRefines_unitSize_proof,
    StepRefines.prim_proof, StepRefines.strictOps_proof, StepRefines.junction_proof,
    StepRefines.choose_proof, StepRefines.violate_proof, StepRefines.listAppend_proof,
    StepRefines.map_proof, StepRefines.filter_proof, StepRefines.sort_proof,
    StepRefines.find_proof, StepRefines.anyAll_proof,
    StepRefines.sumProduct_proof, StepRefines.top_proof,
    StepRefines.firstLast_proof, Lists.stepRefines_keyed_proof, Lists.stepAt_lookup⟩

end Lemma.Proofs
