module
public import Proofs.Steps.GrowS1
public import Proofs.Steps.GrowApply
public import Proofs.Steps.GrowGivenFinal
public import Proofs.Steps.GrowUnit
public import Proofs.Steps.GrowPhase
public import Proofs.Steps.GrowStrict
public import Proofs.Steps.GrowJunction
public import Proofs.Steps.GrowLists
public import Proofs.Steps.GrowMap
public import Proofs.Steps.GrowElementwise
public import Proofs.Steps.GrowFind
public import Proofs.Steps.GrowQuant
public import Proofs.Steps.GrowFold
public import Proofs.Steps.GrowTop
public import Proofs.Steps.GrowEnd
public import Proofs.Steps.GrowKeyed
public import Proofs.Steps.GrowLookup

/-! sl-run-18: **the cells of the rule of every place, relative to the objects it interns**
(`StepRefinesGrow`, `StepGrowAll`): the 22 families together, and at any place the objects
`GrowObjs.all` with the flat charge `growFlat` (7 at a `given`, none elsewhere). -/

@[expose] public section

namespace Lemma.Link

/-- **`StepRefinesGrow`**, with no hypothesis. -/
theorem stepRefinesGrow_proof : StepRefinesGrow :=
  ⟨stepGrow_leaf, stepGrow_nameBinder, stepGrow_project, stepGrow_apply,
    StepRefinesGrow.given_proof, stepGrow_unitSize, stepGrow_prim, stepGrow_strictOps,
    stepGrow_junction, stepGrow_choose, stepGrow_violate, stepGrow_listAppend, stepGrow_map,
    stepGrow_filter, stepGrow_sort, stepGrow_find, stepGrow_anyAll, stepGrow_sumProduct,
    stepGrow_top, stepGrow_firstLast, stepGrow_keyed, stepGrow_lookup⟩

/-- **The cells of the rule of any place**, from those of every family: at the expression of the
place, `GrowObjs.all` is the objects of its family and `growFlat` its flat charge. -/
theorem stepGrowAll_of (hS : StepRefinesGrow) : StepGrowAll := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22⟩ := hS
  intro ctx heap c L memo es place π henv hp _ hf hx hside s heap' hst S hS'
  obtain ⟨Φ, e⟩ := π
  cases e <;>
  first
  | exact h1 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h2 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h3 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h4 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h5 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h6 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h7 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h8 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h9 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h10 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h11 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h12 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h13 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h14 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h15 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h16 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h17 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h18 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h19 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h20 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h21 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'
  | exact h22 ctx heap c L memo es place _ henv hp trivial hf hx hside s heap' hst S hS'

/-- **`StepGrowAll`**, with no hypothesis. -/
theorem stepGrowAll : StepGrowAll := stepGrowAll_of stepRefinesGrow_proof

end Lemma.Link
