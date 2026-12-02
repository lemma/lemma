module
public import Proofs.Apply.Rule
public import Proofs.Apply.UnitRule
public import Proofs.Determinism
public import Proofs.Encode.Exists
public import Proofs.Encode.IntakeTop
public import Proofs.Encode.New
public import Proofs.F1.PrimPure
public import Proofs.F1.StepPrim
public import Proofs.Machine.Explain
public import Proofs.Machine.PairsBound
public import Proofs.Math.LinkApproximate
public import Proofs.Plan.Decisions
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
public import Proofs.Bound
public import Proofs.Explains
public import Proofs.FramesSited
public import Proofs.ListKeys
public import Proofs.PrimitiveDefined
public import Proofs.PrimitiveSound
public import Proofs.PrimitiveSoundAll
public import Proofs.ProvenanceTheorem
public import Proofs.RangeOrder
public import Proofs.RankFinal
public import Proofs.Reasons.AssembleCapacity
public import Proofs.Reports.FailsComplete
public import Proofs.Reports.ReportsCompleteOf
public import Proofs.Reports.ReportsPrimary
public import Proofs.SourcesStated
public import Proofs.SourcesStatedRaised
public import Proofs.TypeSound.LengthSound
public import Proofs.TypeSound.Main5
public import Proofs.Units
public import Proofs.Units2

/-! The theorems of the core. The final theorem, theorem 0, is `answering`: the functions of the Rust
meet `Answering`, from the proven refinements of every function, with no hypothesis. The others are
proven of the Lean semantics, and `Proofs/Axioms.lean` prints the axioms of each:

| # | Theorem | Lean |
|---|---|---|
| 0 | Answering: `plan`, `intake`, `eval`, `sweep` and `explain` always answer, as the laws say | `answering`, `Answering.explain_swept` |
| 0 | The reports of `plan`: a program is planned exactly when it has none, each is reported once, and the secondary flag is exact | `failsComplete`, `reportsExact`, `reportsComplete_of`, `reportsPrimary`, `Lemma.Link.reports_capacity` |
| 1 | Type soundness, and the length of every well-typed frame | `typeSoundness`, `lengthSoundness` |
| 2 | The answer exists, within the bound | `answerExists_final`, `answerWithinBound` |
| 3 | Determinism | `determinism`, `explainAgrees`, `explainOutcomes` |
| 4 | Provenance | `provenance`, `sourcesPure`, `sourcesTidy`, `raisedOnce` |
| 5 | Explanation faithfulness | `explains` |
| 6 | Units | `amountsOfOneMeasure`, `stepsOfOneMeasure`, `dimensionsAdd`, `unitProducts`, `suppliedProducts`, `amountOverUnit`, `unitSizes`, `tablesLinked`, `derivedTablesLinked`, `amountsOfTheirMeasure`, `rangesOfOneMeasure`, `membersOfOneMeasure`, `sumsOfOneMeasure`, `sortsOfOneMeasure`, `keyedOfOneMeasure`, `lookupsOfOneMeasure`, `suppliedAmounts`, `suppliedSizes` |
| 7 | Stability | `stability`, `framesSited` |
| | Range order | `rangeOrder` |
| 8 | Exact arithmetic is exact; an approximate function gives the result of `approximate` | `primitiveSound`, `primitiveSoundAll`, `exactArithmetic`, `approximateIsDefined`, `primitiveFlat`, `primitiveRequirements`, `primitiveRanges`, `orderingIsTotalPreorder`, `arithmeticDefined`, `roundingDefined`, `comparisonsDefined`, `simpleOperatorsDefined`, `approximateDefined`, `roundedIsNearest`, `precisionFailsOnlyNearHalves` |
| 9 | List keys | `listKeys`, `listKeys_eval` |
| 10 | A final violation is final | `finalIsFinal` |
-/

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
    StepRefines.sumProduct_of_prim lbPrimOutBounded_proof, StepRefines.top_proof,
    StepRefines.firstLast_proof, Lists.stepRefines_keyed_proof, Lists.stepAt_lookup⟩

/-- Functions that meet `Answering` give the explanation of every swept place: a swept place has an
entry in the answer of `sweep` (`SweepLaw`). -/
theorem Answering.explain_swept {F : Functions} (h : Answering F) {c : Ctx} {A : Annotations}
    {L : Limits} {π : Place} (hδ : c.δ = F.precision) (hc : c.Representable) (hS : Setup c A L)
    (hπ : Swept c (Memo.ofEntries (F.sweep c A L)) π) :
    ExplainLaw c π (F.explain c A L π) ∧ Entries.Agree (F.explain c A L π) (F.sweep c A L) ∧
      Entries.Agree (F.explain c A L π) (F.eval c A L) :=
  h.2.2.2.2.2.2 c A L π hδ hc hS ((h.2.2.2.2.1 c A L hδ hc hS).2.1 π hπ)

/-- The functions of the Rust answer every representable request as the laws say. -/
theorem answering : Answering rustFunctions :=
  have hm := Lemma.Machine.machine_of_step Lemma.Machine.pairsBound_proof stepRefines
    Encode.newRefines determinism
  answering_of_refines Encode.newRefines planRefines Encode.intakeRefines hm.1 hm.2.1 hm.2.2
    Encode.encodeExists faithful_δRust determinism

end Lemma.Proofs
