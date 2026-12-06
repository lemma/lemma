module
public import Proofs.Apply.Rule
public import Proofs.Apply.UnitRule
public import Proofs.Determinism
public import Proofs.Encode.Exists
public import Proofs.Encode.IntakeTop
public import Proofs.Encode.New
public import Proofs.F1.StepPrim
public import Proofs.Machine.Bytes
public import Proofs.Machine.Explain
public import Proofs.Math.LinkApproximate
public import Proofs.Plan.Decisions
public import Proofs.Steps.CursorFinal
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
public import Proofs.TotalExists
public import Proofs.SweepInTotal
public import Proofs.StabilityTotal
public import Proofs.QueryTheorems
public import Proofs.QueryIrrelevance
public import Proofs.QueryUnavoidable

/-! The theorems of the core. The final theorem, theorem 0, is `answering`: the functions of the Rust
meet `Answering`, from the proven refinements of every function, with the refinements of `query` and
`must` (`QueryRefines`, `MustRefines`) as its two hypotheses until they are proven. The others are
proven of the Lean semantics, and `Proofs/Axioms.lean` prints the axioms of each:

| # | Theorem | Lean |
|---|---|---|
| 0 | Answering: `plan`, `intake`, `eval`, `sweep`, `total` and `explain` always answer, as the laws say; `explain` for every place of the request; `query` and `must` give exactly their sets of keys | `answering`, `Answering.explain_swept`, `Answering.explain_placed`, `Answering.query_exact`, `Answering.must_exact`, `Lemma.Link.sweepInTotal` |
| 0 | The reports of `plan`: a program is planned exactly when it has none, each is reported once, and the secondary flag is exact | `failsComplete`, `reportsExact`, `reportsComplete_of`, `reportsPrimary`, `Lemma.Link.reports_capacity` |
| 1 | Type soundness, and the length of every well-typed frame | `typeSoundness`, `lengthSoundness` |
| 2 | The answer exists, within the bound, for the swept places and for every place of the request | `answerExists_final`, `totalExists_final`, `answerWithinBound` |
| 3 | Determinism | `determinism`, `explainAgrees`, `explainOutcomes` |
| 4 | Provenance | `provenance`, `sourcesTidy`, `raisedOnce` |
| 5 | Explanation faithfulness | `explains` |
| 6 | Units | `amountsOfOneMeasure`, `stepsOfOneMeasure`, `dimensionsAdd`, `unitProducts`, `suppliedProducts`, `amountOverUnit`, `unitSizes`, `tablesLinked`, `derivedTablesLinked`, `amountsOfTheirMeasure`, `rangesOfOneMeasure`, `membersOfOneMeasure`, `sumsOfOneMeasure`, `sortsOfOneMeasure`, `keyedOfOneMeasure`, `lookupsOfOneMeasure`, `suppliedAmounts`, `suppliedSizes` |
| 7 | Stability, also of the places that evaluation does not reach; a violation whose sources are all final is kept as it is | `stability`, `stabilityTotal`, `stabilityTotalExact`, `framesSited` |
| | Range order | `rangeOrder` |
| 8 | Exact arithmetic is exact; an approximate function gives the result of `approximate` | `primitiveSound`, `primitiveSoundAll`, `exactArithmetic`, `approximateIsDefined`, `primitiveFlat`, `primitiveRequirements`, `primitiveRanges`, `orderingIsTotalPreorder`, `arithmeticDefined`, `roundingDefined`, `comparisonsDefined`, `simpleOperatorsDefined`, `approximateDefined`, `roundedIsNearest`, `precisionFailsOnlyNearHalves` |
| 9 | List keys | `listKeys`, `listKeys_eval` |
| 10 | A final violation is final | `finalIsFinal` |
| 11 | Querying a partial request: what it needs covers every present source; under extension it needs nothing new and knows only keys of its reach it lacked; keys outside what it needs and knows do not change the outcome; it needs nothing exactly when the outcome has no present source; a `must` key left unsupplied gives no value | `covering`, `shrinking`, `irrelevance`, `done`, `unavoidable` |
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
    StepRefines.sumProduct_proof, StepRefines.top_proof,
    StepRefines.firstLast_proof, Lists.stepRefines_keyed_proof, Lists.stepAt_lookup⟩

/-- Functions that meet `Answering` give the explanation of every swept place: a swept place has an
entry in the answer of `sweep` (`SweepLaw`). -/
theorem Answering.explain_swept {F : Functions} (h : Answering F) {c : Ctx} {A : Annotations}
    {L : Limits} {π : Place} (hδ : c.δ = F.precision) (hc : c.Representable) (hS : Setup c A L)
    (hπ : Swept c (Memo.ofEntries (F.sweep c A L)) π) :
    ExplainLaw c π (F.explain c A L π) ∧ Entries.Agree (F.explain c A L π) (F.sweep c A L) ∧
      Entries.Agree (F.explain c A L π) (F.eval c A L) :=
  h.2.2.2.2.2.2.1 c A L π hδ hc hS ((h.2.2.2.2.1 c A L hδ hc hS).2.1 π hπ)

/-- Functions that meet `Answering` give the explanation of every place of the request, also of one
that evaluation does not reach: a place of the request has an entry in the answer of `total`
(`TotalLaw`). -/
theorem Answering.explain_placed {F : Functions} (h : Answering F) {c : Ctx} {A : Annotations}
    {L : Limits} {π : Place} (hδ : c.δ = F.precision) (hc : c.Representable) (hS : Setup c A L)
    (hπ : Placed c (Memo.ofEntries (F.total c A L)) π) :
    ExplainLaw c π (F.explain c A L π) ∧ Entries.Agree (F.explain c A L π) (F.total c A L) ∧
      Entries.Agree (F.explain c A L π) (F.sweep c A L) ∧
      Entries.Agree (F.explain c A L π) (F.eval c A L) :=
  h.2.2.2.2.2.2.2.2.2.1 c A L π hδ hc hS ((h.2.2.2.2.2.2.2.1 c A L hδ hc hS).2.1 π hπ)

/-- Functions that meet `Answering` give, for every place that has an entry in the answer of `total`,
two key graphs that spell exactly the keys that the answer for the place may still need and those it
knows. -/
theorem Answering.query_exact {F : Functions} (h : Answering F) {c : Ctx} {A : Annotations}
    {L : Limits} {π : Place} (hδ : c.δ = F.precision) (hc : c.Representable)
    (hL : L.Representable) (hS : Setup c A L) (hπ : HasEntry (F.total c A L) π) :
    (∀ k, Needed c A L π k ↔ (F.query c A L π).1.Spells k) ∧
    (∀ k, Known c A L π k ↔ (F.query c A L π).2.Spells k) :=
  h.2.2.2.2.2.2.2.2.2.2.1 c A L π hδ hc hL hS hπ

/-- Functions that meet `Answering` give, for every place that has an entry in the answer of `total`,
every key, and then every key is one without which the place never has a value, or exactly the keys
that are. -/
theorem Answering.must_exact {F : Functions} (h : Answering F) {c : Ctx} {A : Annotations}
    {L : Limits} {π : Place} (hδ : c.δ = F.precision) (hc : c.Representable)
    (hL : L.Representable) (hS : Setup c A L) (hπ : HasEntry (F.total c A L) π) :
    match F.must c A L π with
    | .all => ∀ k, Must c A L π k
    | .keys ks => ∀ k, Must c A L π k ↔ k ∈ ks :=
  h.2.2.2.2.2.2.2.2.2.2.2 c A L π hδ hc hL hS hπ

/-- The functions of the Rust answer every representable request as the laws say, when `query` and
`must` of the Rust refine their Lean sets of keys (`QueryRefines`, `MustRefines`, not yet proven),
and the plan decides and reports the room of the query (`Decide.room`: the Rust does not check the
room yet). -/
theorem answering (hq : QueryRefines) (hmu : MustRefines) (hRoom : Decide.room) :
    Answering rustFunctions :=
  have hm := Lemma.Machine.machine_of_step stepRefines
    stepCursor_proof Encode.newRefines determinism
  answering_of_refines Encode.newRefines (planRefines hRoom) Encode.intakeRefines hm.1 hm.2.1 hm.2.2.1
    hm.2.2.2 hq hmu Encode.encodeExists faithful_δRust determinism sweepInTotal

/-- The heaps and memos that `eval`, `sweep` and `total` of the Rust return fit in the bytes of a
Rust `Vec` (`HeapBytes`): within `longest`, no vector that the room of the heap counts passes
`isize::MAX` bytes as it grows. -/
theorem heapBytes : EvalBytes ∧ SweepBytes ∧ TotalBytes :=
  Lemma.Machine.bytes_of_step stepRefines stepCursor_proof determinism

end Lemma.Proofs
