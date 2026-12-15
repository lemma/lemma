module
public import Proofs.Query.SearchLaunch

/-! The places that a failing abstract step actually asks the machine to intern. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.Demand

/-- The first miss and the suffix appended to the request vector are own reads.
The global reads of an open member are produced separately by the global walk. -/
def OwnMiss (nodes : List ir.program.Node) (w : World) (π : Place)
    (heap : eval.heap.Heap) (more more' : alloc.vec.Vec eval.outcome.Place)
    (q : eval.outcome.Place) : Prop :=
  ∃ σ σs, PlaceRep nodes heap q σ ∧
    List.Forall₂ (PlaceRep nodes heap) (more'.val.drop more.val.length) σs ∧
    ∀ τ ∈ σ :: σs, MayReadOwn w π τ

/-- The additive step specification with physical origins for the misses. -/
def OwnStepSpecG (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (N : Nat) (Dr : Place → Nat) (Og : Place → List RoomLedger.SObj) : Prop :=
  ∀ (heap : eval.heap.Heap) (depths : eval.query.table.DepthTable) (limit : Usize)
    (reps : eval.query.astep.ReadReps) (gs : List Place) (R : Place → ARec)
    (p : eval.outcome.Place) (π : Place) (more : alloc.vec.Vec eval.outcome.Place)
    (S : List RoomLedger.SObj), (∀ x ∈ Og π, x ∈ S) →
    RequestRep heap ctx.request w.ctx.req → WfRequest heap ctx.request → WfHeap nodes heap →
    CellsSmall heap → DepthRep nodes heap depths → limit.val = w.depthLimit →
    QuerySearch.ReadRepsRep nodes heap reps gs R → (∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) →
    (∀ ρ ∈ gs, Demands w π ρ) → PlaceRep nodes heap p π → OutcomeReach.Reached w A π →
    heap.cells.val.length + Dr π + unheld nodes heap S ≤ ledgerB w A N →
    ledgerB w A N + more.val.length + Dr π + 2 ≤ Usize.max →
    eval.query.astep.abstract_step ctx heap depths limit reps p more ⦃ r =>
      Dispatch ctx heap depths limit reps p gs.length (ledgerB w A N) ∧
      AStepPost nodes w gs π heap more r ∧ AStepGrowS nodes S heap more (Dr π) r ∧
      (∀ q, r.1 = .Err q → OwnMiss nodes w π r.2.1 more r.2.2.2 q) ∧
      (∀ x, r.1 = .Ok x → StepDone w π gs) ∧ (∀ q, r.1 = .Err q → ¬ StepDone w π gs) ⦄

end Lemma.Link.QueryAStep
