module
public import Proofs.Query.DirectKeyOps

public import Proofs.Query.DecisionSet

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Lemma.Link.QueryLists

open Lemma.eval Lemma.eval.query.astep Lemma.Link.QueryTable

/-- Erase the unit host after reading a prefix in the ordinary world. -/
def directNeed (reps : ReadReps) (ps : Slice outcome.Place) (more : alloc.vec.Vec outcome.Place) : Result (core.result.Result Bool query.table.Halt × alloc.vec.Vec outcome.Place) := do
  let (r, more1, _) ← try_need_in_order
    (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot outcome.Place) reps ps more ()
  ok (r, more1)

/-- The ordinary row call returns the thunks, the corresponding places and the extended heap. -/
def directElements (h : heap.Heap) (p : outcome.Place) (v e : Usize) :
    Result ((alloc.vec.Vec Usize × alloc.vec.Vec outcome.Place) × heap.Heap) := do
  let (r, h1, _) ← lists.try_element_places
    plan.occurrences.Direct.Insts.Lemma_irEvalSteps_listsMapBuffer h p v e ()
  let pair ← plan.types.copied r
  ok (pair, h1)

def directViolation (r : query.table.Rep) : Result query.table.Rep := do
  let top ← r.is_top
  if top then Lemma.Link.QueryLists.directTop else Lemma.Link.QueryLists.directFinal

end Lemma.Link.QueryLists
