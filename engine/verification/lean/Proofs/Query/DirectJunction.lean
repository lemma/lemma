module
public import Generated.Funs

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Lemma.Link.QueryLists

/-- The direct host projection of the shared Boolean scan. -/
def directJunction
  (heap : eval.heap.Heap) (look : eval.query.astep.Look)
  (list : Option eval.outcome.Place) (ps : Slice eval.outcome.Place)
  (absorbing : Bool) (g : eval.query.astep.Gathered) :
  Result ((core.result.Result Unit eval.query.table.Halt) × eval.heap.Heap ×
    eval.query.astep.Gathered)
  := do
  let (r, heap1, g1, _) ←
    eval.query.astep.lists.try_junction
      plan.occurrences.Direct.Insts.Lemma_irEvalCellsOperandBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot
      eval.query.table.Rep)
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
      heap look list ps absorbing g ()
  ok (r, heap1, g1)

end Lemma.Link.QueryLists
