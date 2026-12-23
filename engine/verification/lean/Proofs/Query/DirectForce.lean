module
public import Generated.Funs

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Lemma.Link.QueryLists

/-- A direct force borrows the heap. Pair it with the result for use
    in the invariant shared with element construction. -/
def directForce (h : eval.heap.Heap) (look : eval.query.astep.Look) (t : Usize) :
    Result (core.result.Result (Option (eval.query.table.Rep × Option eval.outcome.Place))
      eval.query.table.Halt × eval.heap.Heap) := do
  let (r,_) ← eval.query.astep.lists.try_forced_of
    plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer h look t ()
  ok (r,h)

end Lemma.Link.QueryLists
