module
public import Generated.Funs

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Lemma.Link.QueryLists

open Lemma.eval Lemma.eval.query.astep Lemma.plan.occurrences.Direct.Insts

/- Project the returned host out of the checked operations for proofs of
   their answers. A suspension still carries the heap and queued places. -/

def directNew : Result Gathered := do
  let (r,_) ← Gathered.try_new Lemma_irEvalTableIndexBuffer ()
  plan.types.copied r

def directMerge (g : Gathered) (other : AResult) : Result Gathered := do
  let (r,g1,_) ← Gathered.try_join Lemma_irEvalTableIndexBuffer
    (Lemma_irPlanTypingSlot outcome.Place) g other ()
  plan.types.copied r
  ok g1

abbrev DirectResult (α : Type) := core.result.Result α query.table.Halt ×
  heap.Heap × alloc.vec.Vec outcome.Place

def directSearch (h : heap.Heap) (look : Look) (p : outcome.Place) (mode : Mode)
    (fixed : Slice outcome.Entry) (more : alloc.vec.Vec outcome.Place) :
    Result (DirectResult Gathered) := do
  let (r,h1,m1,_) ← try_search Lemma_irEvalQueryAstepSearchBuffer
    Lemma_irEvalQueryAstepSearchStep h look p mode fixed more ()
  ok (r,h1,m1)

def directMember (ctx : context.Ctx) (h : heap.Heap) (rr : ReadReps)
    (p : outcome.Place) (more : alloc.vec.Vec outcome.Place) : Result (DirectResult AResult) := do
  let (r,h1,m1,_) ← try_abstract_member Lemma_irEvalCellsFrameBuffer
    (Lemma_irPlanPremisesTableBuffer outcome.Place) Lemma_irEvalTableIndexBuffer
    (Lemma_irPlanTypingSlot outcome.Place) ctx h rr p more ()
  ok (r,h1,m1)

def directFold (ctx : context.Ctx) (h : heap.Heap) (rr : ReadReps)
    (p : outcome.Place) (f : Fold) : Result (core.result.Result AResult query.table.Halt × heap.Heap) := do
  let (r,h1,_) ← try_strict_fold Lemma_irEvalQueryAstepSearchBuffer
    Lemma_irEvalQueryAstepSearchStep ctx h rr p f ()
  ok (r,h1)

def directLookup (ctx : context.Ctx) (h : heap.Heap) (look : Look)
    (p : outcome.Place) (more : alloc.vec.Vec outcome.Place) : Result (DirectResult AResult) := do
  let (r,h1,m1,_) ← lists.try_lookup Lemma_irEvalQueryAstepSearchBuffer
    Lemma_irEvalQueryAstepSearchStep (Lemma_irPlanTypingSlot query.table.Rep)
    (Lemma_irPlanPremisesTableBuffer U32) ctx h look p more ()
  ok (r,h1,m1)

def directKeyed (h : heap.Heap) (look : Look) (p : outcome.Place)
    (l : Usize) (more : alloc.vec.Vec outcome.Place) : Result (DirectResult AResult) := do
  let (r,h1,m1,_) ← lists.try_keyed Lemma_irEvalQueryAstepSearchBuffer
    Lemma_irEvalQueryAstepSearchStep Lemma_irEvalCellsRowBuffer Lemma_irEvalCellsFrameBuffer
    (Lemma_irPlanTypingSlot query.table.Rep) (Lemma_irPlanTypingSlot outcome.Entry)
    h look p l more ()
  ok (r,h1,m1)

def directEnd (ctx : context.Ctx) (h : heap.Heap) (look : Look) (p : outcome.Place)
    (l : Usize) (more : alloc.vec.Vec outcome.Place) : Result (DirectResult AResult) := do
  let (r,h1,m1,_) ← lists.try_end Lemma_irEvalQueryAstepSearchBuffer
    Lemma_irEvalQueryAstepSearchStep Lemma_irEvalCellsRowBuffer ctx h look p l more ()
  ok (r,h1,m1)

def directBody (ctx : context.Ctx) (h : heap.Heap) (look : Look) (p : outcome.Place)
    (l : Usize) (more : alloc.vec.Vec outcome.Place) : Result (DirectResult AResult) := do
  let (r,h1,m1,_) ← lists.try_body_operator Lemma_irEvalSteps_listsFindBuffer
    Lemma_irEvalQueryAstepSearchBuffer Lemma_irEvalQueryAstepSearchStep
    (Lemma_irPlanTypingSlot query.table.Rep) (Lemma_irPlanTypingSlot Bool)
    (Lemma_irPlanTypingSlot (Option (query.table.Rep × Option outcome.Place)))
    ctx h look p l more ()
  ok (r,h1,m1)

end Lemma.Link.QueryLists
