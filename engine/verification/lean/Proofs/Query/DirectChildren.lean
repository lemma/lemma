module

public import Proofs.Query.DirectWorld

@[expose] public section

open Aeneas Aeneas.Std Result WP

namespace Lemma.Link.WorldStorage

open eval eval.query.table eval.query.world plan.occurrences.Direct.Insts

/- The global traversal and individual path walks use the same operations.
   Project out only the unit state of the direct host. -/

def directInsert (w : World) (p : outcome.Place) (s : IdSet) :
    Result (core.result.Result Unit Halt × World × IdSet) := do
  let (r,t,u,_) ← w.try_insert_id Lemma_irEvalQueryWorldRecordBuffer p s ()
  ok (r,t,u)

def directSize (w : World) (h : heap.Heap) (i e : Usize) (s : IdSet) :
    Result (core.result.Result Unit Halt × World × heap.Heap × IdSet) := do
  let (r,t,g,v,_) ← w.try_size_read Lemma_irEvalQueryWorldRecordBuffer
    Lemma_irEvalCellsFrameBuffer h i e s ()
  ok (r,t,g,v)

def directApps (w : World) (h : heap.Heap) (s : Reached) (n : Usize) :
    Result (core.result.Result (alloc.vec.Vec Reached) Halt × World × heap.Heap) := do
  let (r,t,g,_) ← try_app_children Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
    Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
    (Lemma_irPlanTypingSlot _) w h s n ()
  ok (r,t,g)

def directRows (w : World) (h : heap.Heap) (s : Reached) (l : Usize) (k : Option Usize) :
    Result (core.result.Result (alloc.vec.Vec Reached) Halt × World × heap.Heap) := do
  let (r,t,g,_) ← try_row_children Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
    Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
    (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) w h s l k ()
  ok (r,t,g)

def directRowsPlace (w : World) (h : heap.Heap) (i l : Usize) :
    Result (Option outcome.Place × heap.Heap) := do
  let (r,g,_) ← w.try_rows_place Lemma_irEvalStepsApplicationBuffer
    Lemma_irEvalCellsFrameBuffer h i l ()
  let p ← plan.types.copied r
  ok (p,g)

def directPush (into : alloc.vec.Vec Reached) (add : Slice Reached) :
    Result (alloc.vec.Vec Reached) := do
  let (r,v,_) ← try_push_reached Lemma_irEvalTableIndexBuffer
    (Lemma_irPlanTypingSlot _) into add ()
  plan.types.copied r
  ok v

end Lemma.Link.WorldStorage
