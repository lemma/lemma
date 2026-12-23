module
public import Proofs.Query.DirectWorld

@[expose] public section

open Aeneas Aeneas.Std Result WP

namespace Lemma.Link.WorldStorage

open eval eval.query.table eval.query.world plan.occurrences.Direct.Insts

/-- Drop the empty host state after running the common computation. -/
def directCompute (w : World) (h : heap.Heap) (id : Usize) :
    Result (core.result.Result Record Halt × World × heap.Heap) := do
  let (r,t,g,_) ← World.try_compute Lemma_irEvalQueryWorldProjectionBuffer
    Lemma_irEvalQueryAstepSupplyBuffer Lemma_irEvalSteps_listsMapBuffer
    (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
    (Lemma_irPlanTypingSlot _) Lemma_irEvalPathsPathBuffer Lemma_irEvalStacksVisitBuffer
    (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanPremisesTableBuffer _)
    Lemma_irEvalContextDimensionBuffer (Lemma_irPlanTypingSlot _) Lemma_irEvalContextSearchBuffer
    (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) w h id ()
  ok (r,t,g)

theorem try_compute_eq (w : World) (h : heap.Heap) (id : Usize) :
    World.try_compute Lemma_irEvalQueryWorldProjectionBuffer
    Lemma_irEvalQueryAstepSupplyBuffer Lemma_irEvalSteps_listsMapBuffer
    (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
    (Lemma_irPlanTypingSlot _) Lemma_irEvalPathsPathBuffer Lemma_irEvalStacksVisitBuffer
    (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanPremisesTableBuffer _)
    Lemma_irEvalContextDimensionBuffer (Lemma_irPlanTypingSlot _) Lemma_irEvalContextSearchBuffer
    (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) w h id () = (do
      let (r,t,g) ← directCompute w h id
      ok (r,t,g,())) := restore_three _

theorem try_id_eq (w : World) (p : outcome.Place) :
    World.try_id Lemma_irEvalQueryWorldRecordBuffer w p () = (do
      let (r,t) ← w.id p
      ok (r,t,())) := restore_pair _

end Lemma.Link.WorldStorage
