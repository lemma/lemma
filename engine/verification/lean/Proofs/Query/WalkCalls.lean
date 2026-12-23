module
public import Proofs.Query.DirectChildren
public import Proofs.Query.WalkDirect

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.WorldStorage

open eval eval.query.table eval.query.world plan.occurrences.Direct.Insts

private theorem restore_four {A B C D : Type} (x : Result (A × B × C × D × Unit)) :
    x = (do
      let (a,b,c,d) ← (do let (a,b,c,d,_) ← x; ok (a,b,c,d))
      ok (a,b,c,d,())) := by
  simp only [Std.bind_assoc]
  cases x with
  | ret a => rcases a with ⟨r,t,u,v,⟨⟩⟩; simp only [bind_ok,uncurry]
  | div => simp only [Std.bind_div]
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp only [bind_fail]

/-- Forget the terminal unit state of a walk with all allocations granted. -/
def directWalk (w : World) (h : heap.Heap) (k : Usize) := do
  let (r,t,u,_) ← try_walk Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      (Lemma_irPlanTypingSlot _) Lemma_irEvalPathsPathBuffer w h k ()
  ok (r,t,u)

theorem try_walk_eq (w : World) (h : heap.Heap) (k : Usize) :
    try_walk Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      (Lemma_irPlanTypingSlot _) Lemma_irEvalPathsPathBuffer w h k () = (do
      let (r,t,u) ← directWalk w h k
      ok (r,t,u,())) := restore_three _

/-- Project the same host state out of a named unit read. -/
def directUnit (w : World) (h : heap.Heap) (k m u : Usize) := do
  let (r,t,g,_) ← World.try_unit_reads_of Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      (Lemma_irPlanTypingSlot _) Lemma_irEvalPathsPathBuffer w h k m u ()
  ok (r,t,g)

theorem try_unit_eq (w : World) (h : heap.Heap) (k m u : Usize) :
    World.try_unit_reads_of Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      (Lemma_irPlanTypingSlot _) Lemma_irEvalPathsPathBuffer w h k m u () = (do
      let (r,t,g) ← directUnit w h k m u
      ok (r,t,g,())) := restore_three _

/-- The state of the direct host is a unit. The returned heap and world
retain all effects of the call. -/
def directUnitWays (w : World) (h : heap.Heap) (fs : Slice (Usize × Usize × Usize)) :=
  Std.bind (World.try_unit_ways Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      (Lemma_irPlanTypingSlot _) Lemma_irEvalPathsPathBuffer w h fs ()) fun x =>
    ok (x.1,x.2.1,x.2.2.1)

theorem try_ways_eq (w : World) (h : heap.Heap) (fs : Slice (Usize × Usize × Usize)) :
    World.try_unit_ways Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      (Lemma_irPlanTypingSlot _) Lemma_irEvalPathsPathBuffer w h fs () = (do
      let (r,t,g) ← directUnitWays w h fs
      ok (r,t,g,())) := restore_three _

theorem try_follow_eq (ctx : context.Ctx) (h : heap.Heap) (np : paths.NamedPaths)
    (memo : outcome.Memo) (p : outcome.Place) (sup : Usize × Usize) :
    paths.try_follow_alone Lemma_irEvalStacksVisitBuffer Lemma_irEvalPathsPathBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer (Lemma_irPlanPremisesTableBuffer _)
      Lemma_irEvalContextDimensionBuffer (Lemma_irPlanTypingSlot _)
      Lemma_irEvalContextSearchBuffer ctx h np memo p sup () = (do
      let (r,t,u,s) ← paths.follow_alone ctx h np memo p sup
      ok (r,t,u,s,())) := restore_four _

theorem try_size_eq (w : World) (h : heap.Heap) (i e : Usize) (s : IdSet) :
    World.try_size_read Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalCellsFrameBuffer
      w h i e s () = (do
      let (r,t,g,v) ← Lemma.Link.WorldStorage.directSize w h i e s
      ok (r,t,g,v,())) := restore_four _

theorem try_app_eq (w : World) (h : heap.Heap) (s : Reached) (n : Usize) :
    try_app_children Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) w h s n () = (do
      let (r,t,u) ← Lemma.Link.WorldStorage.directApps w h s n
      ok (r,t,u,())) := restore_three _

theorem try_row_eq (w : World) (h : heap.Heap) (s : Reached) (l : Usize) (k : Option Usize) :
    try_row_children Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) w h s l k () = (do
      let (r,t,u) ← Lemma.Link.WorldStorage.directRows w h s l k
      ok (r,t,u,())) := restore_three _

theorem try_forced_eq (w : World) (h : heap.Heap) (t : Usize) :
    World.try_forced_insts Lemma_irEvalQueryWorldRecordBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) w h t () = (do
      let (r,u,_) ← Lemma.Link.WorldStorage.directForced w h t
      ok (r,u,())) := by
  unfold directForced
  simp only [Std.bind_assoc]
  cases World.try_forced_insts Lemma_irEvalQueryWorldRecordBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) w h t () with
  | ret a => rcases a with ⟨r,u,⟨⟩⟩; simp only [bind_ok,uncurry]
  | div => simp only [Std.bind_div]
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp only [bind_fail]

end Lemma.Link.WorldStorage
