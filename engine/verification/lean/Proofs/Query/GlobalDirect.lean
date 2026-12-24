module
public import Proofs.Query.WalkDirect

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.WorldStorage

open eval eval.query.table eval.query.world plan.occurrences.Direct.Insts

/-- Project out the direct host's unit state at the two world boundaries. -/
def unitPlaces (w : World) (h : heap.Heap) (units : Slice (Usize × Usize × Usize)) :
    Result (core.result.Result IdSet storage.Stop × World × heap.Heap) := do
  let (r,t,next,_) ← w.try_unit_places Lemma_irEvalQueryWorldRoundBuffer
    Lemma_irEvalQueryGraphUnitSites (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) h units ()
  ok (r,t,next)

def keepGlobals (w : World) (d l : Usize) (out : IdSet) :
    Result (core.result.Result Unit storage.Stop × World) := do
  let (r,t,_) ← w.try_keep_globals Lemma_irEvalTableIndexBuffer (Lemma_irPlanTypingSlot _) d l out ()
  ok (r,t)

theorem direct_unit_places (w : World) (h : heap.Heap) (units : Slice (Usize × Usize × Usize)) :
    w.try_unit_places Lemma_irEvalQueryWorldRoundBuffer Lemma_irEvalQueryGraphUnitSites
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) h units () = (do
        let (r,t,next) ← unitPlaces w h units
        ok (r,t,next,())) := restore_three _

theorem direct_keep_globals (w : World) (d l : Usize) (out : IdSet) :
    w.try_keep_globals Lemma_irEvalTableIndexBuffer (Lemma_irPlanTypingSlot _) d l out () = (do
      let (r,t) ← keepGlobals w d l out
      ok (r,t,())) := restore_pair _

theorem direct_nameable (ctx : context.Ctx) (d l : Usize) :
    query.graph.try_nameable_units Lemma_irEvalQueryGraphUnitBuffer (Lemma_irPlanPremisesTableBuffer _)
      ctx d l () = (do
        let r ← query.graph.nameable_units ctx d l
        ok (r,())) := by
  unfold query.graph.nameable_units
  simp only [Std.bind_assoc]
  cases query.graph.try_nameable_units Lemma_irEvalQueryGraphUnitBuffer (Lemma_irPlanPremisesTableBuffer _)
      ctx d l () with
  | ret a => rcases a with ⟨r,⟨⟩⟩; simp only [bind_ok,uncurry]
  | div => simp only [Std.bind_div]
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp only [bind_fail]

theorem direct_index :
    Lemma_irEvalQueryWorldRoundBuffer.ProjectionBufferInst.tableIndexBufferInst =
      QueryTable.directIds := rfl

end Lemma.Link.WorldStorage
