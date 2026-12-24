module
public import Proofs.Simulation.Calls06

/-! One step of a place of the query: the checked step ends next to the direct step. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Simulation Lemma.Link.HeapSpec

simulate Lemma.eval.query.astep.DispatchBuffer.dispatch by
  intros
  dsimp only [Lemma.eval.query.astep.DispatchBuffer.Blanket,
    Lemma.Simulation.Guarded.Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepDispatchBuffer]
  unfold Lemma.eval.query.astep.DispatchBuffer.Blanket.dispatch
    Lemma.Simulation.Guarded.Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepDispatchBuffer.dispatch
    Lemma.Simulation.Guarded.Lemma.eval.query.astep.abstract_step
  simp only [Std.bind_assoc]
  refine Sim.bind (Lemma.Simulation.T.eval.query.astep.try_abstract_step
    (by assumption) _ _ _ _ _ (by assumption)) (fun history a b paid same => ?_) ?_
  · obtain ⟨r,h,more,s⟩ := a
    obtain ⟨r',h',more',u⟩ := b
    simp only [Paired.rel] at same
    obtain ⟨rfl,rfl,rfl,here⟩ := same
    simp only [uncurry,bind_ok]
    returned
  · rintro G ⟨r,h,more,s⟩; stopped
