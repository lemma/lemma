module
public import Proofs.Query.DirectInputs
public import Proofs.Query.SizeSets

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.WorldStorage

open eval eval.query.table eval.query.world plan.occurrences.Direct.Insts
open Lemma.Link.QueryTable

def directInsts (h : heap.Heap) (r : Rep) : Result (alloc.vec.Vec Usize) := do
  let (result,_) ← try_insts_of (Lemma_irPlanTypingSlot _) h r ()
  plan.types.copied result

/-- The direct host leaves the shared heap unchanged while collecting receivers. -/
def directForced (w : World) (h : heap.Heap) (t : Usize) :
    Result (core.result.Result (alloc.vec.Vec (Usize × Option outcome.Place)) Halt × World × heap.Heap) := do
  let (r,u,_) ← World.try_forced_insts Lemma_irEvalQueryWorldRecordBuffer
    (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) w h t ()
  ok (r,u,h)

theorem try_rule_eq (w : World) (p : outcome.Place) :
    World.try_rule_id Lemma_irEvalQueryWorldRecordBuffer w p () = (do
      let (r,t) ← w.rule_id p
      ok (r,t,())) := restore_pair _

theorem try_copy_eq (ids : IdSet) :
    IdSet.try_copy QueryTable.directIds ids () = (do
      let s ← ids.copy
      ok (.Ok s,())) := by
  have h := Lemma.Size.try_copy_ids_direct ids
  unfold IdSet.copy
  cases eq : IdSet.try_copy QueryTable.directIds ids () with
  | ret a =>
    rw [eq] at h
    obtain ⟨r,t⟩ := a
    obtain ⟨s,he,-⟩ := post_ok.mp h
    change r = .Ok s at he
    subst r
    simp [uncurry,plan.types.copied]
  | div => simp
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp

end Lemma.Link.WorldStorage
