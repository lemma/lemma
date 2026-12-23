module
public import Proofs.Query.SizeListBase

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link.QueryTable Lemma.Link.QueryLists eval.query.astep
open Lemma.plan.occurrences.Direct.Insts

variable {C : Caps} {cells : List eval.heap.Cell}


theorem direct_distinct_size (ps : Slice eval.outcome.Place) : Post (eval.query.astep.try_distinct
    plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer
    (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) ps ()) fun r =>
    ∃ v, r.1 = .Ok v ∧ v.val.length ≤ ps.val.length := by
  simp only [eval.query.astep.try_distinct,
    plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (post_true _) fun t _ => ?_
  unfold eval.query.astep.try_distinct_loop
  refine post_loop (fun x => x.2.2.2.val ≤ ps.val.length ∧ x.2.1.val.length ≤ x.2.2.2.val)
    ⟨by simp, by simp⟩ ?_
  rintro ⟨⟨⟩,v,t,k⟩ ⟨a1,a2⟩
  simp only [eval.query.astep.try_distinct_loop.body,
    plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  split
  · exact post_ok.mpr ⟨v,rfl,a2.trans a1⟩
  size_auto

theorem Link_QueryLists_directDistinct (ps : Slice eval.outcome.Place) :
    Post (Lemma.Link.QueryLists.directDistinct ps) fun r => r.val.length ≤ ps.val.length := by
  unfold Lemma.Link.QueryLists.directDistinct
  refine post_bind (direct_distinct_size ps) ?_
  rintro ⟨r,⟨⟩⟩ ⟨v,eq,le⟩
  change r = _ at eq
  subst r
  simpa only [uncurry,plan.types.copied,post_ok] using le

theorem eval_query_astep_lists_first_outcomes {l : eval.query.astep.Look}
    (hl : RepsIn C cells l.reps) (h : eval.heap.Heap) (ps : Slice eval.outcome.Place) :
    Post (eval.query.astep.lists.first_outcomes Lemma_irEvalQueryAstepWitnessBuffer (Lemma_irPlanTypingSlot eval.outcome.Entry) h l ps ()) fun r => Grew h (ps.val.length * 5) r.2.1 ∧
      OnStop r.1 (Full (h.cells.val.length + ps.val.length * 5)) ∧
      OnOk r.1 fun v => v.val.length = ps.val.length := by
  unfold eval.query.astep.lists.first_outcomes eval.query.astep.lists.first_outcomes_loop
  refine post_loop (fun x => x.2.2.2.val ≤ ps.val.length ∧ Grew h (x.2.2.2.val * 5) x.1 ∧
    x.2.2.1.val.length = x.2.2.2.val) ⟨by simp, Grew.refl _, by simp⟩ ?_
  rintro ⟨h1, ⟨⟩, v, k⟩ ⟨a1, a2, a3⟩
  simp only [eval.query.astep.lists.first_outcomes_loop.body,Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  lists_walk
  all_goals size_done

end Lemma.Size
