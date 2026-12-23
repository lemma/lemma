module
public import Proofs.Query.SizeJoin

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.QueryTable

namespace Lemma.Size
open eval.query.table

theorem direct_rigidity (h : eval.heap.Heap) (v : Usize) :
    Post (try_is_rigid directIds h v ()) Writes := by
  simp only [try_is_rigid,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (post_true _) fun stack _ => ?_
  unfold try_is_rigid_loop
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨⟨⟩,s,b⟩ _
  simp only [try_is_rigid_loop.body,plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  size_walk
  all_goals exact ⟨_,rfl⟩

theorem direct_value_writes (h : eval.heap.Heap) (v : Usize) :
    Post (Rep.try_of_outcome directIds h (.Val v) ()) Writes := by
  unfold Rep.try_of_outcome
  refine written (direct_rigidity h v) ?_
  intro rigid
  simp only [core.result.Result.Insts.CoreOpsTry.branch,direct_empty_parts,
    direct_insert_id,Std.bind_assoc,uncurry,bind_ok]
  size_walk
  all_goals exact ⟨_,rfl⟩

end Lemma.Size
