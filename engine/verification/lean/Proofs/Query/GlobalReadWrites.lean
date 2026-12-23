module
public import Proofs.Query.SizeJoin
public import Proofs.Query.GlobalMarks

@[expose] public section
open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Link.QueryTable

namespace Lemma.Size
open eval.query.table eval.query.world plan.occurrences.Direct.Insts Lemma.Link.Globals

/-- Both passes over the walk reduce to direct set insertions. -/
theorem direct_own_writes (own : Slice IdSet) (out : IdSet) :
    Post (try_own_reads directIds (Lemma_irPlanTypingSlot _) own out ()) Writes := by
  unfold try_own_reads try_own_reads_loop
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨s,⟨⟩,wanted,k⟩ _
  simp only [try_own_reads_loop.body,Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  split
  swap
  · exact post_ok.mpr ⟨_,rfl⟩
  refine post_bind (post_true _) fun t _ => post_bind (post_true _) fun _ _ =>
    post_bind (post_true _) fun _ _ => ?_
  refine post_bind (direct_insert_writes s t) ?_
  rintro ⟨r,dst,⟨⟩⟩ ⟨x,h⟩
  change r = _ at h
  subst r
  simp only [uncurry,bind_ok]
  exact post_bind (post_true _) fun _ _ => post_ok.mpr trivial

theorem direct_edge_writes (steps : Slice StepE) (wanted : Slice Bool) (out : IdSet) :
    Post (try_step_reads directIds steps wanted out ()) Writes := by
  unfold try_step_reads try_step_reads_loop
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨s,⟨⟩,i⟩ _
  simp only [try_step_reads_loop.body]
  split
  swap
  · exact post_ok.mpr ⟨_,rfl⟩
  refine post_bind (post_true _) ?_
  rintro ⟨_,_,t⟩ _
  simp only [uncurry]
  refine post_bind (post_true _) fun _ _ => ?_
  split
  swap
  · exact post_bind (post_true _) fun _ _ => post_ok.mpr trivial
  refine post_bind (direct_insert_writes s t) ?_
  rintro ⟨r,dst,⟨⟩⟩ ⟨x,h⟩
  change r = _ at h
  subst r
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  exact post_bind (post_true _) fun _ _ => post_ok.mpr trivial

end Lemma.Size
