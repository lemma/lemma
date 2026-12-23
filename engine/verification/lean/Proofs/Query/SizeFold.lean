module

public import Proofs.Query.SizeLists

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.QueryTable

namespace Lemma.Size
open eval.query.table

open eval.query.astep

theorem direct_initial_writes (top fin : Bool) :
    Post (Gathered.try_initial directIds top fin ()) Writes := by
  cases top <;> simp only [Gathered.try_initial,direct_empty_parts,Std.bind_assoc,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,Bool.false_eq_true,↓reduceIte,
    plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index]
  all_goals
    refine post_bind (post_true _) fun _ _ => ?_
    refine post_bind (post_true _) fun _ _ => post_ok.mpr ⟨_,rfl⟩

theorem direct_finish_writes (g : Gathered) (ps : Slice eval.outcome.Place) :
    Post (finish_fold directIds
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) g ps ())
      fun r => ∃ a, r.1 = .Ok a := by
  have reads : Post (lists.try_read_places directIds
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) g ps ())
      fun r => r.1 = .Ok () := by
    unfold lists.try_read_places lists.try_read_places_loop
    refine post_loop (fun _ => True) trivial ?_
    rintro ⟨s,⟨⟩,i⟩ _
    simp only [lists.try_read_places_loop.body,direct_read,Std.bind_assoc,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    size_auto
  unfold finish_fold
  split
  · refine post_bind reads ?_
    rintro ⟨r,t,⟨⟩⟩ hr
    change r = _ at hr
    subst r
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lists.allocated,Gathered.into_result,post_ok]
  · exact post_bind (post_true _) fun _ _ => post_ok.mpr ⟨_,rfl⟩

end Lemma.Size
