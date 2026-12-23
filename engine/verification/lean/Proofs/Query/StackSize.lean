module
public import Proofs.Query.NeedStack
public import Proofs.Query.SizeWorld

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Size

open plan.occurrences.Direct.Insts eval.query.ways

/-- Only the allocation host can refuse a link. -/
theorem eval_query_ways_NeedStack_try_push (ns : NeedStack) (key : Usize) :
    Post (ns.try_push (Lemma_irPlanTypingSlot _) key ()) fun r => r.1 = .Ok () := by
  unfold NeedStack.try_push NeedStack.pad
  refine post_bind (post_true _) fun t _ => ?_
  rw [Std.bind_assoc]
  refine post_bind (P := fun r => r.1 = .Ok ()) ?_ ?_
  swap
  · rintro ⟨r,v,o,i,⟨⟩⟩ hr
    change r = _ at hr
    subst r
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine post_bind (post_true _) fun _ _ => ?_
    refine post_bind (post_true _) ?_
    rintro ⟨_,_⟩ _
    exact post_bind (post_true _) fun _ _ => post_ok.mpr rfl
  unfold NeedStack.pad_loop
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨v,⟨⟩⟩ _
  simp only [NeedStack.pad_loop.body,Lemma_irPlanTypingSlot.store,Std.bind_assoc,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  split
  · exact post_bind (post_true _) fun _ _ => post_ok.mpr trivial
  · exact post_ok.mpr rfl

end Lemma.Size
