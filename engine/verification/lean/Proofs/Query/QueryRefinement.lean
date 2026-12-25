module
public import Proofs.Query.PendingRetained
public import Proofs.Query.RefinedGraph
public import Proofs.Query.WideRefineDirect

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Ir.Execution.Conditions

variable {ctx : eval.context.Ctx} {h : eval.heap.Heap} {c : Ctx} {memo : eval.outcome.Memo}
  {es : List Entry} {root : eval.outcome.Place} {π : Place}

theorem QueryInputs.target_index (input : QueryInputs ctx h c memo es root π) :
    ∃ i, memo.index_of root = ok (some i) ∧ (es.map Entry.place)[i.val]? = some π := by
  obtain ⟨o,call,found⟩ := spec_imp_exists
    (Lemma.Machine.index_of_spec input.wf.1.1 input.wf.2.2.1 input.memo input.place)
  cases o with
  | none =>
    obtain ⟨e,he,eq⟩ := input.entry
    exact absurd eq (found.1.mp rfl e he)
  | some i =>
    obtain ⟨e,he,eq⟩ := found.2 i rfl
    exact ⟨i,call,by rw [List.getElem?_map,he]; simp [eq]⟩

theorem QueryInputs.refine_pending {W : eval.query.world.World} {ps : List Place}
    {target : Usize} (input : QueryInputs ctx h c memo es root π)
    (atTarget : (es.map Entry.place)[target.val]? = some π) (same : W.ctx = ctx)
    (cl : eval.query.machine.Closed × Option eval.query.machine.Requireds)
    (retained : CloseLoop.Retained ctx.program.exprs.nodes.val c π W h ps cl.2) :
    ∃ after, eval.query.refine W h memo target cl = ok (.Ok after,h) ∧
      RefinedClosed c π es cl.1 after := by
  subst ctx
  obtain ⟨after,call,correct⟩ := direct_refine retained input atTarget cl.1
  unfold pendingDirect at call
  refine ⟨after,?_,correct⟩
  cases cl
  simp only [eval.query.refine,call,uncurry,bind_ok]

end Lemma.Link
