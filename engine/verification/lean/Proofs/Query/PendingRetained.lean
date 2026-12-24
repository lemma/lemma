module
public import Proofs.Query.PendingRows
public import Proofs.Query.SelectEntry

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.CloseLoop

open Lemma.Ir QueryTable HeapSpec CloseCalls WorldEnsure

/-- The caller's memo and root still denote the original entries in
the final heap. If a solve ran, the retained sets can be looked up
directly against this final world via Retained.rows. -/
theorem pending_rows {ctx : eval.context.Ctx} {h : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {root : eval.outcome.Place}
    {π : Place} {W : eval.query.world.World} {ps : List Place}
    (input : QueryInputs ctx h c memo es root π)
    (world : WorldRep ctx.program.exprs.nodes.val c (wide c) W h ps)
    (kind : W.kind = .Widening) (vals : W.ctx.request.values.val = ctx.request.values.val) :
    eval.query.machine.viable_pending W h root ⦃ r => match r.1 with
      | .Ok result =>
        QueryInputs ctx r.2.2 c memo es root π ∧ ∃ qs,
          WStep ctx.program.exprs.nodes.val c W h ps r.2.1 r.2.2 qs ∧
          ClosedOver c ctx.request.values.val r.2.2 qs .Pending (Visited c π) result.1 ∧
          Retained ctx.program.exprs.nodes.val c π r.2.1 r.2.2 qs result.2
      | .Err s => s = .Index ⦄ := by
  obtain ⟨e,he,rfl⟩ := input.entry
  refine spec_mono (viable_pending_with_solution input.setup input.total he input.representable
    input.precision world kind input.wf.2.2.1 vals input.place) ?_
  rintro ⟨r,t,g⟩ post
  cases r with
  | Err _ => exact post
  | Ok _ =>
    obtain ⟨qs,step,closed,retained⟩ := post
    exact ⟨input.grow step.heap step.wf step.rep.small,qs,step,closed,retained⟩

end Lemma.Link.CloseLoop
