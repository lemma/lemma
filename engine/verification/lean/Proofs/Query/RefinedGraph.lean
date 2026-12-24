module
public import Proofs.Query.GuardedGraph
public import Proofs.Query.WideFast
public import Proofs.Query.WideRefine
public import Proofs.Veto.WideSchedule

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryContract

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Ir.Execution.Conditions
open Lemma.Ir.ScalarSchedule

theorem refined_graph_spec {ctx : eval.context.Ctx}
    {heap1 : eval.heap.Heap} {c : Ctx} {memo : eval.outcome.Memo}
    {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) {heap : eval.heap.Heap}
    {ps : List Place} (hwf : WfHeap ctx.program.exprs.nodes.val heap)
    {cl : eval.query.machine.Closed}
    (hcl : ClosedOver c ctx.request.values.val heap ps .Pending (CloseLoop.Visited c π) cl)
    {selected : eval.query.machine.Closed} (result : RefinedClosed c π es cl selected) :
    eval.query.graph.needed_graph heap selected ⦃ r => match r with
      | .Ok g => ∀ k, GuardedDemand c c.ann π Set.univ k ↔ (decodeGraph g).Spells k
      | .Err s => s = .Index ∧ heapRoom < max heap.cells.val.length selected.givens.val.length ⦄ := by
  have kind := result.closure.trans hcl.1
  have subset := result.subset
  cases result with
  | empty none =>
    exact guarded_graph_spec _ hin hwf hcl kind subset (by simp [none])
  | inactive no =>
    refine spec_mono (viable_graph_spec hin hwf hcl) ?_
    rintro (g | reason) answer
    · intro k
      rw [← answer k]
      exact ⟨fun h => h.1,fun h => by
        obtain ⟨_,_,path,_⟩ := h.1
        exact (no path.head).elim⟩
    · exact answer
  | plain d inside clear =>
    refine spec_mono (viable_graph_spec hin hwf hcl) ?_
    rintro (g | reason) answer
    · exact fun k => (d.guarded_iff inside clear).trans (answer k)
    · exact answer
  | filtered d ids guards out inside picked mapped eq =>
    obtain ⟨v,log,rfl,recorded,auth,tracks⟩ := picked
    obtain ⟨_,_,terminal,_⟩ := auth.schedule hin.total recorded tracks mapped
    have cover := covers_terminal (π := π) (guards := {g | g ∈ guards}) hin.total terminal
    refine guarded_graph_spec _ hin hwf hcl kind subset ?_
    intro g mem
    exact (RefinedClosed.retained eq g mem).trans
      (WideSchedule.pass hin.total inside hin.entry cover)

end Lemma.Link.QueryContract
