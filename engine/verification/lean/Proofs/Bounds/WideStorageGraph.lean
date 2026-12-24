module
public import Proofs.Bounds.WideStorageWork
public import Proofs.Bounds.WorkLimit
public import Proofs.Query.QueryEntryHost

/-! The retained graph uses the ordinary checked output buffers. Its
capacity depends on the program, request and caller retention only.
The actual history still determines which allocation can be refused. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph eval.query.graph HeapSpec QueryTable
open plan.occurrences.Direct.Insts Closure RoomUnit QueryWorld QueryHnf
open Lemma.Size QueryContract Conditions

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {bound : Nat}
    {state : M} {prior : List Event} {c : Ctx} {π : Place} {ctx : context.Ctx}
    {start heap : eval.heap.Heap} {memo : outcome.Memo} {es : List Entry} {pi : outcome.Place}
    {retained : Nat} {before after : query.machine.Closed} {ps : List Place}

/-- Apply the same program allowance used by the public query to the
post-filter graph, including both adjacency directions and pruning. -/
theorem OutputStorage.refined_graph (buffers : OutputStorage host m live bound)
    (hin : QueryInputs ctx start c memo es pi π)
    (cells : start.cells.val.length ≤ totalWork c + retained)
    (space : querySlotsBound c π retained ≤ bound)
    (units : UnitDiscovery host m live ctx c.prog)
    (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (length : heap.cells.val.length ≤ start.cells.val.length + queryCost c π)
    (count : before.givens.val.length ≤ fieldLimit c π) {visited : Place → Prop}
    (closed : ClosedOver c ctx.request.values.val heap ps .Pending visited before)
    (refined : RefinedClosed c π es before after)
    (here : live state prior) (paid : Passed m prior) :
    try_needed_graph (graphOps host) (paths.PathBuffer.Blanket host) (pruneOps host)
      heap after state ⦃ r => WorldEnded m live prior id
        (do let ans ← eval.query.graph.needed_graph heap after; ok (ans,())) (r.1,(),r.2) ⦄ := by
  have limit : querySlots c π retained ≤ bound :=
    (query_slots_bound hin.setup π retained).trans space
  simp only [querySlots,max_le_iff] at limit
  have room := OutputRoom.of_input hin (bound := bound) units length (by omega)
  exact buffers.pending_graph room hw le_rfl (refined.length.trans count)
    closed refined.closure refined.subset here paid

end Lemma.Ir.Execution
