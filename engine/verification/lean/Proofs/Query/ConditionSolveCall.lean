module
public import Proofs.Bounds.GuardSolution
public import Proofs.Query.ConditionInputs

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.machine RequiredLoop QueryTable Lemma.Size WorldEnsure QueryContract QueryTop
open Lemma.plan.occurrences.Direct.Insts

variable {ctx : context.Ctx} {memo : outcome.Memo} {es : List Entry} {c : Ctx}
  {W : query.world.World} {h : heap.Heap} {π : Place} {pi : outcome.Place}

/-- The accepting solver terminates even outside the sufficient room
bound. Every index stop exceeds the allowance, and a completed round
retains the original context and the cost of the outside row. -/
theorem accepting_call (hin : QueryInputs ctx h c memo es pi π)
    (hc : W.ctx = requiredCtx ctx) (hk : W.kind = .Accepting)
    (world : WorldRep ctx.program.exprs.nodes.val c (worldOf c .Accepting) W h [])
    (ways : W.ways.ways.val.length = 1) (glob : W.global_sets.val = []) (prev : W.prev.val = []) :
    try_solve Lemma_irEvalQueryMachineRequiredBuffer W h pi true () ⦃ r =>
      match r.1 with
      | .Err reason => reason = .Index ∧ Full (h.cells.val.length + requiredCost c π)
      | .Ok u =>
        Solution ⟨W,h,[]⟩ true ctx.program.exprs.nodes.val c (some c.rowDepth) π r.2.1 r.2.2.1 u ∧
        FinishedMade ctx.program.exprs.nodes.val c (some c.rowDepth) π.frame.start r.2.1 r.2.2.1 u.1 ∧
        r.2.2.1.cells.val.length + (u.1.sets.val.length + 1) ≤ h.cells.val.length + requiredCost c π ⦄ := by
  obtain ⟨e,he,rfl⟩ := hin.entry
  obtain ⟨E,WS,made,_⟩ := accepting_start_exact hin.setup hin.total he hin.representable
    hin.precision hin.rep hin.wf hc hk world ways glob prev
  have ent := CleanEntry.entry_round hin.setup hin.total (O := fun _ _ => False)
    (E := fun _ _ => False) he
  obtain ⟨⟨r,A,g,⟨⟩⟩,call,answer⟩ := spec_imp_exists (solve_core true
    (representable_none hin.representable) hin.precision
    (fun _ h => by cases h; exact ⟨_,_,E⟩) (fun _ h => by cases h; exact made)
    WS (fun _ => hk) hin.place ent.1 ent.2)
  have paid := (accepting_storage hin hc hk world ways glob prev).out call
  rw [call,spec_ok]
  cases r with
  | Err => exact ⟨answer,paid.1⟩
  | Ok u => exact paid.2 u rfl

/-- What the search of `required` returns from the heap `start`: the keys of `Required`, each once, in
an extension of `start` that is well formed and has small cells, or a stop for the indices. -/
def DependencyFound (nodes : List ir.program.Node) (start : heap.Heap) (c : Ctx) (π : Place)
    (out : heap.Heap) : core.result.Result query.machine.RequiredKeys storage.Stop → Prop
  | .Ok keys => KeyFound (Required c c.ann π) out keys ∧
      HeapExtends start out ∧ WfHeap nodes out ∧ CellsSmall out
  | .Err reason => reason = .Index ∧ ¬ 64 * (start.cells.val.length + requiredCost c π) < 2 ^ Usize.numBits

end Lemma.Ir.Execution.Conditions
