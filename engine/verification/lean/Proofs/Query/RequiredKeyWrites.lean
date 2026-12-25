module
public import Proofs.Query.RequiredMerge

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable QueryRequired RequiredLoop

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {bound : Nat}
    {collect : Bool} {h : eval.heap.Heap} {x y : IdSet} {S T : Set Key}
open query.machine

private theorem MergeRun.keys {checked : MergeCall M IdSet} {direct : MergeCall Unit IdSet}
    (run : MergeRun m live bound checked direct) :
    MergeRun m live bound (thenMerge checked fun x s => ok (.Ok (KeySet.Keys x),s))
      (thenMerge direct fun x s => ok (.Ok (KeySet.Keys x),s)) := by
  apply run.chain
  intro x
  exact .pure _

local macro "key_calls" : tactic =>
  `(tactic| (intro s
             simp only [KeySet.try_none,KeySet.try_copy,KeySet.try_union,KeySet.try_inter,thenMerge]
             congr 1
             funext ⟨r,t⟩
             cases r <;> simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]))

theorem MergeHost.required_none (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) :
    MergeRun m live bound (KeySet.try_none (table.IndexBuffer.Blanket host))
      (KeySet.try_none QueryTable.directIds) :=
  (b.start_run width).keys.transfer (by key_calls) (by key_calls)

variable {a d : KeySet}

theorem MergeHost.required_copy (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (t : Tracks collect h a S)
    (few : h.cells.val.length ≤ bound) (room : bound + 2 ≤ Usize.max) :
    MergeRun m live bound (KeySet.try_copy (table.IndexBuffer.Blanket host) a)
      (KeySet.try_copy QueryTable.directIds a) := by
  cases a with
  | All => exact MergeRun.pure _
  | Keys x => exact (b.tracked_copy_run width t few room).keys.transfer (by key_calls) (by key_calls)

theorem MergeHost.required_union (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (left : Tracks collect h a S)
    (right : Tracks collect h d T)
    (few : 2 * h.cells.val.length ≤ bound) (room : bound + 2 ≤ Usize.max) :
    MergeRun m live bound (KeySet.try_union (table.IndexBuffer.Blanket host) a d)
      (KeySet.try_union QueryTable.directIds a d) := by
  cases a with
  | All => exact MergeRun.pure _
  | Keys x =>
    cases d with
    | All => exact MergeRun.pure _
    | Keys y =>
      exact (b.tracked_union_run width left right few room).keys.transfer (by key_calls) (by key_calls)

theorem MergeHost.required_inter (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (left : Tracks collect h a S)
    (right : Tracks collect h d T)
    (few : h.cells.val.length ≤ bound) (room : bound + 2 ≤ Usize.max) :
    MergeRun m live bound (KeySet.try_inter (table.IndexBuffer.Blanket host) a d)
      (KeySet.try_inter QueryTable.directIds a d) := by
  cases a with
  | All => exact b.required_copy width right few room
  | Keys x =>
    cases d with
    | All => exact b.required_copy width left few room
    | Keys y =>
      exact (b.tracked_meet_run width left right few room).keys.transfer (by key_calls) (by key_calls)

end Lemma.Ir.Execution
