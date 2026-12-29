module
public import Proofs.Query.DecisionMeet
public import Proofs.Query.DecisionJoin
public import Proofs.Query.RequiredImage
public import Proofs.Query.WorldPayment

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable QueryRequired RequiredLoop

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {bound : Nat}
    {collect : Bool} {h : eval.heap.Heap} {x y : IdSet} {S T : Set Key}

/-- The bound uses the currently stored path ids, including the erased
    representation of finite key sets when only viability is requested. -/
theorem tracked_ids (t : Tracks collect h (.Keys x) S) :
    ∃ xs, IdSetRep x xs ∧ xs.length ≤ h.cells.val.length := by
  obtain ⟨xs,rep,paths,_⟩ := t.keys
  exact ⟨xs,rep,ids_length_le rep.2.1 paths⟩

theorem MergeHost.tracked_copy_run (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (t : Tracks collect h (.Keys x) S)
    (few : h.cells.val.length ≤ bound) (room : bound + 2 ≤ Usize.max) :
    MergeRun m live bound (IdSet.try_copy (table.IndexBuffer.Blanket host) x)
      (IdSet.try_copy QueryTable.directIds x) := by
  obtain ⟨xs,rep,len⟩ := tracked_ids t
  intro state prior active paid
  apply b.decision_copy width active paid x _ room
  rw [← List.length_map (f := fun i : Usize => i.val),rep.1]
  exact len.trans few

theorem MergeHost.tracked_union_run (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (left : Tracks collect h (.Keys x) S)
    (right : Tracks collect h (.Keys y) T)
    (few : 2 * h.cells.val.length ≤ bound) (room : bound + 2 ≤ Usize.max) :
    MergeRun m live bound
      (query.machine.KeySet.try_union (table.IndexBuffer.Blanket host) (.Keys x) (.Keys y))
      (query.machine.KeySet.try_union QueryTable.directIds (.Keys x) (.Keys y)) := by
  obtain ⟨xs,hx,cx⟩ := tracked_ids left
  obtain ⟨ys,hy,cy⟩ := tracked_ids right
  obtain ⟨empty,test,_⟩ := spec_imp_exists (idSet_is_empty_spec hx)
  cases empty
  swap
  · intro state prior active paid
    refine ⟨[],.empty,state,.inl ⟨.Keys y,?_,by simpa using active,by simpa using paid,?_⟩⟩ <;>
      simp [query.machine.KeySet.try_union,test]
  intro state prior active paid
  obtain ⟨writes,bill,next,run⟩ := b.decision_rows (other := y) width active paid hx
    0#usize false (by simp [idSetRep_length hy]; omega) room
  refine ⟨writes,bill,next,?_⟩
  rcases run with ⟨changed,dst,checked,alive,passed,ordinary⟩ | ⟨reason,dst,checked,stop⟩
  · refine .inl ⟨.Keys dst,?_,alive,passed,?_⟩ <;>
      simp [query.machine.KeySet.try_union,test,IdSet.try_insert_all,checked,ordinary,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
  · refine .inr ⟨reason,?_,stop⟩
    simp [query.machine.KeySet.try_union,test,IdSet.try_insert_all,checked,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

theorem MergeHost.tracked_meet_run (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (left : Tracks collect h (.Keys x) S)
    (right : Tracks collect h (.Keys y) T)
    (few : h.cells.val.length ≤ bound) (room : bound + 2 ≤ Usize.max) :
    MergeRun m live bound (query.machine.try_meet (table.IndexBuffer.Blanket host) x y)
      (query.machine.try_meet QueryTable.directIds x y) := by
  obtain ⟨xs,hx,cx⟩ := tracked_ids left
  obtain ⟨ys,hy,_⟩ := tracked_ids right
  intro state prior active paid
  obtain ⟨writes,bill,next,answer⟩ := b.decision_meet width active paid hx hy (cx.trans few) room
  refine ⟨writes,bill,next,?_⟩
  rcases answer with ⟨dst,call,here,pass,direct,_⟩ | stop
  · exact .inl ⟨dst,call,here,pass,direct_copy_result
      (call := query.machine.try_meet QueryTable.directIds x y ()) direct⟩
  · exact .inr stop

theorem MergeRun.ended {α : Type} {checked : MergeCall M α} {direct : MergeCall Unit α}
    (run : MergeRun m live bound checked direct)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    checked state ⦃ r => WorldEnded m live prior id (direct ()) (r.1,(),r.2) ⦄ := by
  obtain ⟨writes,bill,next,answer⟩ := run active paid
  rcases answer with ⟨dst,call,here,pass,same⟩ | ⟨reason,call,stop⟩
  · rw [call,spec_ok]
    exact .granted (bill.layout cells start) here pass same
  · rw [call,spec_ok]
    exact .stopped paid (bill.layout cells start) stop rfl

end Lemma.Ir.Execution
