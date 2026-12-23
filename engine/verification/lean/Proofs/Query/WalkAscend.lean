module
public import Proofs.Query.WalkLoopChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure WorldStorage
open plan.occurrences.Direct.Insts QuerySearch Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride pair way : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Link.PathsSpec


open Lemma.Link.Lists Lemma.Ir.QuerySimGiven

set_option maxHeartbeats 1400000 in
theorem WalkHost.ascend (b : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    {width : Usize} (slots : SlotsAt eval.query.world.Walk host m live width)
    (size : width.val ≤ 96) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {C : Caps} {ctx : eval.context.Ctx}
    (hS : Setup c c.ann) (hrep : c.Fits)
    (hnl : ¬ LeafW (c.widening c.ann) π) {K : Key} (hT : ∀ n, RowsTyped c (K.take n))
    (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps)
    (fit : WorldEnsure.Fit heap 8) (hw : Held C ctx W heap)
    (space : held W heap + K.length * (rowChildren C + 10) < bound)
    (budget : ReadBudget W ps R bound) (here : live state prior) (paid : Passed m prior)
    {path : Usize} (hp : PathRep heap path.val K)
    {wps : List Usize} (h0 : 0#usize ∈ wps)
    (HW : WalksRep nodes heap ps W.ways (c.widening c.ann) W.walk_index W.walks.val wps) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ (k : Usize) (steps : alloc.vec.Vec (Usize × Usize × eval.heap.Seg)),
        paths.ascend_to_known (paths.PathBuffer.Blanket host) heap W.walk_index 0#usize path state =
          ok (.Ok (k,steps),next) ∧
        paths.ascend_to_known Lemma_irEvalPathsPathBuffer heap W.walk_index 0#usize path () =
          ok (.Ok (k,steps),()) ∧
      eval.query.world.try_walk_loop0
      (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
      (eval.steps.ApplicationBuffer.Blanket host)
      (eval.cells.FrameBuffer.Blanket host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host) (paths.PathBuffer.Blanket host)
      W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request
        W.kind W.table W.finished W.waiting W.prev W.changed W.later W.made W.asked W.wanted W.runs
        W.gives W.stack W.paths W.named W.met W.ways W.walk_index W.walks W.globals W.global_sets heap next k steps steps.len ⦃ z => ReadEnded m live (prior ++ writes)
        (eval.query.world.try_walk_loop0
      Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) Lemma_irEvalPathsPathBuffer
      W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request
        W.kind W.table W.finished W.waiting W.prev W.changed W.later W.made W.asked W.wanted W.runs
        W.gives W.stack W.paths W.named W.met W.ways W.walk_index W.walks W.globals W.global_sets heap () k steps steps.len) z ⦄) ∨
      ∃ reason, paths.ascend_to_known (paths.PathBuffer.Blanket host) heap W.walk_index 0#usize path state =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨⟨decision,next⟩,call,result⟩ := spec_imp_exists (ascend_spec
    (cachePaths b.runtime prior bound) (state := state)
    ⟨[],.empty,by simpa using here,by simpa using paid⟩ A.known.wf
    (· ∈ wps) (fun p i => wps[i.val]? = some p) (ix_get HW.1) h0 path K hp
    (by unfold held at space; omega))
  cases decision with
  | Err reason =>
    obtain ⟨xs,bill,stop⟩ := result
    exact ⟨_,bill.layout le_rfl cells,next,.inr ⟨reason,call,stop⟩⟩
  | Ok ks =>
  obtain ⟨k,steps⟩ := ks
  obtain ⟨⟨xs,bill,active,pass⟩,direct,hway,hnot,p0,hp0,hpr,-⟩ := result
  dsimp only at hway hnot hp0 hpr
  have hkl : k.val < W.walks.val.length := by
    rw [HW.2.1]; exact (List.getElem?_eq_some_iff.mp hp0).1
  have hk := List.getElem?_eq_getElem hkl
  obtain ⟨Q,hQ,hwk⟩ := HW.2.2.1 _ _ _ hp0 hk
  obtain rfl := Lists.pathFun hQ _ hpr
  refine ⟨_,bill.layout le_rfl cells,next,.inl ⟨k,steps,call,direct,?_⟩⟩
  exact b.walk_loop layout slots size cells hS hrep hnl hT steps.val.length W heap ps k
    steps.len wps (by simp) A fit hway le_rfl HW.1
    (fun m st _ hm => hnot st (List.mem_of_getElem? hm)) ⟨p0,_,hp0,hk,hpr,hwk⟩
    hw (lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ hway.1) _) space)
    budget active pass

end Lemma.Ir.Execution
