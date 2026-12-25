module
public import Proofs.Query.InspectionInitial
public import Proofs.Query.RustGraphFinish
public import Proofs.Steps.GivenAmountLoopEq
public import Proofs.Plan.CheckedTable

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Inspection

open Lemma.eval PlanRoom query.inspection query.machine plan.occurrences.Direct.Insts QueryRequired
open QueryGraph QueryTable

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {ctx : eval.context.Ctx} {memo : outcome.Memo}
    {h : heap.Heap} {root flag word entry : Usize}

theorem Visits.start_scan {keys : Set Key} {ready : Nat → Scan → heap.Heap → Prop}
    (b : Visits host m live ctx memo keys ready) (merge : MergeHost host m live word entry)
    (fresh : FreshHost Bool host m live flag) (width : m.bits = Usize.numBits)
    (space : root.val + 1 ≤ Usize.max) (bytes : (root.val+1)*flag.val < 2 ^ (m.bits-1))
    (start : 16 * 8 < 2 ^ (m.bits-1))
    (initial : ∀ (v : alloc.vec.Vec Bool) ids, v.val = List.replicate (root.val+1) false →
      IdSetRep ids [] → ready (root.val+1) ⟨v.set root true,ids⟩ h)
    (active : live state prior) (paid : Passed m prior) :
    try_scan (table.IndexBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
      (steps.ApplicationBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
      ctx h memo root state ⦃ ScanComplete m live prior keys
        (try_scan Lemma_irEvalTableIndexBuffer Lemma_irEvalCellsFrameBuffer
          Lemma_irEvalStepsApplicationBuffer (Lemma_irPlanPremisesTableBuffer _)
          ctx h memo root ()) ⦄ := by
  obtain ⟨n,inc,len⟩ := ga_add_one root space
  rw [← len] at bytes
  have fit : Addressable m.bits (freshEvents n.val flag.val) := by
    by_cases zero : n.val = 0 <;> simp [Addressable,freshEvents,zero,bytes]
  obtain ⟨s,status⟩ := supply_row fresh active paid width n (by rwa [← width])
  unfold try_scan
  simp only [inc,bind_ok]
  rcases status with ⟨call,here,pass⟩ | ⟨call,denied⟩
  case inr =>
    simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact ⟨_,fit,.inr ⟨.Refused,rfl,denied⟩⟩
  obtain ⟨v,filled,blank⟩ := spec_imp_exists (unmarked_spec n)
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,filled,
    Lemma_irPlanPremisesTableBuffer.fresh]
  obtain ⟨t,decision⟩ := merge.empty_decision width here pass
  have fits := (MergeWrites.start (bound := 0) merge.wordSize).layout (by omega) start
  rcases decision with ⟨ids,created,alive,paid',plain⟩ | ⟨reason,created,denied⟩
  case inr =>
    simp only [created,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact Completed.prepend ⟨_,fits,.inr ⟨reason,rfl,denied⟩⟩ fit
  have empty := idSet_new_spec
  rw [plain,spec_ok] at empty
  rw [len] at blank
  have last : v.val[root.val]? = some false := by simp [blank]
  have ready0 := initial v ids blank empty
  rw [← len] at ready0
  simp only [created,direct_new_ids,plain,uncurry,bind_ok,
    vec_index_mut_ok last]
  refine spec_mono (b.run (n := n) ready0 alive paid') ?_
  exact fun _ result => (result.prepend fits).prepend fit

theorem Visits.start {keys : Set Key} {ready : Nat → Scan → heap.Heap → Prop}
    (b : Visits host m live ctx memo keys ready) (merge : MergeHost host m live word entry)
    (fresh : FreshHost Bool host m live flag) (width : m.bits = Usize.numBits)
    (space : root.val + 1 ≤ Usize.max) (bytes : (root.val+1)*flag.val < 2 ^ (m.bits-1))
    (start : 16 * 8 < 2 ^ (m.bits-1))
    (initial : ∀ (v : alloc.vec.Vec Bool) ids, v.val = List.replicate (root.val+1) false →
      IdSetRep ids [] → ready (root.val+1) ⟨v.set root true,ids⟩ h)
    (active : live state prior) (paid : Passed m prior) :
    try_inspection (table.IndexBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
      (steps.ApplicationBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
      ctx h memo root state ⦃ Complete m live prior keys
        (try_inspection Lemma_irEvalTableIndexBuffer Lemma_irEvalCellsFrameBuffer
          Lemma_irEvalStepsApplicationBuffer (Lemma_irPlanPremisesTableBuffer _)
          ctx h memo root ()) ⦄ := by
  unfold try_inspection
  refine spec_bind (b.start_scan merge fresh width space bytes start initial active paid) ?_
  rintro ⟨r,out,next⟩ ⟨writes,space,answer⟩
  dsimp only at answer
  rcases answer with ⟨here,pass,plain,ids,rfl,keys⟩ | ⟨reason,rfl,denied⟩
  · simp only [plain,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,spec_ok]
    exact ⟨writes,space,.inl ⟨here,pass,rfl,ids,rfl,keys⟩⟩
  · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
    exact ⟨writes,space,.inr ⟨reason,rfl,denied⟩⟩

end Lemma.Ir.Execution.Inspection
