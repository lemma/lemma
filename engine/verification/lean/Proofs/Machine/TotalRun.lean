module
public import Proofs.Machine.TotalChecked
public import Proofs.Machine.Eval
public import Proofs.Memo.Checked
import Proofs.PlacedLaw

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Ir.Execution

variable {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine}
    {live : M → List Event → Prop} {word entry place : Usize}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    {state : M} {prior : List Event} {roots : alloc.vec.Vec eval.outcome.Place}

structure TotalResult (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (before : eval.heap.Heap) : Prop where
  extendsHeap : HeapExtends before heap
  result : ∃ es, AnswerEnv ctx heap c memo es ∧ TotalLaw c es

theorem checked_total_run (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    (access : TotalStorage host m live word entry place) (width : m.bits = Usize.numBits)
    (here : live state prior) (paid : Passed m prior)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hrepr : c.Fits)
    (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : TotalLaw c E)
    {h : eval.heap.Heap} (hext : HeapExtends heap h) (validHeap : WfHeap ctx.program.exprs.nodes.val h)
    (small : CellsSmall h) (cells : h.cells.val.length ≤ heap.cells.val.length + rootMembers c + 1)
    {ps : List Place} (order : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) roots.val ps)
    (count : ps.length ≤ rootMembers c) (cover : ∀ π, c.RootPlace π ↔ π ∈ ps)
    {memo : eval.outcome.Memo} (empty : eval.outcome.Memo.with_capacity roots.len = ok memo) :
    eval.machine.run_total (eval.machine.TotalHost.Blanket host) ctx h memo roots state ⦃ r =>
      match r.1 with
      | .Err reason => TotalStop host m state prior E (workFromCells c E heap.cells.val.length) reason
      | .Ok next => TotalLive host m live state prior E (workFromCells c E heap.cells.val.length)
          next ∧ TotalResult ctx r.2.1 c r.2.2 heap ⦄ := by
  obtain ⟨m0,hm0,entries,index,slots⟩ := spec_imp_exists Lemma.Bytes.memo_new_slots_spec
  rw [MemoSpec.memo_capacity_eq,hm0] at empty
  have same : m0 = memo := by simpa using empty
  subst memo
  have env := start_env hrep hwf hrepr hδ hset hext validHeap small entries index slots
  have all := hE.placedIn
  have db := Lemma.F1.f1_dimBounded_answer hset hE.1 all
  have nums := numsFit_answer hset hE.1 all
  have has := placesInProgram_answer hset hE.1 all
  have valid := ratesOf_valid (hdet c) hE.1
  let W := workFromCells c E heap.cells.val.length
  have work : WorkFor c E W := (machineWork_for c E).mono (Nat.le_add_right ..)
  have bound := machineWork_total c E (cells := c.requestCost + c.requestPaths + rootMembers c + 1)
    (Nat.le_refl _) count
  let model := access.model width state prior E W
  have start : model.live state := ⟨prior,.start,here,paid⟩
  refine spec_mono (run_total_spec (rustNamed hS hC) (hdet c) hE.1 all hE.cover db nums has valid
    work (instDefined_placed hset) env (roots := roots) order (fun π h => (cover π).mpr h)
    (fun π h => (cover π).mp h) (by unfold W workFromCells; omega) model state start) ?_
  rintro ⟨decision,final,table⟩ post
  cases decision with
  | Err => exact post
  | Ok =>
    refine ⟨post.1,?_⟩
    obtain ⟨es,ext,_,endEnv,_,closed,covers⟩ := post.2
    exact ⟨HeapSpec.heapExtends_trans hext ext,es,endEnv,
      totalLaw_of_cover endEnv.2.2.2.2.2.2.1 closed covers⟩

end Lemma.Machine
