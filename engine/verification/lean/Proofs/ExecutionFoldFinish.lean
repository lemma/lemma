module
public import Proofs.ExecutionFoldRead

/-! Publication of a fold result or of the first rejected step.
A denial while reporting a failure preserves an already interned
accumulator and every earlier cell. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom F1 Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {nodes : List ir.program.Node}
    {ctx : context.Ctx} {f : Usize} {op : ir.syntax.Op} {vs : Slice Usize} {c : Ctx} {Φ : Frame}
    {made : Option primitives.Operand} {i acc id : Usize} {answer : outcome.Outcome}

def savedOperand (b : lists.FoldBuffer M) (h : heap.Heap) (acc : Usize)
    (made : Option primitives.Operand) (state : M) :
    Result (core.result.Result Usize storage.Stop × M × heap.Heap) :=
  match made with
  | none => ok (.Ok acc,state,h)
  | some a => b.publish state h a

theorem StrictHost.saved (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (room : h.cells.val.length + 2 ≤ Usize.max)
    (kind : FoldOperator op) (stage : FoldState nodes h op acc vs made i) :
    ∃ writes, ArithmeticValue h.cells.val.length writes ∧ ∃ next id out,
      savedOperand directFold h acc made () = ok (.Ok id,(),out) ∧ Grew nodes h out 1 ∧
      ((savedOperand (lists.FoldBuffer.Blanket host) h acc made state = ok (.Ok id,next,out) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, savedOperand (lists.FoldBuffer.Blanket host) h acc made state = ok (.Err reason,next,h) ∧
        GrowthStop m (prior ++ writes) reason) := by
  cases made with
  | none =>
    exact ⟨[],.inl .empty,state,acc,h,rfl,(Grew.refl valid).mono (by decide),
      .inl ⟨rfl,by simpa,by simpa⟩⟩
  | some a =>
    obtain ⟨good,keys,numeric⟩ := stage.published kind
    obtain ⟨⟨value,dst⟩,store,grow,_⟩ := spec_imp_exists (value_of_operand_spec valid room good.1 keys)
    obtain ⟨_,cost,t,call⟩ := b.operand_value width here paid valid room good keys numeric store
    refine ⟨_,cost,t,value,dst,?_,grow,?_⟩
    · simp [savedOperand,plan.occurrences.Direct.Insts.Lemma_irEvalListsFoldBuffer.publish,
        store,uncurry]
    rcases call with ⟨run,alive,pass⟩ | ⟨reason,denied,stop⟩
    · exact .inl ⟨by simp [savedOperand,lists.FoldBuffer.Blanket.publish,run,uncurry],alive,pass⟩
    · exact .inr ⟨reason,by simp [savedOperand,lists.FoldBuffer.Blanket.publish,denied,uncurry],stop⟩

abbrev FoldReply (M : Type) := core.result.Result (Option outcome.Outcome) storage.Stop × heap.Heap × M

def finishFold (b : lists.FoldBuffer M) (ctx : context.Ctx) (h : heap.Heap) (f : Usize)
    (op : ir.syntax.Op) (acc : Usize) (made : Option primitives.Operand)
    (failed : Bool) (state : M) : Result (FoldReply M) := do
  let (r,t,dst) ← savedOperand b h acc made state
  match r with
  | .Err reason => ok (.Err reason,dst,t)
  | .Ok k =>
    if failed then
      let (v,u,last) ← b.reject t ctx dst f (.WithinExactLimit op)
      match v with
      | .Err reason => ok (.Err reason,last,u)
      | .Ok o => ok (.Ok (some o),last,u)
    else ok (.Ok (some (.Val k)),dst,t)

theorem StrictHost.finish_fold (b : StrictHost host m live) {failed : Bool}
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (frame : FrameRep ctx.program.exprs.nodes.val h f.val Φ) (room : h.cells.val.length + 5 ≤ Usize.max)
    (kind : FoldOperator op) (stage : FoldState ctx.program.exprs.nodes.val h op acc vs made i)
    (ordinary : finishFold directFold ctx h f op acc made failed () = ok (.Ok (some answer),out,())) :
    ∃ writes, FoldExit h.cells.val.length writes ∧ ∃ next,
      (finishFold (lists.FoldBuffer.Blanket host) ctx h f op acc made failed state =
        ok (.Ok (some answer),out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, finishFold (lists.FoldBuffer.Blanket host) ctx h f op acc made failed state =
        ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨_,bill,t,id,dst,save,grow,ret⟩ := b.saved width here paid wf.2.2.1 (by omega) kind stage
  rcases ret with ⟨stored,alive,pass⟩ | ⟨reason,denied,stop⟩
  case inr =>
    exact ⟨_,.result bill,t,.inr ⟨reason,h,by simp [finishFold,denied,uncurry],
      heapExtends_refl _,wf.2.2.1,stop⟩⟩
  simp only [finishFold,save,uncurry,bind_ok] at ordinary
  simp only [finishFold,stored,uncurry,bind_ok]
  cases failed with
  | false =>
    cases ok_injective ordinary
    exact ⟨_,.result bill,t,.inl ⟨rfl,alive,pass⟩⟩
  | true =>
    simp only [ite_true,plan.occurrences.Direct.Insts.Lemma_irEvalListsFoldBuffer.reject,
      Std.bind_assoc,uncurry,bind_ok] at ordinary
    obtain ⟨⟨o,fin⟩,raise,eq⟩ := (bind_eq_ok ..).mp ordinary
    cases ok_injective eq
    have size := grow.2.2.1
    obtain ⟨_,charge,next,attempt⟩ := b.raise_single width alive pass
      (Lemma.Machine.ctxRep_mono grow.1 wf env) (Lemma.Machine.wfCtx_mono grow.1 grow.2.1 wf)
      (heapExtends_frame grow.1 frame) (by omega) (.exactLimit op) raise
    refine ⟨_,.failure size bill charge,next,?_⟩
    rw [← List.append_assoc]
    rcases attempt with ⟨call,grant⟩ | ⟨reason,partialHeap,fail,ext,valid,stop⟩
    · exact .inl ⟨by simp [lists.FoldBuffer.Blanket.reject,call,uncurry],grant⟩
    · exact .inr ⟨reason,partialHeap,by simp [lists.FoldBuffer.Blanket.reject,fail,uncurry],
        heapExtends_trans grow.1 ext,valid,stop⟩

end Lemma.Ir.Execution
