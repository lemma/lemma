module
public import Proofs.Machine.BytesFoldCopies

/-! A fault materializes the accumulator before it builds a requirement. The three stores are prefixes of the heap returned by that very fold. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.steps_lists Lemma.eval.steps Lemma.eval.lists

namespace Lemma.Machine.GlobalBytes

open Lemma.eval.outcomes

def Written (h : eval.heap.Heap) (acc : Usize) (made : Option primitives.Operand) (id : Usize)
    (heap : eval.heap.Heap) : Prop :=
  match made with
  | none => id = acc ∧ heap = h
  | some x => OperandWrite h x id heap

def FoldExitAt (ctx : eval.context.Ctx) (h : eval.heap.Heap) (f : Usize) (op : ir.syntax.Op)
    (acc : Usize) (vs : Slice Usize) (o : eval.outcome.Outcome) (hv : eval.heap.Heap)
    (made : Option primitives.Operand) (i : Usize) :=
  Lists.foldBody ctx h f op acc vs (made,i) = ok (.done (some o,hv)) ∧
    ((vs.val.length ≤ i.val ∧ ∃ id, Written h acc made id hv ∧ o = .Val id) ∨
      ∃ cause id heap v pair req h1, i.val < vs.val.length ∧
        Written h acc made id heap ∧ vs.index_usize i = ok v ∧
        eval.copies.two_ids id v = ok pair ∧ pair.val = [id,v] ∧ GraphRoom pair.val.length idBytes ∧
        (match made with
        | none => applied_to h op pair.deref = ok (.Fault cause)
        | some x => fold_step h op x v = ok (.Fault cause)) ∧
        CausePath heap op pair.deref cause req h1 ∧ RaisePath ctx h1 f req o hv)

def FoldExit (ctx : eval.context.Ctx) (h : eval.heap.Heap) (f : Usize) (op : ir.syntax.Op)
    (acc : Usize) (vs : Slice Usize) (o : eval.outcome.Outcome) (hv : eval.heap.Heap) :=
  ∃ made i, (∀ m : primitives.Operand, made = some m → m.dimension.val.length ≤ Ir.largest) ∧
    FoldVisit h op acc vs (made,i) ∧ FoldExitAt ctx h f op acc vs o hv made i

theorem foldExitAt {ctx h f op acc vs o hv nodes made i} (wf : WfHeap nodes h) (post : WfHeap nodes hv)
    (bytes : HeapBytes hv) (call : Lists.foldBody ctx h f op acc vs (made,i) = ok (.done (some o,hv))) :
    HeapExtends h hv ∧ FoldExitAt ctx h f op acc vs o hv made i := by
  have original := call
  have cap : hv.cells.val.length ≤ 2^56 := by
    have := bytes.1
    unfold VecFits cellBytes isizeMax at this
    omega
  have endRoom := Replay.wf_room post
  dsimp only [Lists.foldBody,fold_out_loop.body] at call
  split at call
  · have lt : i.val < vs.val.length := by scalar_tac
    obtain ⟨ap,run,call⟩ := (bind_eq_ok ..).mp call
    cases ap with
    | Undefined => cases Result.ok_injective call
    | Done => obtain ⟨j,-,call⟩ := (bind_eq_ok ..).mp call; cases Result.ok_injective call
    | Fault cause =>
      obtain ⟨⟨heap,id⟩,write,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨v,read,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨pair,make,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨req,h1⟩,create,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨out,h2⟩,raise,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      have before := Replay.runs_cause_requirement (nodes := nodes) op pair.deref cause (fun _ => True) heap _ create
      have after := Replay.runs_raise (nodes := nodes) ctx f req (fun _ => True) h1 _ raise
      have len : h1.cells.val.length ≤ hv.cells.val.length := after.2.1
      have le : heap.cells.val.length ≤ h1.cells.val.length := before.2.1
      have material : Replay.LightInv heap ∧ HeapExtends h heap ∧
          (StoreBytes heap → Written h acc made id heap) := by
        cases made with
        | none =>
          cases Result.ok_injective write
          exact ⟨Replay.lightInv_of_wf wf,heapExtends_refl _,fun _ => ⟨rfl,rfl⟩⟩
        | some x =>
          obtain ⟨⟨a,h3⟩,put,write⟩ := (bind_eq_ok ..).mp write
          cases Result.ok_injective write
          have written := Replay.runs_value_of_operand (nodes := nodes) x (fun _ => True) h _ put
          obtain ⟨light,ext,-⟩ := written.2.2 (Replay.lightInv_of_wf wf) (by change heap.cells.val.length < _; omega)
          exact ⟨light,ext,fun room => operandWrite (Replay.lightInv_of_wf wf) (by omega) room put⟩
      obtain ⟨light,ext,paid⟩ := material
      obtain ⟨light1,ext1,-⟩ := before.2.2 light (by change h1.cells.val.length < _; omega)
      have ext2 := (after.2.2 light1 endRoom).2.1
      have rest := heapExtends_trans ext1 ext2
      have two := spec_at (Lists.lb_two_ids id v) make
      refine ⟨heapExtends_trans ext rest,original,.inr ⟨cause,id,heap,v,pair,req,h1,lt,
        paid (storePrefix rest bytes),read,make,two,rawRoom (by simp [two]) (by decide),?_,
        causePath light (len.trans_lt endRoom) (storePrefix ext2 bytes) (by simp [two]) create,
        raisePathExt ext2 post (len.trans cap) light1 bytes endRoom (causeSpace create) raise⟩⟩
      cases made with
      | none =>
        cases Result.ok_injective write
        simpa only [read,make,bind_ok] using run
      | some x => simpa only [read,bind_ok] using run
  · have ge : vs.val.length ≤ i.val := by scalar_tac
    cases made with
    | none =>
      cases Result.ok_injective call
      exact ⟨heapExtends_refl _,original,.inl ⟨ge,acc,⟨rfl,rfl⟩,rfl⟩⟩
    | some x =>
      obtain ⟨⟨id,heap⟩,put,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      have written := Replay.runs_value_of_operand (nodes := nodes) x (fun _ => True) h _ put
      exact ⟨(written.2.2 (Replay.lightInv_of_wf wf) endRoom).2.1,original,
        .inl ⟨ge,id,operandWrite (Replay.lightInv_of_wf wf) endRoom (storePrefix (heapExtends_refl _) bytes) put,rfl⟩⟩

private theorem terminal {S T : Type} {body : S → Result (ControlFlow S T)}
    {u v : S → ControlFlow S T → Prop} {s t} (a : History body u s t)
    (b : History body v s t) :
    ∃ z, body z = ok (.done t) ∧ u z (.done t) ∧ v z (.done t) := by
  induction a with
  | stop call work =>
    cases b with
    | stop _ last => exact ⟨_, call, work, last⟩
    | more other => cases Result.ok_injective (call.symm.trans other)
  | more call _ _ ih =>
    cases b with
    | stop other => cases Result.ok_injective (call.symm.trans other)
    | more other _ tail =>
      cases Result.ok_injective (call.symm.trans other)
      exact ih tail

theorem foldExit {ctx h f op acc vs o hv nodes} (wf : WfHeap nodes h) (post : WfHeap nodes hv)
    (bytes : HeapBytes hv) (path : FoldCopies ctx h f op acc vs o hv)
    (trace : Lists.FoldTrace ctx h f op acc vs none 0#usize (some o,hv)) :
    HeapExtends h hv ∧ FoldExit ctx h f op acc vs o hv := by
  obtain ⟨⟨made,i⟩,call,⟨fit,_⟩,visit⟩ := terminal trace path
  obtain ⟨ext, exit⟩ := foldExitAt wf post bytes call
  exact ⟨ext, made, i, fit, visit, exit⟩

def ZeroPath (h : eval.heap.Heap) (ty : ir.syntax.Elem) (id : Usize) (heap : eval.heap.Heap) :=
  zero_of h ty = ok (some id,heap) ∧ ∃ q d, math.rationals.zero = ok q ∧
    eval.heap.number_draft q = ok d ∧ match ty with
    | .Number => DraftCall h (.Num d) id heap
    | .Measure .Ratio => DraftCall h (.Amount d .Ratio) id heap
    | .Measure (.Dimension dim) => DraftCall h (.Amount d (.Dimension dim.deref)) id heap
    | _ => False

theorem zeroPath {h ty id heap} (room : StoreBytes heap) (call : zero_of h ty = ok (some id,heap)) :
    ZeroPath h ty id heap := by
  refine ⟨call,?_⟩
  cases ty <;> try cases Result.ok_injective call
  case' Measure m => cases m
  all_goals
    obtain ⟨q,zero,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨d,draft,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨v,h1⟩,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨q,d,zero,draft,draftCall put room⟩

end Lemma.Machine.GlobalBytes
