module
public import Proofs.Machine.BytesUnitSizes
public import Proofs.Machine.BytesPrimitive

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.units

namespace Lemma.Machine.GlobalBytes

def ScaleWrite (h : eval.heap.Heap) (x : primitives.Operand) (i : Usize) (hv : eval.heap.Heap) :=
  store_scale h x = ok (i,hv) ∧
  match x.sc with
  | .Num q => ∃ nd, eval.heap.number_draft q = ok nd ∧
      DraftCall h (.Amount nd (.Dimension x.dimension.deref)) i hv
  | _ => OperandWrite h x i hv

theorem scaleWrite {h x i hv nodes} (inv : Replay.LightInv h)
    (post : WfHeap nodes hv) (bytes : HeapBytes hv)
    (call : store_scale h x = ok (i,hv)) : ScaleWrite h x i hv := by
  refine ⟨call,?_⟩
  unfold store_scale at call
  cases eq : x.sc <;> rw [eq] at call
  case Num =>
    obtain ⟨nd,make,put⟩ := (bind_eq_ok ..).mp call
    exact ⟨nd,make,draftCall put (storePrefix (heapExtends_refl _) bytes)⟩
  all_goals exact operandWrite inv (Replay.wf_room post) (storePrefix (heapExtends_refl _) bytes) call

def ScaleEnd (ctx : eval.context.Ctx) (h : eval.heap.Heap) (f : Usize)
    (d : Factors) (vs : Slice Usize) (result : Scale) (o : eval.outcome.Outcome) (hv : eval.heap.Heap) :=
  match result with
  | .Value x => ∃ v i, eval.copies.copy_dimension d = ok v ∧ v.val = d.val ∧
      CountedPushPath (copyBody d) d.val.length dimBytes (alloc.vec.Vec.new _) v ∧
      ScaleWrite h { x with dimension := v } i hv ∧ o = eval.outcome.Outcome.Val i
  | .Failed op cause => ∃ req u, CausePath h op vs cause req u ∧ RaisePath ctx u f req o hv

def ExactAmountPath (ctx : eval.context.Ctx) (h : eval.heap.Heap) (f : Usize)
    (exps : Slice I64) (d : Factors) (vs : Slice Usize) (n : Option math.rationals.Rational)
    (o : eval.outcome.Outcome) (hv : eval.heap.Heap) :=
  sizes_of h vs exps.len = ok none ∧ (∃ w, SizesScan h vs exps.len w false) ∧
  exact_amount ctx h f exps d vs n = ok (some o,hv) ∧ vs.val.length = exps.val.length ∧
  ∃ result, scale_product h vs exps n = ok result ∧ ScaleEnd ctx h f d vs result o hv

theorem exactAmountPath {ctx} {h : eval.heap.Heap} {f exps d vs n o hv nodes}
    (pre : h.cells.val.length < Usize.max → Replay.LightInv h)
    (post : WfHeap nodes hv) (limit : hv.cells.val.length ≤ 2^56) (bytes : HeapBytes hv)
    (width : (d : Factors).val.length ≤ 2^32) (size : (vs : Slice Usize).val.length ≤ 2^30)
    (read : sizes_of h vs (exps : Slice I64).len = ok none)
    (call : exact_amount ctx h f exps d vs n = ok (some o,hv)) :
    ExactAmountPath ctx h f exps d vs n o hv := by
  have original := call
  simp only [exact_amount] at call
  split at call
  · cases Result.ok_injective call
  rename_i len
  have run := Replay.runs_exact_loop (nodes := nodes) ctx f exps d vs n (fun _ => True) 0#usize h _ call
  have room := Replay.wf_room post
  have inv := pre (run.2.1.trans_lt room)
  have ext := (run.2.2 inv room).2.1
  refine ⟨read,?_,original,by simpa using len,?_⟩
  · unfold sizes_of at read
    obtain ⟨⟨w,good⟩,scan,read⟩ := (bind_eq_ok ..).mp read
    cases good <;> cases Result.ok_injective read
    exact ⟨w,sizesScan ext post size scan⟩
  have last : ∃ i, exact_amount_loop.body ctx.program ctx.annotations ctx.tables ctx.request
      h f exps d vs n i = ok (.done (some o,hv)) := by
    refine QueryCanon.loop_ok_inv (fun _ => True)
      (fun z => ∃ i, exact_amount_loop.body ctx.program ctx.annotations ctx.tables ctx.request
        h f exps d vs n i = ok (.done z)) ?_ trivial call
    rintro j _ (_ | y) body
    · trivial
    · exact ⟨j,body⟩
  obtain ⟨i,body⟩ := last
  simp only [exact_amount_loop.body] at body
  split at body
  case isFalse => cases Result.ok_injective body
  obtain ⟨_,_,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨_,_,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨b,_,body⟩ := (bind_eq_ok ..).mp body
  split at body
  case isFalse =>
    obtain ⟨_,_,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
  obtain ⟨result,scale,body⟩ := (bind_eq_ok ..).mp body
  refine ⟨result,scale,?_⟩
  cases result with
  | Value x =>
    obtain ⟨v,copy,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨id,u⟩,put,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have same := spec_at (Lists.copy_dimension_spec d) copy
    exact ⟨v,id,copy,same,copyPath width (by decide) copy,
      scaleWrite inv post bytes put,rfl⟩
  | Failed op c =>
    obtain ⟨⟨req,u⟩,make,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨out,hv'⟩,raised,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have before := Replay.runs_cause_requirement (nodes := nodes) op vs c (fun _ => True) h _ make
    have after := Replay.runs_raise (nodes := nodes) ctx f req (fun _ => True) u _ raised
    have le : u.cells.val.length ≤ hv.cells.val.length := after.2.1
    have light := (before.2.2 inv (le.trans_lt room)).1
    have endExt := (after.2.2 light room).2.1
    exact ⟨req,u,causePath inv (le.trans_lt room) (storePrefix endExt bytes) size make,
      raisePathExt endExt post (le.trans limit) light bytes room (causeSpace make) raised⟩

end Lemma.Machine.GlobalBytes
