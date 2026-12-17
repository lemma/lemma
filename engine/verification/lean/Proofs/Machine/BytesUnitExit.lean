module
public import Proofs.Machine.BytesUnitProduct
public import Proofs.Machine.BytesExactAmount

/-! The two callers of sizes_of. The unit borrows its dimension. A supplied
amount with exponents copies it before interning the numeric draft. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.units

namespace Lemma.Machine.GlobalBytes

theorem narrowLength {ctx fs d} (path : NarrowPath ctx fs d) : d.deref.val.length ≤ 2^32 := by
  obtain ⟨v,-,made,-,copy⟩ := path
  simpa [copy.2.1,Ir.nameLimit] using made.2.1

theorem sizeLight {ctx h names os ps h1 nodes} (wf : WfHeap nodes h)
    (build : size_places ctx h names os = ok (ps,h1)) (room : h1.cells.val.length < Usize.max) :
    Replay.LightInv h1 :=
  ((Replay.runs_size_places (nodes := nodes) ctx names os (fun _ => True) h _ build).2.2
    (Replay.lightInv_of_wf wf) room).1

theorem productRaise {ctx} {h : eval.heap.Heap} {f op o hv nodes}
    (pre : h.cells.val.length < Usize.max → Replay.LightInv h)
    (post : WfHeap nodes hv) (limit : hv.cells.val.length ≤ 2^56) (bytes : HeapBytes hv)
    (call : eval.outcomes.raise ctx h f (.WithinExactLimit op) = ok (o,hv)) :
    HeapExtends h hv ∧ RaisePath ctx h f (.WithinExactLimit op) o hv := by
  have work := Replay.runs_raise (nodes := nodes) ctx f (.WithinExactLimit op) (fun _ => True) h _ call
  have le : h.cells.val.length ≤ hv.cells.val.length := work.2.1
  have room := Replay.wf_room post
  have light := pre (le.trans_lt room)
  have ext : HeapExtends h hv := (work.2.2 light room).2.1
  exact ⟨ext,raisePathExt ext post (le.trans limit) light bytes room (by intro t eq; cases eq) call⟩

def UnitEnd (ctx : eval.context.Ctx) (h : eval.heap.Heap) (f : Usize)
    (d : Factors) (product : Product) (o : eval.outcome.Outcome) (hv : eval.heap.Heap) :=
    match product with
    | .Fails op => RaisePath ctx h f (.WithinExactLimit op) o hv
    | .Done q => ∃ nd i, eval.heap.number_draft q = ok nd ∧
        DraftCall h (.Amount nd (.Dimension d)) i hv ∧ o = eval.outcome.Outcome.Val i

def UnitOutPath (ctx : eval.context.Ctx) (h : eval.heap.Heap) (f : Usize)
    (exps : Slice I64) (d : Factors) (vs : Slice Usize) (o : eval.outcome.Outcome) (hv : eval.heap.Heap) :=
  unit_out ctx h f exps d vs = ok (some o,hv) ∧
  (ExactAmountPath ctx h f exps d vs none o hv ∨ ∃ sizes product,
    SizesPath h vs exps.len sizes ∧ UnitProductPath sizes.deref exps product ∧
    UnitEnd ctx h f d product o hv)

theorem unitOutPath {ctx} {h : eval.heap.Heap} {f exps d vs o hv nodes}
    (pre : h.cells.val.length < Usize.max → Replay.LightInv h)
    (post : WfHeap nodes hv) (limit : hv.cells.val.length ≤ 2^56) (bytes : HeapBytes hv)
    (width : (d : Factors).val.length ≤ 2^32)
    (size : (vs : Slice Usize).val.length ≤ 2^30)
    (call : unit_out ctx h f exps d vs = ok (some o,hv)) : UnitOutPath ctx h f exps d vs o hv := by
  refine ⟨call,?_⟩
  unfold unit_out at call
  obtain ⟨opt,read,call⟩ := (bind_eq_ok ..).mp call
  obtain _ | sizes := opt
  · exact Or.inl (exactAmountPath pre post limit bytes width size read call)
  right
  obtain ⟨one,start,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨product,run,call⟩ := (bind_eq_ok ..).mp call
  suffices endWork : HeapExtends h hv ∧ UnitEnd ctx h f d product o hv by
    have path := sizesPath endWork.1 post size read
    exact ⟨sizes,product,path,unitProductPath (by simpa using path.2.2.1) start run,endWork.2⟩
  cases product with
  | Done q =>
    obtain ⟨nd,make,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨i,h1⟩,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    have room := Replay.wf_room post
    have light := pre ((Replay.intern_ok_len put).trans_lt room)
    exact ⟨(Replay.intern_ok_light light put room).1,nd,i,make,
      draftCall put (storePrefix (heapExtends_refl _) bytes),rfl⟩
  | Fails op =>
    obtain ⟨⟨result,h1⟩,raise,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact productRaise pre post limit bytes raise

def SuppliedOutPath (ctx : eval.context.Ctx) (h : eval.heap.Heap) (f : Usize)
    (n : math.rationals.Rational) (exps : Slice I64) (d : Factors) (vs : Slice Usize)
    (o : eval.outcome.Outcome) (hv : eval.heap.Heap) :=
  supplied_out ctx h f n exps d vs = ok (some o,hv) ∧
  (ExactAmountPath ctx h f exps d vs (some n) o hv ∨ ∃ sizes product,
    SizesPath h vs exps.len sizes ∧ SuppliedProductPath n sizes.deref exps product ∧
    match product with
    | .Fails op => RaisePath ctx h f (.WithinExactLimit op) o hv
    | .Done q => ∃ b m nd md i, core.slice.Slice.is_empty exps = ok b ∧
        (if b then m = ir.syntax.Meas.Ratio else ∃ v, m = ir.syntax.Meas.Dimension v ∧
          eval.copies.copy_dimension d = ok v ∧ v.val = d.val ∧
          CountedPushPath (copyBody d) d.val.length dimBytes (alloc.vec.Vec.new _) v) ∧
        eval.heap.number_draft q = ok nd ∧ eval.heap.meas_draft m = ok md ∧
        DraftCall h (.Amount nd md) i hv ∧ o = .Val i)

theorem suppliedOutPath {ctx} {h : eval.heap.Heap} {f n exps d vs o hv nodes}
    (pre : h.cells.val.length < Usize.max → Replay.LightInv h)
    (post : WfHeap nodes hv) (limit : hv.cells.val.length ≤ 2^56) (bytes : HeapBytes hv)
    (valid : Rational.Valid n) (width : (d : Factors).val.length ≤ 2^32)
    (size : (vs : Slice Usize).val.length ≤ 2^30)
    (call : supplied_out ctx h f n exps d vs = ok (some o,hv)) :
    SuppliedOutPath ctx h f n exps d vs o hv := by
  have work := Replay.runs_supplied_out (nodes := nodes) ctx f n exps d vs (fun _ => True) h _ call
  have le : h.cells.val.length ≤ hv.cells.val.length := work.2.1
  have room := Replay.wf_room post
  have ext : HeapExtends h hv := (work.2.2 (pre (le.trans_lt room)) room).2.1
  refine ⟨call,?_⟩
  unfold supplied_out at call
  obtain ⟨opt,read,call⟩ := (bind_eq_ok ..).mp call
  obtain _ | sizes := opt
  · exact Or.inl (exactAmountPath pre post limit bytes width size read call)
  right
  obtain ⟨product,run,call⟩ := (bind_eq_ok ..).mp call
  have path := sizesPath ext post size read
  refine ⟨sizes,product,path,suppliedProductPath valid (by simpa using path.2.2.1) run,?_⟩
  cases product with
  | Done q =>
    obtain ⟨b,empty,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨m,meas,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨nd,num,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨md,draft,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨i,h1⟩,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    refine ⟨b,m,nd,md,i,empty,?_,num,draft,draftCall put (storePrefix (heapExtends_refl _) bytes),rfl⟩
    split at meas
    · rename_i yes
      rw [ite_eq_left yes]
      exact (Result.ok_injective meas).symm
    rename_i no
    rw [ite_eq_right no]
    obtain ⟨v,copy,meas⟩ := (bind_eq_ok ..).mp meas
    have same := spec_at (Lists.copy_dimension_spec d) copy
    exact ⟨v,(Result.ok_injective meas).symm,copy,same,
      copyPath width (by decide) copy⟩
  | Fails op =>
    obtain ⟨⟨result,h1⟩,raise,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact (productRaise pre post limit bytes raise).2

end Lemma.Machine.GlobalBytes
