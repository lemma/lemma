module
public import Proofs.ExecutionFoldZero
public import Proofs.ExecutionFoldLoop

/-! The two folds enter the same row loop. An empty product reports the
list requirement directly, without reading a first row. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap}
    {ctx : context.Ctx} {f : Usize} {vs : Slice Usize} {c : Ctx} {Φ : Frame}
    {answer : outcome.Outcome} {T : Elem} {ty : ir.syntax.Elem} {xs : List Value}

def AggregateRun (m : Machine) (live : M → List Event → Prop) (prior : List Event) (ctx : context.Ctx)
    (h out : heap.Heap) (vs : Slice Usize) (answer : outcome.Outcome)
    (call : Result (core.result.Result (Option outcome.Outcome) storage.Stop × heap.Heap × M)) : Prop :=
  ∃ writes, AggregateWrites h.cells.val.length vs.val.length writes ∧ ∃ next,
    (call = ok (.Ok (some answer),out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
    ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
      WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason

theorem StrictHost.sum_out (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h) (pre : PurePre ctx h c)
    (frame : FrameRep ctx.program.exprs.nodes.val h f.val Φ) (room : h.cells.val.length + 18 ≤ Usize.max)
    (rep : ElemRep ty T) (side : FoldSide .add T xs)
    (values : ValuesRep ctx.program.exprs.nodes.val h vs xs)
    (ordinary : lists.sum_out ctx h f ty vs = ok (some answer,out)) :
    AggregateRun m live prior ctx h out vs answer
      (lists.try_sum_out (lists.FoldBuffer.Blanket host) ctx h f ty vs state) := by
  have valid := lb_sum_out_history pre room f Φ ty T vs xs side
    (fun x _ => F1.dimensionRoom x) frame rep values
  rw [ordinary,spec_ok] at valid
  obtain ⟨z,h1,zero,wf1,_,trace⟩ := valid.1 answer rfl
  have space : h.cells.val.length + 2 ≤ Usize.max := by omega
  have grew := zero_of_spec h ty T wf.2.2.1 space rep
  rw [zero,spec_ok] at grew
  obtain ⟨_,_,⟨ext,_,size,_⟩,_⟩ := grew
  dsimp only at size ext
  obtain ⟨_,cost,t,result⟩ := b.fold_zero width here paid wf.2.2.1 space rep zero
  unfold AggregateRun lists.try_sum_out
  rcases result with ⟨saved,alive,pass⟩ | ⟨reason,halt,stop⟩
  case inr =>
    refine ⟨_,.zero cost,t,.inr ⟨reason,h,?_,heapExtends_refl _,wf.2.2.1,stop⟩⟩
    simp [halt,uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  obtain ⟨layout,_,planner⟩ := b.dimension.planner
  obtain ⟨stride,bytes,terms⟩ := planner.copies.dimensions
  have small : stride.val ≤ 16 := bytes.trans_le layout.copies.dimension
  obtain ⟨_,bill,next,call⟩ := b.fold_loop width alive pass
    (Lemma.Machine.ctxRep_mono ext wf env) (Lemma.Machine.wfCtx_mono ext wf1 wf)
    (heapExtends_frame ext frame) (by omega) terms (.inl rfl) trace
  simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero] at bill
  refine ⟨_,.sum small size cost bill,next,?_⟩
  simp only [saved,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,← List.append_assoc]
  rcases call with okCall | ⟨reason,partialHeap,fail,growth,wf',stop⟩
  · exact .inl okCall
  · exact .inr ⟨reason,partialHeap,fail,heapExtends_trans ext growth,wf',stop⟩

theorem StrictHost.product_out (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h) (pre : PurePre ctx h c)
    (frame : FrameRep ctx.program.exprs.nodes.val h f.val Φ) (room : h.cells.val.length + 18 ≤ Usize.max)
    (side : FoldSide .mul T xs) (values : ValuesRep ctx.program.exprs.nodes.val h vs xs)
    (ordinary : lists.product_out ctx h f vs = ok (some answer,out)) :
    AggregateRun m live prior ctx h out vs answer
      (lists.try_product_out (lists.FoldBuffer.Blanket host) ctx h f vs state) := by
  have valid := lb_product_out_history pre room f Φ vs xs T side
    (fun x _ => F1.dimensionRoom x) frame values
  rw [ordinary,spec_ok] at valid
  unfold AggregateRun lists.try_product_out
  obtain ⟨empty,check,eq⟩ := spec_imp_exists (core.slice.Slice.is_empty_spec vs)
  rw [check,bind_ok]
  rcases valid.1 with ⟨nil,o,ident,raise⟩ | ⟨i,s,get,shape,trace⟩
  · have yes : empty = true := by simpa [Slice.length,nil] using eq
    change some answer = some o at ident
    cases ident
    obtain ⟨_,cost,next,call⟩ := b.raise_single width here paid env wf frame (by omega) .empty raise
    refine ⟨_,.empty cost,next,?_⟩
    rcases call with ⟨saved,pass⟩ | ⟨reason,partialHeap,halt,ext,wf',stop⟩
    · exact .inl ⟨by simp [yes,lists.FoldBuffer.Blanket.reject,saved,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch],pass⟩
    · exact .inr ⟨reason,partialHeap,by simp [yes,lists.FoldBuffer.Blanket.reject,halt,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],ext,wf',stop⟩
  have pos : 0 < vs.val.length := by
    have read := get
    simp only [Slice.index_usize] at read
    split at read
    · simp at read
    · rename_i x found
      exact List.length_pos_of_mem (List.mem_of_getElem? found)
  have no : empty = false := by simpa [Slice.length,pos.ne'] using eq
  have cond : (1#usize) ≤ Slice.len vs ∧ Slice.len vs ≤ Slice.length vs := by
    have := Slice.len_val vs
    constructor <;> scalar_tac
  simp only [no,Bool.false_eq_true,↓reduceIte,get,bind_ok,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
  rw [ite_eq_left cond,bind_ok]
  have tail : Slice.from (vs.val.slice (1#usize).val (Slice.len vs).val)
      (by scalar_tac) = s := by
    apply Slice.ext
    simp [Slice.from_val,List.slice,shape]
  rw [tail]
  obtain ⟨layout,_,planner⟩ := b.dimension.planner
  obtain ⟨stride,bytes,terms⟩ := planner.copies.dimensions
  have small : stride.val ≤ 16 := bytes.trans_le layout.copies.dimension
  obtain ⟨_,bill,next,call⟩ := b.fold_loop width here paid env wf frame (by omega) terms (.inr rfl) trace
  simp only [show (0#usize).val = 0 from rfl,Nat.sub_zero,shape,List.length_drop] at bill
  exact ⟨_,.product small bill,next,call⟩

end Lemma.Ir.Execution
