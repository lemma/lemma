module
public import Proofs.Machine.BytesBodyInput
public import Proofs.Machine.BytesFoldExit
public import Proofs.Machine.BytesListOrder

/-! Only the strict values branch enters the operator. A product drops its head before the fold, while a sum starts at the typed zero. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.steps_lists Lemma.eval.steps Lemma.eval.lists

namespace Lemma.Machine.GlobalBytes

open Lemma.Ir

def ElementOutput (ctx : eval.context.Ctx) (h : eval.heap.Heap) (p : eval.outcome.Place)
    (kind : eval.steps_lists.Kind) (ts vs : alloc.vec.Vec Usize) (o : eval.outcome.Outcome) (hv : eval.heap.Heap) : Prop :=
  match kind with
  | .Filter => ∃ kept id, keep h ts.deref vs.deref = ok kept ∧
      FilteredPositions (selectBody h ts.deref vs.deref) ts.val.length kept ∧
      DraftCall h (.List kept.deref) id hv ∧ o = .Val id
  | .Sort desc => ∃ sorted id, OrderedThunks h desc ts.deref vs.deref sorted ∧
      DraftCall h (.List sorted.deref) id hv ∧ o = .Val id
  | .Sum ty => sum_out ctx h p.frame ty vs.deref = ok (some o,hv) ∧
      ∃ z h1, ZeroPath h ty z h1 ∧ (∃ T xs, ElemRep ty T ∧ Lists.FoldSide .add T xs) ∧
        FoldCopies ctx h1 p.frame .Add z vs.deref o hv ∧
        FoldExit ctx h1 p.frame .Add z vs.deref o hv
  | .Product => product_out ctx h p.frame vs.deref = ok (some o,hv) ∧
      ((vs.val.length = 0 ∧ RaisePath ctx h p.frame .ListNotEmpty o hv) ∨
        ∃ i rest, vs.deref.index_usize 0#usize = ok i ∧ rest.val = vs.val.drop 1 ∧
          FoldCopies ctx h p.frame .Mul i rest o hv ∧ FoldExit ctx h p.frame .Mul i rest o hv)

theorem elementOutput {ctx h p kind ts vs o hv rs reads c Φ xs}
    (env : PureEnv ctx h c) (frame : FrameRep ctx.program.exprs.nodes.val h p.frame.val Φ)
    (cap : ts.val.length ≤ 2^30) (limit : h.cells.val.length ≤ visitCells)
    (values : ValuesRep ctx.program.exprs.nodes.val h vs.deref xs)
    (types : FoldTypes kind xs) (bytes : HeapBytes hv)
    (call : Lists.ewTail ctx h p kind ts vs reads = ok (.Done rs o,hv)) :
    reads = rs ∧ ElementOutput ctx h p kind ts vs o hv := by
  cases kind with
  | Filter =>
    obtain ⟨kept,get,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨id,h1⟩,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨rfl,kept,id,get,by simpa using selectedThunks (by simpa using cap) get,
      draftCall put (storePrefix (heapExtends_refl _) bytes),rfl⟩
  | «Sort» desc =>
    obtain ⟨sorted,get,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨id,h1⟩,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨rfl,sorted,id,orderedThunks (by simpa using cap) get,
      draftCall put (storePrefix (heapExtends_refl _) bytes),rfl⟩
  | Sum ty =>
    obtain ⟨⟨out,h1⟩,sum,call⟩ := (bind_eq_ok ..).mp call
    obtain _ | y := out
    · simp [uncurry] at call
    cases Result.ok_injective call
    obtain ⟨T,rep,side⟩ := types
    have hist := spec_at (Lists.lb_sum_out_history (Lists.lb_purePre env) (Lists.fold_room env)
      p.frame Φ ty T vs.deref xs side (Lists.fold_dimensions side) frame rep values) sum
    obtain ⟨z,heap,zero,wf,small,trace⟩ := hist.1 _ rfl
    have copies := foldCopies wf small trace
    obtain ⟨ext,finish⟩ := foldExit wf hist.2.1.2.1 bytes copies trace
    exact ⟨rfl,sum,z,heap,zeroPath (storePrefix ext bytes) zero,⟨T,xs,rep,side⟩,copies,finish⟩
  | Product =>
    obtain ⟨⟨out,h1⟩,prod,call⟩ := (bind_eq_ok ..).mp call
    obtain _ | y := out
    · simp [uncurry] at call
    cases Result.ok_injective call
    obtain ⟨T,side⟩ := types
    have hist := spec_at (Lists.lb_product_out_history (Lists.lb_purePre env) (Lists.fold_room env)
      p.frame Φ vs.deref xs T side (Lists.fold_dimensions side) frame values) prod
    refine ⟨rfl,prod,?_⟩
    rcases hist.1 with ⟨empty,x,eq,raise⟩ | ⟨i,rest,first,tail,trace⟩
    · cases eq
      exact .inl ⟨by simpa using empty,raisePath env.2.2.1 (limit.trans (by decide)) bytes
        (Replay.wf_room hist.2.1.2.1) (by intro t eq; cases eq) raise⟩
    have copies := foldCopies env.2.2.1 env.2.2.2.2.2.1 trace
    exact .inr ⟨i,rest,first,by simpa using tail,copies,
      (foldExit env.2.2.1 hist.2.1.2.1 bytes copies trace).2⟩

end Lemma.Machine.GlobalBytes
