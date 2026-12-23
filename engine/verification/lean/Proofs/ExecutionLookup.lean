module
public import Proofs.ExecutionStated
public import Proofs.ExecutionOrder
public import Proofs.Steps.StepLookup

/-! A checked lookup reads the table and key IDs without cloning their values.
Only the comparisons can request storage before the result is known. A miss
stores the original key, excluding the table operand. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec Lemma.Link.Merge

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

private theorem probe_writes {bound count stride writes}
    (bill : SortWrites 0 stride writes) : StrictWrites bound count writes := by
  induction bill with
  | empty => exact .store (n := 0) (size := 0) (Nat.zero_le _) (by decide) .empty
  | positions few =>
    rw [Nat.eq_zero_of_le_zero few]
    exact .store (n := 0) (size := 0) (Nat.zero_le _) (by decide) .empty
  | compare cost => exact .comparison cost
  | append _ _ a b => exact a.append b

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {c : Ctx} {f : Usize} {Φ : Frame} {vs : Slice Usize} {xs : List Value}
    {answer : outcome.Outcome}

theorem StrictHost.lookup (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (frame : FrameRep ctx.program.exprs.nodes.val h f.val Φ)
    (room : h.cells.val.length + 4 ≤ Usize.max) (small : CellsSmall h)
    (values : ValuesRep ctx.program.exprs.nodes.val h vs xs)
    (distinct : ∀ rows rest, xs = .keyed rows :: rest → Distinct rows)
    (last : ∀ rows rest, xs = .keyed rows :: rest → RowsKeyParts rows)
    (ordinary : keyed.lookup_out ctx h f vs = ok (some answer,out)) :
    ∃ writes, StrictWrites h.cells.val.length vs.val.length writes ∧ ∃ next,
      (keyed.try_lookup_out host ctx h f vs state = ok (.Ok answer,out,next) ∧
        Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, keyed.try_lookup_out host ctx h f vs state =
        ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  have valid := wf.2.2.1
  obtain ⟨choice,rep,probe⟩ := kd_probe_exists h c Φ vs xs valid small values distinct last
  obtain ⟨alt,reference,same⟩ := SortHost.result
    (probe (SortHost.begin_call (prior := []) (s := ()) trivial))
  subst alt
  simp only [SortHost.direct] at reference
  simp only [keyed.lookup_out,reference,uncurry,bind_ok] at ordinary
  let runner : SortHost M := ⟨CopyTrace.checked m live, b.stride.val,
    plan.premises.TableBuffer.Blanket U32 host,plan.premises.TableBuffer.Blanket Usize host,
    CopyTrace.checked_fresh b.magnitudes.fresh width,CopyTrace.checked_fresh b.collect.fresh width⟩
  obtain ⟨⟨res,s⟩,call,post⟩ := spec_imp_exists
    (probe (SortHost.begin_call (c := runner) (prior := prior) (s := state) ⟨here,paid⟩))
  change keyed.probe (plan.premises.TableBuffer.Blanket U32 host) h vs state = _ at call
  simp only [keyed.try_lookup_out,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases res with
  | Err reason =>
    obtain ⟨writes,bill,bytes,bad⟩ := post
    refine ⟨_,probe_writes bill,s,.inr ⟨reason,h,?_,heapExtends_refl _,valid,?_⟩⟩
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rcases bad with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  | Ok selected =>
  obtain ⟨⟨writes,bill,active,pass⟩,eq⟩ := post
  subst selected
  have cost : StrictWrites h.cells.val.length vs.val.length writes := probe_writes bill
  simp only [bind_ok]
  cases choice with
  | Undefined => cases ok_injective ordinary
  | Instance i =>
    obtain ⟨⟨id,dst⟩,made,done⟩ := (bind_eq_ok ..).mp ordinary
    cases ok_injective done
    obtain ⟨_,charge,next,ret⟩ := b.collect.single (length := 0) (d := .Inst i)
      width active pass trivial (by omega) le_rfl made
    refine ⟨_,cost.append (.operands (.cell (Nat.zero_le _) charge)),next,?_⟩
    rw [← List.append_assoc]
    rcases ret with ⟨run,_,paid'⟩ | ⟨reason,run,stop⟩
    · exact .inl ⟨by simp [heap.Heap.try_inst,run,uncurry],paid'⟩
    · exact .inr ⟨reason,h,by simp [heap.Heap.try_inst,run,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],heapExtends_refl _,valid,stop⟩
  | Miss =>
    obtain ⟨len,_⟩ := rep
    have length := values.length_eq
    simp only [List.length_map] at length
    obtain ⟨keys,slice,tail⟩ := spec_imp_exists (kd_slice_tail_spec vs (by omega))
    obtain ⟨ids',copy,contents⟩ := spec_imp_exists (kd_copy_ids_spec keys)
    have read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Usize)
        vs {start := 1#usize, «end» := vs.len} = ok keys := slice
    simp only [read,copy,bind_ok] at ordinary ⊢
    obtain ⟨⟨o,dst⟩,raised,done⟩ := (bind_eq_ok ..).mp ordinary
    cases ok_injective done
    have rel : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val h) (ids ids') (xs.drop 1) := by
      rw [ids,contents,tail]
      simpa [List.map_drop] using kd_forall₂_drop values 1
    have few : ids'.val.length ≤ vs.val.length := by simp [contents,tail]
    obtain ⟨_,charge,next,attempt⟩ := b.raise_single width active pass env wf frame room
      (.noMatch rel few) raised
    have same : ids'.deref = keys := by apply Slice.ext; rw [deref_val,contents]
    rw [same] at attempt
    refine ⟨_,cost.append charge,next,?_⟩
    rw [← List.append_assoc]
    exact attempt.imp_left fun ret => ⟨ret.1,ret.2.2⟩

end Lemma.Ir.Execution
