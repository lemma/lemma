module
public import Proofs.ExecutionArithmetic
public import Proofs.ExecutionItems
public import Proofs.ExecutionStated
public import Proofs.ExecutionOrder
public import Proofs.Steps.ListsATop
public import Proofs.Machine.Stops

/-! The count is read before reserving any result storage. The length of
the prefix bounds the temporary IDs and the cells for selected rows. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {c : Ctx} {f : Usize} {Φ : Frame} {vs : Slice Usize}
    {values : List Value} {answer : outcome.Outcome} {limit : Nat}

theorem StrictHost.top (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (frame : FrameRep ctx.program.exprs.nodes.val h f.val Φ)
    (room : HeapStepRoom h) (small : CellsSmall h)
    (sizes : ∀ v ∈ values, (Outcome.val v).listLen ≤ limit)
    (rep : ValuesRep ctx.program.exprs.nodes.val h vs values)
    (ordinary : lists.top_out ctx h f vs = ok (some answer,out)) :
    ∃ writes, StrictCost h.cells.val.length vs.val.length limit .Top writes ∧ ∃ next,
      (lists.try_top_out (lists.TopBuffer.Blanket host) ctx h f vs state =
        ok (.Ok (some answer),out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, lists.try_top_out (lists.TopBuffer.Blanket host) ctx h f vs state =
        ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  have valid := wf.2.2.1
  have slack := room.slack
  unfold lists.top_out lists.try_top_out at ordinary
  unfold lists.try_top_out
  by_cases two : vs.len = 2#usize
  case neg => simp [two,uncurry] at ordinary
  have len2 : vs.val.length = 2 := by simpa using (slice_len_eq vs 2#usize).mp two
  obtain ⟨a,k,x,y,pair,rfl,hx,hy⟩ := valuesRep_two rep len2
  have pickA := typ_slice_index vs 0#usize a (by simp [pair])
  have pickB := typ_slice_index vs 1#usize k (by simp [pair])
  have size : (vs.len != 2#usize) = false := by simp [two]
  simp only [size,Bool.false_eq_true,ite_false,pickB,bind_ok,len2] at ordinary ⊢
  cases hy with
  | @num _ xn r q cell hr hv hq =>
    obtain ⟨events,read⟩ := rational_checked h hr hv
    have load : StrictWrites h.cells.val.length 2 events := .comparison read.writes
    have compute := read.direct
    obtain ⟨start,⟨loaded,alive,pass⟩ | ⟨reason,loaded,stop⟩⟩ := b.compute width here paid read
    case inr =>
      exact ⟨_,.basic load,start,.inr ⟨reason,h,by simp [given_index_cell h k _ cell,
        loaded,uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],heapExtends_refl _,valid,stop⟩⟩
    obtain ⟨length,measure,meaning⟩ := spec_imp_exists (list_len_spec h a x hx)
    simp only [given_index_cell h k _ cell,compute,uncurry,bind_ok,pickA,measure,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
    simp only [given_index_cell h k _ cell,loaded,uncurry,bind_ok,pickA,measure,core.result.Result.Insts.CoreOpsTry.branch]
    cases length with
    | none => simp [uncurry] at ordinary
    | some len =>
    cases first : x.asList? with
    | none => rw [first] at meaning; exact meaning.elim
    | some ts =>
    rw [first] at meaning
    obtain ⟨cnt,result,count,portion,selected⟩ := prefix_length_spec r hv len ts meaning
    simp only [count,portion,bind_ok] at ordinary ⊢
    cases result with
    | none =>
      simp only [plan.occurrences.Direct.Insts.Lemma_irEvalListsTopBuffer.count_whole] at ordinary
      obtain ⟨mid,run,finish⟩ := (bind_eq_ok ..).mp ordinary
      obtain ⟨other,issue,more⟩ := (bind_eq_ok ..).mp run
      obtain ⟨⟨o,h1⟩,raise,body⟩ := (bind_eq_ok ..).mp issue
      cases ok_injective body
      simp only [uncurry,bind_ok] at more
      cases ok_injective more
      cases ok_injective finish
      have number : ValueRep ctx.program.exprs.nodes.val h k.val (.num q) := .num cell hr hv hq
      obtain ⟨_,charge,next,ret⟩ := b.raise_single width alive pass env wf frame
        (by omega) (.count number) raise
      refine ⟨_,.basic (load.append charge),next,?_⟩
      rw [← List.append_assoc]
      rcases ret with ⟨call,passed⟩ | ⟨reason,partialHeap,call,ext,wf',stop⟩
      · exact .inl ⟨by simp [lists.TopBuffer.Blanket.count_whole,call,uncurry],passed⟩
      · exact .inr ⟨reason,partialHeap,by simp [lists.TopBuffer.Blanket.count_whole,
          call,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],ext,wf',stop⟩
    | some n =>
    have within : n.val ≤ ts.length := selected.1
    have few : n.val ≤ limit + limit := by
      have left := sizes x (by simp)
      rw [Lemma.Machine.listLen_val,first] at left
      exact within.trans (left.trans (Nat.le_add_right _ _))
    let bound := h.cells.val.length + 2 * n.val
    have sx := (ListRoom.of_stepRoom room small).asList_len hx first
    have space : bound + 2 < Usize.max := by dsimp [bound]; omega
    obtain ⟨s1,⟨beginList,active,paid'⟩ | ⟨reason,beginList,bytes,denied⟩⟩ :=
      CopyTrace.checked_fresh b.collect.fresh width ⟨alive,pass⟩ n
    all_goals change plan.premises.TableBuffer.Blanket.fresh Usize host start n = _ at beginList
    all_goals simp only [beginList,uncurry,bind_ok]
    case inr =>
      refine ⟨_,.joined (.inr rfl) load few (.start b.collect.itemSize),s1,
        .inr ⟨reason,h,?_,heapExtends_refl _,valid,?_⟩⟩
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · rw [← List.append_assoc]
        rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
    obtain ⟨_,left,h1,items,rfl,g1,p1⟩ := spec_imp_exists
      (prefix_items_spec h n a x ts [] (by omega) (by simp; omega) hx first within
        valid (alloc.vec.Vec.new _) .nil)
    rw [List.nil_append] at p1
    obtain ⟨_,cl,s2,⟨lrun,ll,lp⟩ | ⟨reason,partialHeap,lrun,ext,wf',stop⟩⟩ :=
      b.collect.prefix_items (length := n.val) (i := 0#usize) (items := alloc.vec.Vec.new _)
        width active paid' hx first within space le_rfl ((Grew.refl valid).mono (by simp)) left
    all_goals simp only [lists.append_items,lrun,uncurry,bind_ok]
    case inr =>
      refine ⟨_,.joined (.inr rfl) load few (.append (.start b.collect.itemSize) cl),s2,
        .inr ⟨reason,partialHeap,?_,ext,wf',by rwa [← List.append_assoc,← List.append_assoc]⟩⟩
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    have room1 : h1.cells.val.length + 2 ≤ Usize.max := by have := g1.2.2.1; omega
    obtain ⟨⟨id,dst⟩,make,_⟩ := spec_imp_exists (value_list_ext h1 items _ g1.2.1 room1 p1)
    unfold cells.value_list at make
    simp only [Lists.directRows] at left
    simp only [plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
      plan.occurrences.Direct.Insts.Lemma_irEvalStepsListBuffer.list,
      uncurry,bind_ok,left,make] at ordinary
    cases ok_injective ordinary
    have total : items.deref.len.val = n.val := by
      simpa [ids,deref_val,Nat.min_eq_left within] using p1.length_eq
    obtain ⟨_,cd,next,last⟩ := b.collect.complete (bound := bound)
      width ll lp room1 g1.2.2.1 g1.2.1.inv.few.1 total (list_payload items.deref) make
    refine ⟨_,.joined (.inr rfl) load few (.append (.append (.start b.collect.itemSize) cl) cd),next,?_⟩
    rw [← List.append_assoc,← List.append_assoc,← List.append_assoc]
    rcases last with ⟨run,paid2⟩ | ⟨reason,run,stop⟩
    · exact .inl ⟨by simp [steps.ListBuffer.Blanket.list,heap.Heap.try_list,run,uncurry],paid2⟩
    · exact .inr ⟨reason,h1,by simp [steps.ListBuffer.Blanket.list,heap.Heap.try_list,run,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from],
        g1.1,g1.2.1,stop⟩
  | _ => rename_i cell; simp [given_index_cell h k _ cell,uncurry] at ordinary

end Lemma.Ir.Execution
