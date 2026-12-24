module
public import Proofs.ExecutionItems
public import Proofs.Machine.Stops

/-! The two lengths come from the outcomes read in this run. They
bound the single temporary buffer even when both operands are the same
table. A refused write preserves all IDs from before the append. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {header stride cell word : Usize}
    {h out : heap.Heap} {nodes : List ir.program.Node}
    {vs : Slice Usize} {values : List Value} {answer : outcome.Outcome} {limit : Nat}

theorem Collector.append_out
    (c : Collector Usize host m live heap.Heap.ids cell word header stride 8)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (room : HeapStepRoom h) (small : CellsSmall h)
    (sizes : ∀ v ∈ values, (Outcome.val v).listLen ≤ limit)
    (rep : ValuesRep nodes h vs values)
    (ordinary : lists.append_out h vs = ok (some answer,out)) :
    ∃ n, n ≤ limit + limit ∧ ∃ writes, Collection (h.cells.val.length + 2 * n) n 8 writes ∧ ∃ next,
      (lists.try_append_out (cells.RowBuffer.Blanket host) (steps.ListBuffer.Blanket host)
        h vs state = ok (.Ok (some answer),out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, lists.try_append_out (cells.RowBuffer.Blanket host)
        (steps.ListBuffer.Blanket host) h vs state = ok (.Err reason,partialHeap,next) ∧
        HeapExtends h partialHeap ∧ WfHeap nodes partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  unfold lists.append_out lists.try_append_out at ordinary
  unfold lists.try_append_out
  by_cases two : vs.len = 2#usize
  case neg => simp [two,uncurry] at ordinary
  obtain ⟨a,b,x,y,pair,rfl,hx,hy⟩ :=
    valuesRep_two rep (by simpa using (slice_len_eq vs 2#usize).mp two)
  have pickA := typ_slice_index vs 0#usize a (by simp [pair])
  have pickB := typ_slice_index vs 1#usize b (by simp [pair])
  obtain ⟨m1,one,hm⟩ := spec_imp_exists (list_len_spec h a x hx)
  obtain ⟨n1,twoLen,hn⟩ := spec_imp_exists (list_len_spec h b y hy)
  have size : (vs.len != 2#usize) = false := by simp [two]
  simp only [size,Bool.false_eq_true,ite_false,pickA,pickB,bind_ok,one,twoLen] at ordinary ⊢
  cases m1 with
  | none => simp [uncurry] at ordinary
  | some l =>
  cases n1 with
  | none => simp [uncurry] at ordinary
  | some r =>
  cases first : x.asList? with
  | none => rw [first] at hm; exact hm.elim
  | some tx =>
  cases second : y.asList? with
  | none => rw [second] at hn; exact hn.elim
  | some ty =>
  rw [first] at hm
  rw [second] at hn
  change l.val = tx.length at hm
  change r.val = ty.length at hn
  have cap := ListRoom.of_stepRoom room small
  have sx := cap.asList_len hx first
  have sy := cap.asList_len hy second
  have slack := room.slack
  have few : tx.length + ty.length ≤ limit + limit := by
    have left := sizes x (by simp)
    have right := sizes y (by simp)
    rw [Lemma.Machine.listLen_val,first] at left
    rw [Lemma.Machine.listLen_val,second] at right
    exact Nat.add_le_add left right
  let bound := h.cells.val.length + 2 * (tx.length + ty.length)
  have space : bound + 2 < Usize.max := by dsimp [bound]; omega
  obtain ⟨capacity,add,len⟩ := limb_capacity l r (by omega)
  rw [hm,hn] at len
  refine ⟨_,few,?_⟩
  obtain ⟨start,⟨beginList,alive,paid'⟩ | ⟨reason,beginList,bytes,denied⟩⟩ :=
    CopyTrace.checked_fresh c.fresh width ⟨here,paid⟩ capacity
  all_goals change plan.premises.TableBuffer.Blanket.fresh Usize host state capacity = _ at beginList
  all_goals simp only [add,lift,bind_ok,beginList,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  case inr =>
    refine ⟨_,.start c.itemSize,start,.inr ⟨reason,h,?_,heapExtends_refl _,valid,?_⟩⟩
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rw [len] at denied
      rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  rw [len] at alive paid'
  obtain ⟨_,left,h1,part,rfl,g1,p1⟩ := spec_imp_exists
    (append_items_spec h l a x tx [] (by omega) (by simp; omega) hx first hm
      valid (alloc.vec.Vec.new _) .nil)
  rw [List.nil_append] at p1
  obtain ⟨_,cl,s1,⟨lrun,ll,lp⟩ | ⟨reason,partialHeap,lrun,ext,wf,stop⟩⟩ :=
    c.items (length := tx.length + ty.length) (i := 0#usize) (items := alloc.vec.Vec.new _)
      width alive paid' hx first hm space (by dsimp [bound]; omega)
      ((Grew.refl valid).mono (by simp)) left
  case inr =>
    refine ⟨_,.append (.start c.itemSize) cl,s1,
      .inr ⟨reason,partialHeap,?_,ext,wf,by rwa [← List.append_assoc]⟩⟩
    simp [lists.append_items,lrun,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  have firstSize := g1.2.2.1
  have hy' := heapExtends_value g1.1 hy
  obtain ⟨_,right,h2,all,rfl,g2,p2⟩ := spec_imp_exists
    (append_items_spec h1 r b y ty tx (by omega) (by omega) hy' second hn g1.2.1 part p1)
  obtain ⟨_,cr,s2,⟨rrun,rl,rp⟩ | ⟨reason,partialHeap,rrun,ext,wf,stop⟩⟩ :=
    c.items (length := tx.length + ty.length) (i := 0#usize) (items := part)
      width ll lp hy' second hn space (by dsimp [bound]; omega)
      ((Grew.refl g1.2.1).mono (by simp)) right
  all_goals simp only [lists.append_items,lrun,rrun,uncurry,bind_ok]
  case inr =>
    refine ⟨_,.append (.append (.start c.itemSize) cl) cr,s2,
      .inr ⟨reason,partialHeap,?_,heapExtends_trans g1.1 ext,wf,by rwa [← List.append_assoc,← List.append_assoc]⟩⟩
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  have secondSize := g2.2.2.1
  have room2 : h2.cells.val.length + 2 ≤ Usize.max := by omega
  obtain ⟨⟨id,dst⟩,make,_⟩ := spec_imp_exists (value_list_ext h2 all _ g2.2.1 room2 p2)
  unfold cells.value_list at make
  simp only [Lists.directRows] at left right
  simp only [add,lift,plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
    plan.occurrences.Direct.Insts.Lemma_irEvalStepsListBuffer.list,
    core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,left,right,make] at ordinary
  cases ok_injective ordinary
  have total : all.deref.len.val = tx.length + ty.length := by
    simpa [ids,deref_val] using p2.length_eq
  obtain ⟨_,cd,next,last⟩ := c.complete (bound := bound)
    width rl rp room2 (by dsimp [bound]; omega) g2.2.1.inv.few.1 total
    (list_payload all.deref) make
  refine ⟨_,.append (.append (.append (.start c.itemSize) cl) cr) cd,next,?_⟩
  rw [← List.append_assoc,← List.append_assoc,← List.append_assoc]
  rcases last with ⟨run,paid⟩ | ⟨reason,run,stop⟩
  · exact .inl ⟨by simp [steps.ListBuffer.Blanket.list,heap.Heap.try_list,run,uncurry],paid⟩
  · exact .inr ⟨reason,h2,by simp [steps.ListBuffer.Blanket.list,heap.Heap.try_list,run,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from],
      heapExtends_trans g1.1 g2.1,g2.2.1,stop⟩

end Lemma.Ir.Execution
