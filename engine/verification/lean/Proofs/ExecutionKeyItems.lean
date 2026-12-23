module
public import Proofs.ExecutionKeyScan
public import Proofs.Steps.Replay

/-! Checked writes of the flattened row outcomes. Only a table row interns
an instance. Each row, even a repeated instance, contributes its own key
outcomes to the flattened vector. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.Link.Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {bound rows parts : Nat}

private theorem write_keys (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (os suffix : alloc.vec.Vec outcome.Outcome) (value : outcome.Outcome)
    (room : os.val.length + 1 + suffix.val.length ≤ rows * (parts + 1))
    (max : os.val.length + 1 + suffix.val.length ≤ Usize.max) (bound : Nat) :
    ∃ writes, KeyScanCost bound rows parts writes ∧ ∃ next,
      let call := plan.typing.Slot.Blanket.store host state os value
      let extra := fun dst s => units.append_operands outcome.Outcome.Insts.CoreMarkerCopy
        (plan.typing.Slot.Blanket outcome.Outcome host) s dst (alloc.vec.Vec.deref suffix)
      (∃ dst s last, call = ok (.Ok (),s,dst) ∧ os.push value = ok dst ∧
        extra dst s = ok (.Ok last,next) ∧
        units.append_operands outcome.Outcome.Insts.CoreMarkerCopy directKeyValues ()
          dst (alloc.vec.Vec.deref suffix) = ok (.Ok last,()) ∧
        last.val.length = os.val.length + 1 + suffix.val.length ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, (call = ok (.Err reason,next,os) ∨ ∃ dst s, call = ok (.Ok (),s,dst) ∧
        extra dst s = ok (.Err reason,next)) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨g,s,⟨dst,save,put,alive,pass⟩ | ⟨reason,failed,stop⟩⟩ :=
    SlotsAt.write b.outcomes (v := os) width here paid value (by omega)
  case inr =>
    exact ⟨_,.values (.push (g := g) b.valueSize (by omega : os.val.length < rows * (parts + 1))),
      s,.inr ⟨reason,.inl failed,stop⟩⟩
  have first : KeyScanCost bound rows parts (g.push b.value.val os.val.length) :=
    .values (.push b.valueSize (by omega))
  obtain ⟨_,eq,vals⟩ := spec_imp_exists (alloc.vec.Vec.push_spec os value (by omega))
  cases ok_injective (eq.symm.trans put)
  have size := congrArg List.length vals
  simp only [List.length_append,List.length_singleton] at size
  obtain ⟨_,added,last,rfl,data⟩ := spec_imp_exists
    (direct_append outcome.Outcome.Insts.CoreMarkerCopy dst suffix (by omega))
  have len : last.val.length = os.val.length + 1 + suffix.val.length := by
    rw [data,List.length_append,size]
  obtain ⟨more,cost,next,attempt⟩ := SlotsAt.extend_row b.outcomes b.valueSize width alive pass
    outcome.Outcome.Insts.CoreMarkerCopy data (len.le.trans room) bound
  refine ⟨_,.append first (.values cost),next,?_⟩
  rw [← List.append_assoc]
  rcases attempt with ⟨done,alive',pass'⟩ | ⟨reason,fail,stop⟩
  · exact .inl ⟨dst,s,last,save,put,done,added,len,alive',pass'⟩
  · exact .inr ⟨reason,.inr ⟨dst,s,save,fail⟩,stop⟩

private theorem shorter {j k n : Nat} (lt : j < n) (next : k = j + 1) : n - k < n - j := by omega

private theorem key_values {state : M} {prior : List Event} {h : heap.Heap} (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {base : heap.Heap} {items : Slice steps_lists.Item}
    {iss : List (List Outcome)} {j : Usize} {os dst : alloc.vec.Vec outcome.Outcome}
    (wf : WfHeap nodes h) (ext : HeapExtends base h)
    (rel : List.Forall₂ (ItemRep nodes base) items.val iss)
    (len : os.val.length = (iss.take j.val).flatten.length)
    (total : iss.flatten.length ≤ rows * (parts + 1))
    (max : iss.flatten.length ≤ Usize.max)
    (small : h.cells.val.length + (items.val.length - j.val) ≤ bound)
    (room : bound + 1 ≤ Usize.max)
    (ordinary : steps_lists.item_outcomes_loop directApps directKeyValues h items () os j =
      ok (.Ok dst,out,())) :
    ∃ writes, KeyScanCost bound rows parts writes ∧ ∃ next,
      let call := steps_lists.item_outcomes_loop (steps.ApplicationBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Outcome host) h items state os j
      (call = ok (.Ok dst,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧
        HeapExtends base partialHeap ∧ WfHeap nodes partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  unfold steps_lists.item_outcomes_loop at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  dsimp only at ordinary ⊢
  simp only [steps_lists.item_outcomes_loop.body] at ordinary ⊢
  by_cases more : j < items.len
  case neg =>
    simp [more] at ordinary
    exact ⟨[],.empty,state,.inl ⟨by simp [more,ordinary],by simpa using here,by simpa using paid⟩⟩
  have size := Slice.len_val items
  have lt : j.val < items.val.length := by scalar_tac
  have fetch := typ_slice_index items j _ (List.getElem?_eq_getElem lt)
  obtain ⟨j',inc,step⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
  have hj : j'.val = j.val + 1 := by simpa using step
  obtain ⟨osj,entry,rep⟩ := s1_forall₂_getElem rel lt
  have take : iss.take j'.val = iss.take j.val ++ [osj] := by
    rw [hj,List.take_add_one,entry]; rfl
  have cap := (flatten_take_succ_len iss j.val osj entry).trans max
  have limit := (flatten_take_succ_len iss j.val osj entry).trans total
  simp only [more,ite_true,fetch,bind_ok] at ordinary ⊢
  generalize items.val[j.val] = it at rep ordinary ⊢
  cases it with
  | NoValue o =>
    obtain ⟨_,_,rfl⟩ := rep
    simp only [List.length_append,List.length_singleton] at limit cap
    obtain ⟨g,s,⟨dst',save,put,alive,pass⟩ | ⟨reason,failed,stop⟩⟩ :=
      SlotsAt.write b.outcomes (v := os) width here paid o (by omega)
    case inr =>
      refine ⟨_,.values (.push (g := g) b.valueSize (by omega : os.val.length < rows * (parts+1))),
        s,.inr ⟨reason,h,?_,ext,wf,stop⟩⟩
      simp [failed,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    simp only [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,put,save,inc,bind_ok,
      uncurry,core.result.Result.Insts.CoreOpsTry.branch] at ordinary ⊢
    obtain ⟨rest,cost,next,run⟩ := key_values b width alive pass wf ext rel
      (by simp [take,Replay.vec_push_ok_val put,len]) total max (by omega) room ordinary
    refine ⟨_,.append (.values (.push (g := g) b.valueSize
      (by omega : os.val.length < rows * (parts+1)))) cost,next,?_⟩
    rw [← List.append_assoc]
    exact run
  | Listed x outs =>
    obtain ⟨_,_,_,suffix,rfl⟩ := rep
    simp only [List.length_append,List.length_cons] at limit cap
    have len' := suffix.length_eq
    obtain ⟨events,charge,s1,attempt⟩ :=
      write_keys b width here paid os outs (.Val x) (by omega) (by omega) (rows := rows) (parts := parts) bound
    rcases attempt with ⟨dst',s,last,save,put,store,add,length,alive,pass⟩ |
      ⟨reason,denial,stop⟩
    case inr =>
      refine ⟨_,charge,s1,.inr ⟨reason,h,?_,ext,wf,stop⟩⟩
      rcases denial with err | ⟨dst',s,save,err⟩
      · simp [err,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · simp [save,err,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    simp only [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,put,save,store,add,inc,
      bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at ordinary ⊢
    obtain ⟨rest,cost,next,run⟩ := key_values b width alive pass wf ext rel
      (by simp [take,length,len,len']; omega) total max (by omega) room ordinary
    refine ⟨_,.append charge cost,next,?_⟩
    rw [← List.append_assoc]
    exact run
  | Row i outs =>
    obtain ⟨I,_,inst,suffix,rfl⟩ := rep
    obtain ⟨⟨x,h1⟩,create,grew,_⟩ := spec_imp_exists
      (value_inst_spec h i I wf (by omega) (heapExtends_instance ext inst))
    have ext1 := heapExtends_trans ext grew.1
    have wf1 : WfHeap nodes h1 := grew.2.1
    have le : h1.cells.val.length ≤ h.cells.val.length + 1 := grew.2.2.1
    simp only [plan.occurrences.Direct.Insts.Lemma_irEvalStepsApplicationBuffer.value,
      create,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
    obtain ⟨first,cost1,start,⟨call,here1,paid1⟩ | ⟨reason,failed,stop⟩⟩ :=
      b.collect.single (length := 0) (d := .Inst i) (bound := bound)
        width here paid trivial (by omega) (by omega) create
    case inr =>
      refine ⟨_,.row cost1,start,.inr ⟨reason,h,?_,ext,wf,stop⟩⟩
      simp [steps.ApplicationBuffer.Blanket.value,heap.Heap.try_inst,failed,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    simp only [steps.ApplicationBuffer.Blanket.value,heap.Heap.try_inst,call,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch] at ordinary ⊢
    simp only [List.length_append,List.length_cons] at limit cap
    have len' := suffix.length_eq
    obtain ⟨events,charge,s1,attempt⟩ :=
      write_keys b width here1 paid1 os outs (.Val x) (by omega) (by omega) (rows := rows) (parts := parts) bound
    rcases attempt with ⟨dst',s,last,save,put,store,add,length,alive,pass⟩ |
      ⟨reason,denial,stop⟩
    case inr =>
      refine ⟨_,.append (.row cost1) charge,s1,.inr ⟨reason,h1,?_,ext1,wf1,by rwa [← List.append_assoc]⟩⟩
      rcases denial with err | ⟨dst',s,save,err⟩
      · simp [err,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · simp [save,err,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    simp only [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,put,save,store,add,inc,
      bind_ok,uncurry] at ordinary ⊢
    obtain ⟨rest,cost,next,run⟩ := key_values b width alive pass wf1 ext1 rel
      (by simp [take,length,len,len']; omega) total max (by omega) room ordinary
    refine ⟨_,.append (.append (.row cost1) charge) cost,next,?_⟩
    rw [← List.append_assoc,← List.append_assoc]
    exact run
termination_by items.val.length - j.val
decreasing_by all_goals exact shorter lt hj

theorem StrictHost.key_items (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {items : Slice steps_lists.Item}
    {iss : List (List Outcome)} {dst : alloc.vec.Vec outcome.Outcome}
    (wf : WfHeap nodes h) (rel : List.Forall₂ (ItemRep nodes h) items.val iss)
    (total : iss.flatten.length ≤ rows * (parts + 1))
    (max : iss.flatten.length ≤ Usize.max)
    (small : h.cells.val.length + items.val.length ≤ bound)
    (room : bound + 1 ≤ Usize.max)
    (ordinary : steps_lists.item_outcomes directApps directKeyValues h items () =
      ok (.Ok dst,out,())) :
    ∃ writes, KeyScanCost bound rows parts writes ∧ ∃ next,
      let call := steps_lists.item_outcomes (steps.ApplicationBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Outcome host) h items state
      (call = ok (.Ok dst,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, call = ok (.Err reason,partialHeap,next) ∧
        HeapExtends h partialHeap ∧ WfHeap nodes partialHeap ∧ GrowthStop m (prior ++ writes) reason :=
  key_values b width here paid wf (heapExtends_refl _) rel
    (by simp [alloc.vec.Vec.new]) total max (by simpa using small) room ordinary

end Lemma.Ir.Execution
