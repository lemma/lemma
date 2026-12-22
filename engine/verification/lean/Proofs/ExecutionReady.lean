module
public import Proofs.ExecutionRange
public import Proofs.ExecutionRatioRange
public import Proofs.ExecutionRows
public import Proofs.Machine.InputFinish

/-! Ready thunks replace IDs in place. The prefix contains completed
thunks and the suffix still contains the original values. -/

@[expose] public section
open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution
open Lemma.eval PlanRoom Lists Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {nodes : List ir.program.Node}
    {bound : Nat}

inductive InputItemCost (bound : Nat) : List Event → Prop where
  | plain {xs} : ElementCost bound xs → InputItemCost bound xs
  | ratio {xs} : RatioListStep bound RatioCost RatioRangeCost StrictWrites xs → InputItemCost bound xs

abbrev InputListCost (bound : Nat) := InputListWrites (InputItemCost bound) (RowCost bound)

theorem input_list_layout {bits events work} (record : InputListCost bound events) (le : bound ≤ work)
    (cells : (work + 4) * 96 < 2 ^ (bits - 1))
    (items : max 65536 (work + 1) * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  induction record with
  | empty => simp [Addressable]
  | item piece =>
    cases piece with
    | plain single => exact single.layout le cells items
    | ratio part =>
      cases part with
      | scalar fits cost => exact cost.layout (by omega) cells items
      | interval fits cost => exact cost.layout (by omega) cells items
      | results count fits cost =>
        exact cost.layout (work := work) (by omega) (by omega) (by omega) (by omega)
  | ids piece => exact row_layout piece le cells items
  | append _ _ x y => exact Addressable.append x y

theorem StrictHost.ready_loop (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {values thunks doneIds : List Usize} {ids : alloc.vec.Vec Usize} {j : Usize}
    (valid : WfHeap nodes h)
    (room : h.cells.val.length + values.length + 2 ≤ Usize.max)
    (le : h.cells.val.length + values.length ≤ bound)
    (atIndex : doneIds.length = j.val) (split : ids.val = doneIds ++ values)
    (trace : ReadyRun nodes h values out thunks) :
    ∃ writes, RowCost bound writes ∧ ∃ next,
      (∃ result, paths.try_ready_items_loop host h ids state j = ok (.Ok result,out,next) ∧
        result.val = doneIds ++ thunks ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason part, paths.try_ready_items_loop host h ids state j = ok (.Err reason,part,next) ∧
        HeapExtends h part ∧ WfHeap nodes part ∧ GrowthStop m (prior ++ writes) reason := by
  induction trace generalizing state prior doneIds ids j with
  | finish =>
    have done : j ≥ ids.len := by
      have eq : ids.val.length = j.val := by simp [split,atIndex]
      simp [alloc.vec.Vec.len]; scalar_tac
    refine ⟨[],.empty,state,.inl ⟨ids,?_,split,by simpa using here,by simpa using paid⟩⟩
    unfold paths.try_ready_items_loop
    rw [loop.eq_1]
    simp [paths.try_ready_items_loop.body,done]
  | @next h mid out v vs i thunks step grow _ ih =>
    have len : ids.val.length = j.val + (vs.length + 1) := by simp [split,atIndex]
    have lt : j.val < ids.val.length := by omega
    have more : ¬ j ≥ ids.len := by simp [alloc.vec.Vec.len]; scalar_tac
    have atValue : ids.val[j.val]? = some v := by simp [split,← atIndex]
    simp only [List.length_cons] at room le
    unfold paths.try_ready_items_loop
    rw [loop.eq_1]
    dsimp only
    rw [paths.try_ready_items_loop.body]
    simp only [more,ite_false,vec_index_ok atValue,bind_ok,heap.Heap.try_ready]
    obtain ⟨_,cost,t,⟨call,active,granted⟩ | ⟨reason,call,stop⟩⟩ :=
      b.collect.single (d := .Ready v) (bound := bound) (length := 0)
        width here paid trivial (by omega) (by omega) step
    all_goals have charge : RowCost bound _ := .piece (Nat.zero_le _) (by decide) cost
    case inr =>
      refine ⟨_,charge,t,.inr ⟨reason,h,?_,heapExtends_refl _,valid,stop⟩⟩
      simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    obtain ⟨⟨original,back⟩,get,_,update⟩ := spec_imp_exists
      (alloc.vec.Vec.index_mut_usize_spec ids j lt)
    obtain ⟨k,inc,advance⟩ := spec_imp_exists (UScalar.add_spec (x := j) (y := 1#usize) (by scalar_tac))
    have stored : (back i).val = (doneIds ++ [i]) ++ vs := by
      simp [update,alloc.vec.Vec.set_val_eq,split,← atIndex,List.set_append_right]
    have few := grow.2.2.1
    obtain ⟨_,cost',u,finish⟩ :=
      ih (j := k) active granted grow.2.1 (by omega) (by omega) (by simp [atIndex,advance]) stored
    refine ⟨_,.append charge cost',u,?_⟩
    rw [← List.append_assoc]
    simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,alloc.vec.Vec.index_mut_slice_index,get,inc]
    rcases finish with ⟨vec,call,len',alive,pass⟩ | ⟨why,part,call,ext,wf,stop⟩
    · exact .inl ⟨vec,call,by simpa using len',alive,pass⟩
    · exact .inr ⟨why,part,call,heapExtends_trans grow.1 ext,wf,stop⟩

/-- Once every item has a value, both list readers reuse the buffer
of IDs for thunks and then intern the list. A failed list insertion
retains every previously constructed thunk. -/
theorem StrictHost.ready_items (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {vs thunks : alloc.vec.Vec Usize} {last : heap.Heap} {id : Usize}
    (valid : WfHeap nodes h) (room : h.cells.val.length + vs.val.length + 2 ≤ Usize.max)
    (le : h.cells.val.length + vs.val.length ≤ bound)
    (trace : ReadyRun nodes h vs.val last thunks.val)
    (growth : Grew nodes h last vs.val.length)
    (length : thunks.val.length = vs.val.length) (make : cells.value_list last thunks = ok (id,out)) :
    ∃ writes, RowCost bound writes ∧ ∃ next,
      (∃ mid, paths.try_ready_items host h vs state = ok (.Ok thunks,last,mid) ∧
        last.try_list host thunks.deref mid = ok (.Ok id,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason part,
        (paths.try_ready_items host h vs state = ok (.Err reason,part,next) ∨
          ∃ mid, paths.try_ready_items host h vs state = ok (.Ok thunks,last,mid) ∧
            last.try_list host thunks.deref mid = ok (.Err reason,part,next)) ∧
        HeapExtends h part ∧ WfHeap nodes part ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨_,cost,mid,⟨result,call,eq,active,granted⟩ | ⟨reason,part,call,ext,wf,stop⟩⟩ :=
    b.ready_loop (values := vs.val) (doneIds := []) (ids := vs) (j := 0#usize)
      width here paid valid room le rfl rfl trace
  case inr => exact ⟨_,cost,mid,.inr ⟨reason,part,.inl call,ext,wf,stop⟩⟩
  have same : result = thunks := by apply alloc.vec.Vec.ext; simpa using eq
  subst result
  have few := growth.2.2.1
  unfold cells.value_list at make
  obtain ⟨_,final,t,endRun⟩ :=
    b.collect.complete (bound := bound) (length := vs.val.length) width active granted
      (by omega) (by omega) growth.2.1.inv.few.1 (by simp [deref_val,length]) (list_payload thunks.deref) make
  refine ⟨_,cost.append (.piece (by omega) (by decide) final),t,?_⟩
  rw [← List.append_assoc]
  rcases endRun with ⟨written,alive,pass⟩ | ⟨reason,denied,stop⟩
  · exact .inl ⟨mid,call,written,alive,pass⟩
  · exact .inr ⟨reason,last,.inr ⟨mid,call,denied⟩,growth.1,growth.2.1,stop⟩

end Lemma.Ir.Execution
