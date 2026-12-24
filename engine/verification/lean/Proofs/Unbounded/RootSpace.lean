module
public import Proofs.ExecutionRoots
public import Proofs.Simulation.Host

/-! The reservation of the root cells (`try_root_space`) with no premise on a size. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.Ir.Execution Lemma.Link.PlanRoom

namespace Lemma.Unbounded

open Lemma.eval Lemma.Bytes

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event}

/-- The doubling of the index returns for every count: the size saturates. -/
theorem root_slots_returns (slots count : Usize) (positive : 0 < slots.val) :
    ∃ size, heap.root_slots slots count = ok size := by
  have mx : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
  have run : heap.root_slots slots count ⦃ _ => True ⦄ := by
    unfold heap.root_slots
    have pos : slots > 0#usize := positive
    simp only [massert,pos,ite_true,bind_ok]
    unfold heap.root_slots_loop
    apply loop.spec_decr_nat (measure := fun s : Usize => Usize.max - s.val)
      (inv := fun s => 0 < s.val)
    · intro s hs
      unfold heap.root_slots_loop.body
      obtain ⟨half,div,_⟩ := UScalar.div_spec s (y := 2#usize) (by simp)
      rw [div,bind_ok]
      by_cases small : count > half
      · by_cases below : s < core.num.Usize.MAX
        · obtain ⟨next,call,eq⟩ := spec_imp_exists (grown_count_spec s)
          simp only [small,below,ite_true,call,bind_ok,spec_ok]
          have lt : s.val < Usize.max := by rw [← mx]; exact below
          have grown : s.val < next.val ∧ next.val ≤ Usize.max := by
            constructor
            · rw [eq]; unfold grownSlots; split <;> omega
            · scalar_tac
          exact ⟨by omega,by omega⟩
        · simp only [small,below,ite_true,ite_false,spec_ok]
      · simp only [small,ite_false,spec_ok]
    · exact positive
  obtain ⟨size,call,_⟩ := spec_imp_exists run
  exact ⟨size,call⟩

/-- The vectors that the reservation grows. -/
structure RootVectors (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop) :
    Prop where
  cells : ∃ stride, QueryVector heap.Cell host m live stride
  args : ∃ stride, QueryVector (alloc.vec.Vec heap.Arg) host m live stride
  slots : ∃ stride, QueryVector Usize host m live stride

private theorem index_ends {T : Type} {stride : Usize} (row : QueryVector T host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (cells : alloc.vec.Vec T) (index : Usize) :
    ∃ out next writes, storage.reserve_index host state cells index = ok (out,next,cells) ∧
      ((out = .Ok () ∧ index.val < Usize.max ∧ live next (prior ++ writes) ∧
          Passed m (prior ++ writes)) ∨
        ∃ reason, out = .Err reason ∧ ((reason = .Index ∧ index.val = Usize.max) ∨
          GrowthStop m (prior ++ writes) reason)) := by
  have h := Usize.checked_add_bv_spec index 1#usize
  cases add : index.checked_add 1#usize with
  | none =>
    rw [add] at h
    refine ⟨.Err .Index,state,[],?_,.inr ⟨_,rfl,.inl ⟨rfl,by scalar_tac⟩⟩⟩
    simp only [storage.reserve_index,storage.reserve_index_for,lift,add]
    exact bind_ok _ _
  | some count =>
    rw [add] at h
    have same : storage.reserve_index host state cells index =
        storage.reserve host state cells count := by
      simp only [storage.reserve_index,storage.reserve_index_for,storage.reserve,lift,add]
      exact bind_ok _ _
    rw [same]
    obtain ⟨out,next,writes,call,good | ⟨reason,eq,stop⟩⟩ :=
      Simulation.vector_reserve_ends row width here paid cells count
    · exact ⟨out,next,writes,call,.inl ⟨good.1,by scalar_tac,good.2⟩⟩
    · exact ⟨out,next,writes,call,.inr ⟨reason,eq,.inr stop⟩⟩

/-- **The reservation of the root cells returns at every size.** The heap is as before. The host
granted the space and is live, or the call stops at a request that the machine does not pass, or it
stops for the indices, and then the cells of the heap with the members have no index left. -/
theorem root_space_ends (v : RootVectors host m live) (width : m.bits = Usize.numBits)
    (here : live state prior) (paid : Passed m prior) {h : heap.Heap}
    (positive : 0 < h.index.slots.val.length) (n : Usize) :
    ∃ out next writes, h.try_root_space host n state = ok (out,h,next) ∧ match out with
      | .Ok _ => live next (prior ++ writes) ∧ Passed m (prior ++ writes)
      | .Err reason => (reason = .Index ∧ Usize.max ≤ h.cells.val.length + n.val) ∨
          GrowthStop m (prior ++ writes) reason := by
  obtain ⟨_,cells⟩ := v.cells
  obtain ⟨_,args⟩ := v.args
  obtain ⟨_,slots⟩ := v.slots
  unfold heap.Heap.try_root_space
  have add := Usize.checked_add_bv_spec h.cells.len n
  cases inc : h.cells.len.checked_add n <;> rw [inc] at add
  · refine ⟨.Err .Index,state,[],by simp only [lift,inc,bind_ok],.inl ⟨rfl,?_⟩⟩
    change Usize.max < h.cells.val.length + n.val at add
    omega
  rename_i last
  have num : last.val = h.cells.val.length + n.val := add.2.1
  simp only [lift,inc,bind_ok]
  obtain ⟨out,t,first,call,⟨rfl,small,alive,pass⟩ | ⟨reason,rfl,stop⟩⟩ :=
    index_ends cells width here paid h.cells last
  · simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨out,u,second,call,⟨rfl,_,alive,pass⟩ | ⟨reason,rfl,stop⟩⟩ :=
      index_ends args width alive pass h.args 0#usize
    · simp only [call,bind_ok]
      obtain ⟨count,incCount,_⟩ := usize_add_ok (x := last) (y := 1#usize) (by scalar_tac)
      obtain ⟨size,computed⟩ := root_slots_returns h.index.slots.len count (by
        simpa using positive)
      simp only [incCount,bind_ok]
      obtain ⟨out,w,third,call,⟨rfl,alive,pass⟩ | ⟨reason,rfl,stop⟩⟩ :=
        Simulation.vector_reserve_ends slots width alive pass h.index.slots size
      · refine ⟨.Ok (),w,first ++ second ++ third,by
          simp only [uncurry,bind_ok,computed,call],?_⟩
        simp only [← List.append_assoc]
        exact ⟨alive,pass⟩
      · refine ⟨.Err reason,w,first ++ second ++ third,by
          simp only [uncurry,bind_ok,computed,call],.inr ?_⟩
        simpa only [← List.append_assoc] using stop
    · refine ⟨.Err reason,u,first ++ second,by
        simp only [call,bind_ok,uncurry,WorldId.from_err],?_⟩
      rcases stop with ⟨_,none⟩ | stop
      · have : (0#usize : Usize).val = 0 := rfl
        scalar_tac
      · exact .inr (by simpa only [← List.append_assoc] using stop)
  · refine ⟨.Err reason,t,first,by
      simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err],?_⟩
    rcases stop with ⟨rfl,none⟩ | stop
    · exact .inl ⟨rfl,by omega⟩
    · exact .inr stop

end Lemma.Unbounded
