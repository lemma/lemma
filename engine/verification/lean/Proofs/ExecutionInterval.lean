module
public import Proofs.ExecutionOrder
public import Proofs.Steps.StepStrict

/-! Endpoint selection borrows the stored value. Constructing a range
or deciding membership stores one cell after the last comparison. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {nodes : List ir.program.Node}
    {vs : alloc.vec.Vec Usize} {xs : List Value} {kind : steps.StrictKind} {answer : outcome.Outcome}

theorem StrictHost.ordered_range (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {a d id : Usize} {x y : Value} {count : Nat}
    (room : h.cells.val.length + 2 ≤ Usize.max)
    (left : ValueRep nodes h a.val x) (right : ValueRep nodes h d.val y)
    (ordinary : orders.ordered_range h a d = ok (id,out)) :
    ∃ writes, StrictWrites h.cells.val.length count writes ∧ ∃ next,
      (orders.try_ordered_range host state h a d = ok (.Ok id,next,out) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, orders.try_ordered_range host state h a d = ok (.Err reason,next,h) ∧
        GrowthStop m (prior ++ writes) reason := by
  obtain ⟨ord,_,checked,_⟩ := s1_op_cmp_checked _ _ _ _ _ _ left right
  simp only [orders.ordered_range,orders.op_cmp,checked.direct,bind_ok,uncurry] at ordinary
  obtain ⟨⟨lo,hi⟩,ends,make⟩ := (bind_eq_ok ..).mp ordinary
  obtain ⟨s1,⟨call,l1,p1⟩ | ⟨reason,call,stop⟩⟩ := b.compute width here paid checked
  case inr =>
    exact ⟨_,.comparison checked.writes,s1,.inr ⟨reason,by
      simp [orders.try_ordered_range,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],stop⟩⟩
  obtain ⟨_,charge,next,ret⟩ := b.collect.single (length := 0) (d := .Range lo hi)
    width l1 p1 trivial room le_rfl make
  refine ⟨_,.append (.comparison checked.writes) (.operands (.cell (Nat.zero_le _) charge)),next,?_⟩
  rw [← List.append_assoc]
  simp only [orders.try_ordered_range,call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    ends,heap.Heap.try_range]
  rcases ret with ⟨done,alive,passed⟩ | ⟨reason,denied,stop⟩
  · exact .inl ⟨by simp [done,uncurry],alive,passed⟩
  · exact .inr ⟨reason,by simp [denied,uncurry],stop⟩

theorem StrictHost.interval (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (room : h.cells.val.length + 2 ≤ Usize.max)
    (values : List.Forall₂ (ValueRep nodes h) (ids vs) xs)
    (ordinary : S1FinishK h kind vs = ok (some answer,out)) :
    ∃ writes, StrictWrites h.cells.val.length vs.val.length writes ∧ ∃ next,
      (steps.try_interval host state h kind vs.deref = ok (.Ok answer,next,out) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, steps.try_interval host state h kind vs.deref = ok (.Err reason,next,h) ∧
        GrowthStop m (prior ++ writes) reason := by
  have reps : ValuesRep nodes h vs.deref xs := by
    rwa [ValuesRep,deref_val]
  cases kind with
  | Lower | Upper =>
    obtain ⟨o,call,eq⟩ := (bind_eq_ok ..).mp ordinary
    cases ok_injective eq
    exact ⟨[],.comparison .empty,state,.inl ⟨by simp [steps.try_interval,call],by simpa using here,by simpa using paid⟩⟩
  | Member =>
    obtain ⟨holds,_,checked,_⟩ := membership_checked reps
    have direct := checked.direct
    simp only [S1FinishK,lists.member_out,direct,uncurry,bind_ok] at ordinary
    cases holds with
    | none => simp at ordinary
    | some t =>
    obtain ⟨⟨id,dst⟩,make,eq⟩ := (bind_eq_ok ..).mp ordinary
    cases ok_injective eq
    obtain ⟨s1,⟨call,l1,p1⟩ | ⟨reason,call,stop⟩⟩ := b.compute width here paid checked
    case inr =>
      exact ⟨_,.comparison checked.writes,s1,.inr ⟨reason,by
        simp [steps.try_interval,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],stop⟩⟩
    obtain ⟨_,charge,next,ret⟩ := b.collect.single (length := 0) (d := .Bool t)
      width l1 p1 trivial room le_rfl make
    refine ⟨_,.append (.comparison checked.writes) (.operands (.cell (Nat.zero_le _) charge)),next,?_⟩
    rw [← List.append_assoc]
    simp only [steps.try_interval,call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      heap.Heap.try_bool]
    rcases ret with ⟨done,passed⟩ | ⟨reason,denied,stop⟩
    · exact .inl ⟨by simp [done,uncurry],passed⟩
    · exact .inr ⟨reason,by simp [denied,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],stop⟩
  | Range =>
    simp only [S1FinishK,lists.range_out] at ordinary
    split at ordinary
    case isFalse => simp at ordinary
    rename_i count
    have len : xs.length = 2 := by
      have n := reps.length_eq
      rw [List.length_map] at n
      rw [← n]
      simpa [Slice.len_val] using congrArg UScalar.val count
    obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp len
    obtain ⟨a,d,ids',left,right⟩ := s1_vs_two reps
    have i0 : Slice.index_usize vs.deref 0#usize = ok a := by simp [Slice.index_usize,ids']
    have i1 : Slice.index_usize vs.deref 1#usize = ok d := by simp [Slice.index_usize,ids']
    simp only [i0,i1,bind_ok] at ordinary
    obtain ⟨⟨id,dst⟩,order,eq⟩ := (bind_eq_ok ..).mp ordinary
    cases ok_injective eq
    obtain ⟨_,charge,next,result⟩ := b.ordered_range (count := vs.val.length)
      width here paid room left right order
    refine ⟨_,charge,next,?_⟩
    rcases result with ⟨call,pass⟩ | ⟨reason,call,stop⟩
    · exact .inl ⟨by simp [steps.try_interval,i0,i1,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch],pass⟩
    · exact .inr ⟨reason,by simp [steps.try_interval,i0,i1,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],stop⟩

end Lemma.Ir.Execution
