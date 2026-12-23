module
public import Proofs.Query.OperandScan
public import Proofs.ExecutionUnitColumns
public import Proofs.Plan.BinderSlice

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom WorldId Lemma.eval eval.query.world

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {stride : Usize}

/-- Copies of the asked prefix and the pending suffix have independent storage. -/
theorem checked_snapshot (fresh : FreshHost outcome.Place host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (src : Slice outcome.Place) (bytes : src.val.length * stride.val < 2 ^ (m.bits - 1)) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ dst, RunBuffer.Blanket.snapshot host state src = ok (.Ok dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        alloc.slice.Slice.to_vec outcome.Place.Insts.CoreCloneClone src = ok dst) ∨
      ∃ reason, RunBuffer.Blanket.snapshot host state src = ok (.Err reason,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  obtain ⟨mid,run⟩ := fresh_column fresh width here paid (Slice.len src)
  have size : (Slice.len src).val = src.val.length := by simp
  rw [size] at run
  refine ⟨freshEvents src.val.length stride.val,?_,mid,?_⟩
  · unfold freshEvents
    split <;> simp [Addressable,bytes]
  unfold RunBuffer.Blanket.snapshot plan.types.copy_slice
  rcases run with ⟨call,active,pass⟩ | ⟨reason,call,stop⟩
  · obtain ⟨dst,copy,values⟩ := spec_imp_exists (CopyTrace.slice_loop src
      (alloc.vec.Vec.new outcome.Place) 0#usize (by simp) (by simp [alloc.vec.Vec.new]))
    obtain ⟨other,toVec,same⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec
      outcome.Place.Insts.CoreCloneClone src (fun _ _ => rfl))
    have equal : dst = other := by
      apply alloc.vec.Vec.ext
      rw [values]
      exact congrArg Slice.val same
    subst other
    refine .inl ⟨dst,?_,active,pass,toVec⟩
    simp only [call,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,copy]
  · refine .inr ⟨reason,?_,stop⟩
    simp only [call,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,from_err]

/-- A bulk append requests the combined length, independent of spare capacity. -/
theorem checked_extend_places (width : m.bits = Usize.numBits)
    (here : live state prior) (paid : Passed m prior)
    (dst : alloc.vec.Vec outcome.Place) (src : Slice outcome.Place)
    {available : Nat}
    (physical : AtCapacity available host m live stride state prior dst
      (dst.val.length + src.val.length - 1))
    (small : dst.val.length + src.val.length ≤ Usize.max)
    (bytes : (dst.val.length + src.val.length) * stride.val < 2 ^ (m.bits - 1)) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ out, RunBuffer.Blanket.extend_places host state dst src = ok (.Ok (),next,out) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        alloc.vec.Vec.extend_from_slice outcome.Place.Insts.CoreCloneClone dst src = ok out) ∨
      ∃ reason, RunBuffer.Blanket.extend_places host state dst src = ok (.Err reason,next,dst) ∧
        GrowthStop m (prior ++ writes) reason := by
  unfold RunBuffer.Blanket.extend_places
  have add := Usize.checked_add_bv_spec dst.len (Slice.len src)
  cases eq : dst.len.checked_add (Slice.len src) <;> rw [eq] at add
  · change Usize.max < dst.val.length + src.val.length at add
    omega
  rename_i n
  have num : n.val = dst.val.length + src.val.length := add.2.1
  obtain ⟨cap,capEq,layout⟩ := physical.observed
  have fits : n.val * stride.val < 2 ^ (m.bits - 1) := by rwa [num]
  obtain ⟨⟨r,next,v⟩,call,same,status⟩ := spec_imp_exists (reserve_live dst n cap layout
    (fun lt => physical.grow n (by have := lt; scalar_tac) (by rw [← capEq]; scalar_tac) fits)
    here paid width fits)
  change v = dst at same
  subst v
  refine ⟨requested n.val stride (decide (cap < n)),?_,next,?_⟩
  · unfold requested
    split <;> simp [Addressable,fits]
  simp only [lift,eq,bind_ok,call,uncurry]
  cases r with
  | Ok =>
    obtain ⟨active,pass,-⟩ := status
    obtain ⟨out,copy,-⟩ := spec_imp_exists (extend_places_spec dst src small)
    refine .inl ⟨out,?_,active,pass,copy⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,copy]
  | Err reason =>
    obtain ⟨rfl,denied⟩ := status
    refine .inr ⟨.Refused,?_,n.val * stride.val,by simpa using denied []⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_err]

end Lemma.Ir.Execution
