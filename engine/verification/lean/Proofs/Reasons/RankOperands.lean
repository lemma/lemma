module
public import Proofs.Reasons.TypingHistory

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.DiscoveryWriter

open plan.reports

abbrev RankPairs := alloc.vec.Vec (Usize × Usize)

variable {M : Type} {storage : eval.storage.Storage M} {machine : Machine}
    {active : M → List Event → Prop} {bytes : Nat} {state : M} {prior : List Event}

/-- One reservation covers the new operand and all inherited pairs. The
empty copy has no allocation event and leaves the host untouched. -/
theorem checked_rank_ops (source target : RankPairs) (head : Option (Usize × Usize))
    (copied : plan.ranking.copy_ops (alloc.vec.Vec.new _) source.deref head = ok target)
    (contents : target.val = head.toList ++ source.val)
    (physical : 0 < target.val.length → ∃ stride : Usize, stride.val = bytes ∧
        FreshHost (Usize × Usize) storage machine active stride)
    (here : active state prior) (passed : Passed machine prior)
    (width : machine.bits = Usize.numBits) :
    let seen := prior ++ freshEvents target.val.length (bytes)
    let run := ReportBuffer.Blanket.rank_ops storage state source.deref head
    ∃ next, (run = ok (.Ok target,next) ∧ active next seen ∧ Passed machine seen) ∨
      ∃ reason, run = ok (.Err reason,next) ∧ WriteStop machine seen reason := by
  have length : source.deref.len.val = source.val.length := by simp [alloc.vec.Vec.deref]
  have count : target.len.val = target.val.length := by simp
  by_cases positive : 0 < target.val.length
  · obtain ⟨stride,hstride,host⟩ := physical positive
    obtain ⟨⟨result,next,cells⟩,call,same,post⟩ := spec_imp_exists
      (fresh_reserve_checked host target.len here passed width)
    change cells = alloc.vec.Vec.new (Usize × Usize) at same
    subst cells
    have run : ReportBuffer.Blanket.rank_ops storage state source.deref head =
        ok ((match result with | .Ok _ => .Ok target | .Err reason => .Err reason),next) := by
      cases head with
      | none =>
        have len : source.deref.len = target.len := UScalar.eq_of_val_eq (by simp [contents,length])
        have ne : source.val ≠ [] := by apply List.ne_nil_of_length_pos; simpa [contents] using positive
        cases result <;>
          simp [ReportBuffer.Blanket.rank_ops,core.slice.Slice.is_empty,ne,len,call,uncurry,copied,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
      | some pair =>
        have inc : source.deref.len.checked_add 1#usize = some target.len := by
          have add := Usize.checked_add_bv_spec source.deref.len 1#usize
          have n : target.len.val = source.val.length + 1 := by simp [contents]
          cases eq : source.deref.len.checked_add 1#usize <;> rw [eq] at add
          · change Usize.max < source.deref.len.val + 1 at add
            have := target.property
            omega
          · exact congrArg some (UScalar.eq_of_val_eq (by rw [add.2.1,n,length]; rfl))
        cases result <;>
          simp only [ReportBuffer.Blanket.rank_ops,core.option.Option.is_some,Option.isSome_some,ite_true,
            eval.storage.reserve_index,eval.storage.reserve_index_for,inc,lift,bind_ok,
            ← eval.storage.reserve.eq_def,call,uncurry,copied,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] ; simp
    refine ⟨next,?_⟩
    cases result with
    | Ok =>
      obtain ⟨alive,success,_⟩ := post
      exact .inl ⟨run,by simpa only [count,hstride] using alive,by simpa only [count,hstride] using success⟩
    | Err reason =>
      obtain ⟨kind,fail⟩ := post
      refine .inr ⟨reason,run,target.val.length * stride.val,?_⟩
      rcases kind with rfl | rfl
      · exact .inl ⟨rfl,by simpa [stopAt,hstride] using fail []⟩
      · exact .inr ⟨rfl,by simpa [stopAt,hstride] using fail []⟩
  · cases head with
    | some pair => simp [contents] at positive
    | none =>
      have empty : source.val = [] := by simpa [contents] using positive
      refine ⟨state,.inl ⟨?_,by simpa [contents,empty,freshEvents] using here,
        by simpa [contents,empty,freshEvents] using passed⟩⟩
      simp [ReportBuffer.Blanket.rank_ops,core.slice.Slice.is_empty,empty,copied]

end Lemma.Link.SC.DiscoveryWriter
