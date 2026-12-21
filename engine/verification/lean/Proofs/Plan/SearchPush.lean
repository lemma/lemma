module
public import Specification.Ir.SearchStorage
public import Proofs.Plan.ExpressionStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open eval.stacks

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {word : Usize} {g : SearchGrowth}

/-- Popped slots are still backed. Reusing one preserves the host state
and does not ask the host to grant the original allocation again. -/
theorem search_push {s result : IdStack} {x : Usize}
    (physical : g.stack.At host m live word state prior s.items)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (active : s.top.val ≤ s.items.val.length) (small : s.top.val < Usize.max)
    (ordinary : s.push x = ok result) :
    let history := prior ++ g.pushes word.val s.items.val.length s.top.val 1
    ∃ next, (IdStack.try_push host s state x = ok (.Ok (),result,next) ∧
        live next history ∧ Passed m history) ∨
      ∃ reason, IdStack.try_push host s state x = ok (.Err reason,s,next) ∧
        GrowthStop m history reason := by
  dsimp only
  unfold IdStack.try_push SearchGrowth.pushes
  rw [Growth.stack_push _ _ _ _ active]
  by_cases spare : s.top.val < s.items.val.length
  · obtain ⟨cap,eq,layout⟩ := physical.observed
    have enough := g.stack.enough s.items.val.length
    have add := Usize.checked_add_bv_spec s.top 1#usize
    cases inc : s.top.checked_add 1#usize <;> rw [inc] at add
    · change Usize.max < s.top.val + 1 at add
      omega
    rename_i count
    have hc : count.val = s.top.val + 1 := add.2.1
    have fits : count ≤ cap := by change count.val ≤ cap.val; omega
    simp only [spare,ite_true,List.append_nil]
    refine ⟨state,.inl ⟨?_,here,passed⟩⟩
    simp only [bind_ok,ite_true,eval.storage.reserve_index,eval.storage.reserve_index_for,inc,lift,
      eval.storage.reserve_for,layout,uncurry,fits,
      core.result.Result.Insts.CoreOpsTry.branch,ordinary]
  have atEnd : s.top = s.items.len := UScalar.eq_of_val_eq (by simp; omega)
  obtain ⟨⟨decision,t,v⟩,call,same,status⟩ := spec_imp_exists
    (Growth.reserve_next physical here passed width (by omega))
  change v = s.items at same
  subst v
  rw [← atEnd] at call
  simp only [spare,ite_false,call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  cases decision with
  | Ok =>
    exact ⟨t,.inl ⟨by simp [ordinary],status.1,status.2.1⟩⟩
  | Err reason =>
    refine ⟨t,.inr ⟨reason,?_,growthStop_of status.1 (by simpa using status.2 [])⟩⟩
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Lemma.Link.PlanRoom
