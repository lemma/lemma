module
public import Proofs.ExecutionStrict
public import Proofs.ExecutionJunction

/-! A strict operator retains all values or the complete merge of
violations. Only the former needs temporary space for value IDs. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {nodes : List ir.program.Node}
    {os : Slice outcome.Outcome} {xs : List Outcome} {answer : outcomes.Strict}

theorem StrictHost.result (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (room : h.cells.val.length + 2 ≤ Usize.max)
    (rep : List.Forall₂ (OutcomeRep nodes h) os.val xs)
    (ordinary : outcomes.strict h os = ok (answer,out)) :
    ∃ writes, StrictWrites h.cells.val.length os.val.length writes ∧ ∃ next,
      (outcomes.try_strict host h os state = ok (.Ok answer,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, outcomes.try_strict host h os state = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  unfold outcomes.strict at ordinary
  obtain ⟨all,check,run⟩ := (bind_eq_ok ..).mp ordinary
  unfold outcomes.try_strict
  rw [check,bind_ok]
  cases all with
  | false =>
    obtain ⟨⟨v,dst⟩,merge,done⟩ := (bind_eq_ok ..).mp run
    cases v with
    | none => simp [uncurry] at done
    | some value =>
    cases ok_injective done
    obtain ⟨_,cost,next,call⟩ := b.toJunctionHost.combined width here paid valid room rep merge os.val.length
    refine ⟨_,.operands cost,next,?_⟩
    rcases call with ⟨call,active,pass⟩ | ⟨reason,call,stop⟩
    · exact .inl ⟨by simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch],active,pass⟩
    · exact .inr ⟨reason,by simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],stop⟩
  | true =>
    obtain ⟨values,make,done⟩ := (bind_eq_ok ..).mp run
    cases ok_injective done
    obtain ⟨next,⟨start,ready,pass⟩ | ⟨reason,start,bytes,stop⟩⟩ :=
      CopyTrace.checked_fresh b.collect.fresh width ⟨here,paid⟩ os.len
    all_goals change plan.premises.TableBuffer.Blanket.fresh Usize host state os.len = _ at start
    · rw [Slice.len_val] at ready pass
      exact ⟨_,.fresh (b.collect.itemSize.trans (by decide)),next,.inl ⟨by
        simp [start,make,uncurry,core.result.Result.Insts.CoreOpsTry.branch],ready,pass⟩⟩
    · refine ⟨_,.fresh (b.collect.itemSize.trans (by decide)),next,.inr ⟨reason,?_,?_⟩⟩
      · simp [start,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · rw [Slice.len_val] at stop
        rcases stop with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

end Lemma.Ir.Execution
