module
public import Proofs.ExecutionStrict
public import Proofs.Steps.PureGets

/-! The prefix of a strict read may be thrown away on a miss. Each
successful memo read contributes exactly one outcome before the retry. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {memo : outcome.Memo} {ps : Slice outcome.Place} {result : reads.Gathered}

theorem JunctionHost.gather {state : M} {prior : List Event} {i : Usize}
    {os : alloc.vec.Vec outcome.Outcome} (b : JunctionHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (len : os.val.length = i.val)
    (ordinary : reads.try_gather_loop (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _)
      memo ps () os i = ok (.Ok result,())) (bound : Nat) :
    ∃ writes, JunctionWrites bound ps.val.length writes ∧ ∃ next,
      (reads.try_gather_loop (plan.typing.Slot.Blanket outcome.Outcome host) memo ps state os i =
        ok (.Ok result,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, reads.try_gather_loop (plan.typing.Slot.Blanket outcome.Outcome host) memo ps state os i =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold reads.try_gather_loop at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  dsimp only at ordinary ⊢
  rw [reads.try_gather_loop.body] at ordinary
  simp only [reads.try_gather_loop.body]
  by_cases done : i ≥ ps.len
  · simp [done] at ordinary
    exact ⟨[],.empty,state,.inl ⟨by simp [done,ordinary],by simpa using here,by simpa using paid⟩⟩
  have lt : i.val < ps.val.length := by scalar_tac
  have pick := typ_slice_index ps i _ (List.getElem?_eq_getElem lt)
  simp only [done,ite_false,pick,bind_ok] at ordinary ⊢
  obtain ⟨r,body,rest⟩ := (bind_eq_ok ..).mp ordinary
  obtain ⟨o,fetch,body⟩ := (bind_eq_ok ..).mp body
  rw [fetch,bind_ok]
  cases o with
  | none =>
    cases ok_injective body
    simp at rest
    subst result
    exact ⟨[],.empty,state,.inl ⟨by simp,by simpa using here,by simpa using paid⟩⟩
  | some value =>
    have fits : ps.val.length ≤ Usize.max := ps.property
    obtain ⟨vs,store,valueEq⟩ := spec_imp_exists (alloc.vec.Vec.push_spec os value (by omega))
    simp only [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,store,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch] at body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    have hj : j.val = i.val + 1 := (usize_add_eq_ok.mp inc).2
    cases ok_injective body
    obtain ⟨g,mid,⟨dst,save,eq,ready,passed⟩ | ⟨reason,save,stop⟩⟩ :=
      SlotsAt.write b.outcomes (v := os) width here paid value (by omega)
    case inr =>
      refine ⟨_,.push (g := g) b.valueSize (len.trans_lt lt),mid,.inr ⟨reason,?_,stop⟩⟩
      simp [save,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    have same := ok_injective (eq.symm.trans store)
    subst dst
    obtain ⟨later,cost,next,run⟩ := b.gather (i := j) (os := vs) width ready passed
      (by simp [valueEq,hj,len]) rest bound
    refine ⟨_,.append (.push (g := g) b.valueSize (len.trans_lt lt)) cost,next,?_⟩
    rw [← List.append_assoc]
    simpa only [reads.try_gather_loop,reads.try_gather_loop.body,save,inc,bind_ok,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch] using run
termination_by ps.val.length - i.val
decreasing_by omega

end Lemma.Ir.Execution
