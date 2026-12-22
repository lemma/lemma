module
public import Proofs.ExecutionJunction
public import Proofs.Steps.StepJunction

/-! The two buffers of a junction are filled in lockstep. Stopping while
storing an outcome still accounts for the place that has just been stored. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {absorb : Bool}
    {memo : outcome.Memo} {frame : Usize} {es : Slice Usize}

abbrev ReadPrefix := core.result.Result
  (alloc.vec.Vec outcome.Place × alloc.vec.Vec outcome.Outcome) outcome.Place

theorem JunctionHost.prefix {state : M} {prior : List Event}
    {reads : alloc.vec.Vec outcome.Place} {os : alloc.vec.Vec outcome.Outcome}
    {decided : Bool} {i : Usize} {result : ReadPrefix} (b : JunctionHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (nr : reads.val.length = i.val) (no : os.val.length = i.val)
    (ordinary : steps.try_junction_reads_loop
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot outcome.Place)
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot outcome.Outcome)
      h memo frame es absorb () reads os decided i = ok (.Ok result,())) :
    ∃ writes, JunctionWrites h.cells.val.length es.val.length writes ∧ ∃ next,
      (steps.try_junction_reads_loop (plan.typing.Slot.Blanket outcome.Place host)
        (plan.typing.Slot.Blanket outcome.Outcome host) h memo frame es absorb state reads os decided i =
          ok (.Ok result,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, steps.try_junction_reads_loop (plan.typing.Slot.Blanket outcome.Place host)
        (plan.typing.Slot.Blanket outcome.Outcome host) h memo frame es absorb state reads os decided i =
          ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold steps.try_junction_reads_loop at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  dsimp only at ordinary ⊢
  rw [steps.try_junction_reads_loop.body] at ordinary
  simp only [steps.try_junction_reads_loop.body]
  by_cases done : decided = true ∨ i ≥ es.len
  · have eq : result = .Ok (reads,os) := by
      rcases done with yes | endOf
      · simp [yes] at ordinary; exact ordinary.symm
      · cases decided <;> simp [endOf] at ordinary <;> exact ordinary.symm
    subst result
    refine ⟨[],.empty,state,.inl ⟨?_,by simpa using here,by simpa using paid⟩⟩
    rcases done with yes | endOf
    · simp [yes]
    · cases decided <;> simp [endOf]
  obtain ⟨more,before⟩ := not_or.mp done
  have lt : i.val < es.val.length := by scalar_tac
  have pick := typ_slice_index es i _ (List.getElem?_eq_getElem lt)
  let p : outcome.Place := ⟨frame,es.val[i.val]⟩
  simp only [more,before,ite_false,pick,bind_ok] at ordinary ⊢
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
    have len : es.val.length ≤ Usize.max := es.property
    obtain ⟨rs,storePlace,rowEq⟩ := spec_imp_exists (alloc.vec.Vec.push_spec reads p (by omega))
    obtain ⟨vs,storeValue,valueEq⟩ := spec_imp_exists (alloc.vec.Vec.push_spec os value (by omega))
    dsimp [p] at storePlace
    simp only [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,storePlace,
      storeValue,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at body
    obtain ⟨resolved,resolve,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases ok_injective body
    have hj : j.val = i.val + 1 := (usize_add_eq_ok.mp inc).2
    obtain ⟨g,mid,⟨dst,write,eq,active,pass⟩ | ⟨reason,write,stop⟩⟩ :=
      SlotsAt.write b.reads (v := reads) width here paid p (by omega)
    have bill : JunctionWrites h.cells.val.length es.val.length
        (g.push b.place.val reads.val.length) := .push b.placeSize (nr.trans_lt lt)
    case inr =>
      refine ⟨_,.push (g := g) b.placeSize (nr.trans_lt lt),mid,.inr ⟨reason,?_,stop⟩⟩
      simp [p] at write
      simp [write,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    have same := ok_injective (eq.symm.trans storePlace)
    subst dst
    obtain ⟨g',u,⟨dst,save,eq',ready,passed⟩ | ⟨reason,save,stop⟩⟩ :=
      SlotsAt.write b.outcomes (v := os) width active pass value (by omega)
    case inr =>
      refine ⟨_,.append bill (.push (g := g') b.valueSize (no.trans_lt lt)),u,
        .inr ⟨reason,?_,by rw [← List.append_assoc]; exact stop⟩⟩
      simp [p] at write
      simp [write,save,resolve,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    have same' := ok_injective (eq'.symm.trans storeValue)
    subst dst
    obtain ⟨later,cost,next,run⟩ := b.prefix (decided := resolved) (i := j) (reads := rs) (os := vs)
      width ready passed (by simp [rowEq,hj,nr])
        (by simp [valueEq,hj,no]) rest
    refine ⟨_,.append (.append bill (.push (g := g') b.valueSize (no.trans_lt lt))) cost,next,?_⟩
    rw [← List.append_assoc,← List.append_assoc]
    simp [p] at write
    simpa only [steps.try_junction_reads_loop,steps.try_junction_reads_loop.body,write,save,
      Bool.false_eq_true,ite_false,resolve,inc,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch] using run
termination_by es.val.length - i.val
decreasing_by omega

end Lemma.Ir.Execution
