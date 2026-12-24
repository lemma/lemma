module
public import Proofs.ExecutionJunctionReads

/-! A suspended search only returns the next place and cursor. Once
the prefix is known, the checked step retains precisely the reads used
by the direct evaluator, even if an absorbing value ends the prefix. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {absorb : Bool}
    {memo : outcome.Memo} {p : outcome.Place} {cursor : Usize} {es : Slice Usize}
    {nodes : List ir.program.Node} {entries : List Entry} {result : outcome.Stepped}

theorem JunctionHost.step (b : JunctionHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (program : WfExprs nodes) (room : h.cells.val.length + 2 ≤ Usize.max)
    (stored : Lists.MemoReads nodes h memo entries) {ps : List Place}
    (places : List.Forall₂ (PlaceRep nodes h)
      (es.val.map fun e => (⟨p.frame,e⟩ : outcome.Place)) ps)
    (ordinary : steps.junction_at h memo p absorb es cursor = ok (result,out)) :
    ∃ writes, JunctionWrites h.cells.val.length es.val.length writes ∧ ∃ next,
      (steps.try_junction_at host h memo p absorb es cursor state = ok (.Ok result,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, steps.try_junction_at host h memo p absorb es cursor state =
        ok (.Err reason,h,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold steps.junction_at at ordinary
  obtain ⟨hit,search,run⟩ := (bind_eq_ok ..).mp ordinary
  unfold steps.try_junction_at
  rw [search,bind_ok]
  cases hit with
  | some address =>
    obtain ⟨place,pos⟩ := address
    cases ok_injective run
    exact ⟨[],.empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  | none =>
    obtain ⟨_,direct,r,rfl,rel⟩ := spec_imp_exists
      (s1_junction_read_prefix valid program stored p.frame es places absorb)
    have plain : steps.junction_reads h memo p.frame es absorb = ok r := by
      simp only [steps.junction_reads,direct,uncurry,bind_ok]
    obtain ⟨_,charge,mid,⟨check,active,pass⟩ | ⟨reason,check,stop⟩⟩ :=
      b.prefix (es := es) (h := h) (memo := memo) (frame := p.frame) (absorb := absorb)
        (reads := alloc.vec.Vec.new outcome.Place) (os := alloc.vec.Vec.new outcome.Outcome)
        (i := 0#usize) (decided := false) width here paid rfl rfl direct
    case inr =>
      exact ⟨_,charge,mid,.inr ⟨reason,by simp [steps.try_junction_reads,check,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],stop⟩⟩
    simp only [steps.step_junction,plain,bind_ok] at run
    cases r with
    | Err missing =>
      cases ok_injective run
      exact ⟨_,charge,mid,.inl ⟨by simp [steps.try_junction_reads,check,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch],active,pass⟩⟩
    | Ok pair =>
      obtain ⟨reads,os⟩ := pair
      obtain ⟨⟨answer,dst⟩,decideValue,done⟩ := (bind_eq_ok ..).mp run
      cases ok_injective done
      have reps : ∃ xs, List.Forall₂ (OutcomeRep nodes h) os.deref.val xs := by
        rw [deref_val]
        generalize JFl (Memo.ofEntries entries) absorb ps [] [] false 0 = outcomesRead at rel
        cases outcomesRead with
        | ok rs xs => exact ⟨xs,rel.2⟩
        | err => contradiction
      obtain ⟨xs,rep⟩ := reps
      obtain ⟨_,bill,next,call⟩ := b.result width active pass valid room rep decideValue es.val.length
      refine ⟨_,.append charge bill,next,?_⟩
      rw [← List.append_assoc]
      rcases call with ⟨call,grant⟩ | ⟨reason,call,stop⟩
      · exact .inl ⟨by simp [steps.try_junction_reads,check,call,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch],grant⟩
      · exact .inr ⟨reason,by simp [steps.try_junction_reads,check,call,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],stop⟩

end Lemma.Ir.Execution
