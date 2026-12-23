module
public import Proofs.ExecutionSourceReuse

/-! A decisive Boolean needs only its value cell. Otherwise the checked
operation reuses the only contributing cell when its IDs certify
uniqueness. The general merge preserves first occurrences. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {absorb : Bool}
    {nodes : List ir.program.Node} {os : Slice outcome.Outcome} {xs : List Outcome}
    {answer : outcome.Outcome}

theorem JunctionHost.combined (b : JunctionHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (room : h.cells.val.length + 2 ≤ Usize.max)
    (rep : List.Forall₂ (OutcomeRep nodes h) os.val xs)
    (ordinary : outcomes.combined h os = ok (some answer,out)) (count : Nat) :
    ∃ writes, JunctionWrites h.cells.val.length count writes ∧ ∃ next,
      (outcomes.try_combined host h os state = ok (.Ok answer,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, outcomes.try_combined host h os state = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  unfold outcomes.try_combined
  obtain ⟨candidate,scan,info⟩ := sole_violation_spec valid rep
  rw [scan,bind_ok]
  cases candidate
  case' some id =>
    obtain ⟨ids,ordered,fetch,check,same⟩ := info id rfl
    simp only [fetch,check,bind_ok]
    cases ordered
    case true =>
      obtain ⟨ss,reuse,cell⟩ := same rfl
      rw [reuse_combined valid room rep reuse cell] at ordinary
      cases ok_injective ordinary
      exact ⟨[],.empty,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
    simp only [Bool.false_eq_true,ite_false]
  all_goals
    obtain ⟨_,writes,mid,⟨ids,check,active,pass,direct,few⟩ | ⟨reason,check,stop⟩⟩ :=
      b.merge.sources width here paid valid room rep
    case inr =>
      exact ⟨_,.sources writes,mid,.inr ⟨reason,by simp [check,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],stop⟩⟩
    simp only [outcomes.combined,direct,bind_ok,outcomes.violation_of,
      core.slice.Slice.is_empty] at ordinary
    have nonempty : ids.val ≠ [] := by
      intro nil
      simp [nil] at ordinary
    simp [nonempty] at ordinary
    obtain ⟨⟨id,dst⟩,create,rest⟩ := (bind_eq_ok ..).mp ordinary
    simp [uncurry] at rest
    obtain ⟨rfl,rfl⟩ := rest
    obtain ⟨_,cost,next,call⟩ :=
      b.collect.violation (sources := ids.deref) width active pass room valid.inv.few.1
        (by simpa only [deref_val] using nonempty) create
    refine ⟨_,.append (.sources writes) (.cell (by simpa only [deref_val] using few.le) cost),next,?_⟩
    rw [← List.append_assoc]
    have empty : alloc.vec.Vec.is_empty ids = ok false := by simp [alloc.vec.Vec.is_empty,nonempty]
    rcases call with ⟨call,alive,success⟩ | ⟨reason,call,stop⟩
    · exact .inl ⟨by simp [check,empty,massert,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch],alive,success⟩
    · exact .inr ⟨reason,by simp [check,empty,massert,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],stop⟩

theorem JunctionHost.result (b : JunctionHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (room : h.cells.val.length + 2 ≤ Usize.max)
    (rep : List.Forall₂ (OutcomeRep nodes h) os.val xs)
    (ordinary : outcomes.junction h absorb os = ok (answer,out)) (count : Nat) :
    ∃ writes, JunctionWrites h.cells.val.length count writes ∧ ∃ next,
      (outcomes.try_junction host h absorb os state = ok (.Ok answer,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, outcomes.try_junction host h absorb os state = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ writes) reason := by
  unfold outcomes.junction at ordinary
  obtain ⟨choice,decideValue,run⟩ := (bind_eq_ok ..).mp ordinary
  unfold outcomes.try_junction
  rw [decideValue,bind_ok]
  cases choice with
  | some value =>
    obtain ⟨⟨id,dst⟩,create,done⟩ := (bind_eq_ok ..).mp run
    cases ok_injective done
    obtain ⟨_,charge,next,call⟩ := b.collect.single (length := 0) (d := .Bool value)
      width here paid trivial room le_rfl create
    refine ⟨_,.cell (Nat.zero_le _) charge,next,?_⟩
    rcases call with ⟨call,active,pass⟩ | ⟨reason,call,stop⟩
    · exact .inl ⟨by simp [heap.Heap.try_bool,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch],active,pass⟩
    · exact .inr ⟨reason,by simp [heap.Heap.try_bool,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],stop⟩
  | none =>
    obtain ⟨⟨value,dst⟩,merge,done⟩ := (bind_eq_ok ..).mp run
    cases value with
    | none => simp [uncurry] at done
    | some value =>
      cases ok_injective done
      exact b.combined width here paid valid room rep merge count

end Lemma.Ir.Execution
