module
public import Proofs.ExecutionForward
public import Proofs.Steps.StepKeyedPlace

/-! Binding a ready value does not touch the memo. Forwarding a pending
operand or a named member writes only its actual successful read. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.ForwardBuffer

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {state : M}
    {prior : List Event} {h : heap.Heap} {memo : outcome.Memo} {p : outcome.Place}
    {keep : Bool} {s : outcome.Stepped} {k : Usize}

theorem pass (b : ForwardBuffer host m state prior)
    (width : m.bits = Usize.numBits) (paid : Passed m prior)
    (call : reads.pass_with_reads memo p keep = ok s) :
    b.Pays 0 1 (steps.try_pass host memo p keep state) s := by
  unfold reads.pass_with_reads at call
  obtain ⟨o,get,call⟩ := (bind_eq_ok ..).mp call
  simp only [steps.try_pass,reads.pass_with_reads,get,bind_ok,Bool.false_eq_true,ite_false]
  cases o with
  | none =>
    cases Result.ok_injective call
    simp only [bind_ok]
    exact b.returned (limit := 1) (b.start paid) (by decide)
  | some value =>
    cases keep with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at call ⊢
      cases Result.ok_injective call
      simp only [bind_ok]
      exact b.returned (limit := 1) (b.start paid) (by decide)
    | true =>
      simp only [ite_true] at call ⊢
      obtain ⟨reads,put,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      change (alloc.vec.Vec.new _).push p = ok reads at put
      obtain ⟨next,⟨idx,append,active⟩ | ⟨reason,append,denied⟩⟩ :=
        b.push width (b.start paid) put
      · exact ⟨1,by decide,le_rfl, next,.inl ⟨by
          simp [append,uncurry,core.result.Result.Insts.CoreOpsTry.branch],active⟩⟩
      · exact ⟨1,by decide,le_rfl,next,.inr ⟨reason,by
          simp [append,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from],denied⟩⟩

theorem binder (b : ForwardBuffer host m state prior)
    (width : m.bits = Usize.numBits) (paid : Passed m prior)
    (call : steps.step_binder h memo p k = ok s) :
    b.Pays 0 1 (steps.try_step_binder host h memo p k state) s := by
  unfold steps.step_binder at call
  obtain ⟨t,thunk,call⟩ := (bind_eq_ok ..).mp call
  rw [steps.try_step_binder,thunk,bind_ok]
  cases t with
  | none => exact (fail_not_ok call).elim
  | some t =>
    unfold steps.try_force
    obtain ⟨f,force,call⟩ := (bind_eq_ok ..).mp call
    unfold reads.force at force
    obtain ⟨r,read,force⟩ := (bind_eq_ok ..).mp force
    simp only [read,bind_ok]
    cases r with
    | Ok value =>
      cases Result.ok_injective force
      cases Result.ok_injective call
      exact b.returned (limit := 1) (b.start paid) (by decide)
    | Err operand =>
      apply b.pass width paid
      obtain ⟨o,get,force⟩ := (bind_eq_ok ..).mp force
      simp only [reads.pass_with_reads,get,bind_ok,ite_true]
      cases o with
      | none =>
        cases Result.ok_injective force
        exact call
      | some o =>
        obtain ⟨v,push,force⟩ := (bind_eq_ok ..).mp force
        cases Result.ok_injective force
        simp only [push,bind_ok]
        exact call

end Lemma.Ir.Execution.ForwardBuffer
