module
public import Proofs.ExecutionForward
public import Proofs.Machine.ReadElision
public import Proofs.Steps.Replay

/-! A choice may stop after storing only some conditions. Count each
successful write and the attempted write that ends a refused run. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.ForwardBuffer
open Lemma.eval PlanRoom Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Machine} {state : M}
    {prior : List Event} {h : heap.Heap} {memo : outcome.Memo} {p : outcome.Place}
    {d i : Usize} {bs : Slice ir.program.Branch} {v dest : alloc.vec.Vec outcome.Place}
    {s : outcome.Stepped} {limit : Nat} {t : M}

theorem store (b : ForwardBuffer host m state prior)
    (width : m.bits = Usize.numBits) (ready : b.At t v.val.length)
    (write : v.push p = ok dest) :
    ∃ next, (plan.typing.Slot.Blanket.store host t v p = ok (.Ok (),next,dest) ∧
        dest.val.length = v.val.length + 1 ∧ b.At next dest.val.length) ∨
      ∃ reason, plan.typing.Slot.Blanket.store host t v p = ok (.Err reason,next,v) ∧
        GrowthStop m (b.history (v.val.length + 1)) reason := by
  obtain ⟨next,⟨idx,append,active⟩ | ⟨reason,append,denied⟩⟩ := b.push width ready write
  · have length : dest.val.length = v.val.length + 1 := by simp [Replay.vec_push_ok_val write]
    exact ⟨next,.inl ⟨by simp [plan.typing.Slot.Blanket.store,append,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch],length,length.symm ▸ active⟩⟩
  · exact ⟨next,.inr ⟨reason,by simp [plan.typing.Slot.Blanket.store,append,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from],denied⟩⟩

private theorem skipped {i : Usize}
    (call : steps.try_choose_loop directChoices h memo p d bs false () v i = ok (.Ok s,())) :
    steps.try_choose_loop (plan.typing.Slot.Blanket outcome.Place host)
      h memo p d bs false t v i = ok (.Ok s,t) := by
  unfold steps.try_choose_loop at call ⊢
  rw [loop.eq_1] at call ⊢
  dsimp only at call ⊢
  rw [steps.try_choose_loop.body] at call ⊢
  simp only [Bool.false_eq_true,ite_false] at call ⊢
  obtain ⟨r,body,rest⟩ := (bind_eq_ok ..).mp call
  split at body
  · rename_i pos
    rw [ite_eq_left pos]
    obtain ⟨j,sub,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨b,pick,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨o,get,body⟩ := (bind_eq_ok ..).mp body
    rw [sub,bind_ok,pick,bind_ok,get,bind_ok]
    cases o with
    | none => cases ok_injective body; cases ok_injective rest; simp only [bind_ok]
    | some o =>
      obtain ⟨yes,hy,body⟩ := (bind_eq_ok ..).mp body
      simp only [bind_ok,hy]
      split at body
      · rename_i hit
        rw [ite_eq_left hit]
        obtain ⟨val,hv,body⟩ := (bind_eq_ok ..).mp body
        rw [hv,bind_ok]
        cases val <;> cases ok_injective body <;> cases ok_injective rest <;> simp only [bind_ok]
      · rename_i miss
        rw [ite_eq_right miss]
        obtain ⟨no,hn,body⟩ := (bind_eq_ok ..).mp body
        rw [hn,bind_ok]
        split at body
        · rename_i cont
          rw [ite_eq_left cont,bind_ok]
          cases ok_injective body
          exact skipped (i := j) rest
        · rename_i stop
          rw [ite_eq_right stop]
          cases o with
          | Val => exact (fail_not_ok body).elim
          | Violation => cases ok_injective body; cases ok_injective rest; simp only [bind_ok]
  · rename_i stop
    rw [ite_eq_right stop]
    obtain ⟨o,get,body⟩ := (bind_eq_ok ..).mp body
    rw [get,bind_ok]
    cases o <;> cases ok_injective body <;> cases ok_injective rest <;> simp only [bind_ok]
termination_by i.val
decreasing_by
  have := UScalar.sub_equiv i 1#usize
  rw [sub] at this
  simp at this
  scalar_tac

private theorem recorded (b : ForwardBuffer host m state prior)
    (width : m.bits = Usize.numBits) {t : M} {v : alloc.vec.Vec outcome.Place} {i : Usize}
    (ready : b.At t v.val.length) (space : v.val.length + i.val + 1 ≤ limit)
    (call : steps.try_choose_loop directChoices h memo p d bs true () v i = ok (.Ok s,())) :
    b.Pays v.val.length limit (steps.try_choose_loop
      (plan.typing.Slot.Blanket outcome.Place host) h memo p d bs true t v i) s := by
  unfold steps.try_choose_loop at call ⊢
  rw [loop.eq_1] at call ⊢
  dsimp only at call ⊢
  rw [steps.try_choose_loop.body] at call ⊢
  simp only [ite_true,directChoices,plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at call
  simp only [ite_true,plan.typing.Slot.Blanket]
  obtain ⟨r,body,rest⟩ := (bind_eq_ok ..).mp call
  split at body
  · rename_i pos
    rw [ite_eq_left pos]
    obtain ⟨j,sub,body⟩ := (bind_eq_ok ..).mp body
    have size := UScalar.sub_equiv i 1#usize
    rw [sub] at size
    simp at size
    have sj : j.val + 1 = i.val := by scalar_tac
    obtain ⟨branch,pick,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨o,get,body⟩ := (bind_eq_ok ..).mp body
    rw [sub,bind_ok,pick,bind_ok,get,bind_ok]
    cases o with
    | none =>
      cases ok_injective body
      cases ok_injective rest
      simp only [bind_ok]
      exact b.returned ready (limit := limit) (by omega)
    | some o =>
      obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨next,⟨store,len,after⟩ | ⟨reason,store,failed⟩⟩ := b.store width ready push
      case inr =>
        refine ⟨_,by omega,by omega,next,.inr ⟨reason,?_,failed⟩⟩
        simp [store,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      obtain ⟨yes,hy,body⟩ := (bind_eq_ok ..).mp body
      simp only [store,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,hy]
      split at body
      · rename_i hit
        rw [ite_eq_left hit]
        obtain ⟨val,hv,body⟩ := (bind_eq_ok ..).mp body
        rw [hv,bind_ok]
        cases val with
        | none =>
          cases ok_injective body
          cases ok_injective rest
          refine ⟨_,by omega,by omega,next,.inl ⟨?_,after⟩⟩
          simp only [bind_ok]
        | some val =>
          obtain ⟨u,last,body⟩ := (bind_eq_ok ..).mp body
          cases ok_injective body
          cases ok_injective rest
          obtain ⟨done,⟨write,lu,active⟩ | ⟨reason,write,denial⟩⟩ :=
            b.store width after last
          · refine ⟨_,by omega,by omega,done,.inl ⟨?_,active⟩⟩
            simp [write,uncurry]
          · refine ⟨_,by omega,by omega,done,.inr ⟨reason,?_,denial⟩⟩
            simp [write,uncurry,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
      · rename_i miss
        rw [ite_eq_right miss]
        obtain ⟨no,hn,body⟩ := (bind_eq_ok ..).mp body
        rw [hn,bind_ok]
        split at body
        · rename_i cont
          rw [ite_eq_left cont,bind_ok]
          cases ok_injective body
          obtain ⟨n,lo,hi,run⟩ := recorded b width (i := j) after (by omega) rest
          exact ⟨n,by omega,hi,run⟩
        · rename_i stop
          rw [ite_eq_right stop]
          cases o with
          | Val => exact (fail_not_ok body).elim
          | Violation =>
            cases ok_injective body
            cases ok_injective rest
            refine ⟨_,by omega,by omega,next,.inl ⟨?_,after⟩⟩
            simp only [bind_ok]
  · rename_i stop
    rw [ite_eq_right stop]
    obtain ⟨o,get,body⟩ := (bind_eq_ok ..).mp body
    rw [get,bind_ok]
    cases o with
    | none =>
      cases ok_injective body
      cases ok_injective rest
      simp only [bind_ok]
      exact b.returned ready (limit := limit) (by omega)
    | some o =>
      obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
      cases ok_injective body
      cases ok_injective rest
      obtain ⟨next,⟨store,len,after⟩ | ⟨reason,store,failed⟩⟩ := b.store width ready push
      · refine ⟨_,by omega,by omega,next,.inl ⟨?_,after⟩⟩
        simp [store,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · refine ⟨_,by omega,by omega,next,.inr ⟨reason,?_,failed⟩⟩
        simp [store,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
termination_by i.val
decreasing_by omega

theorem choose (b : ForwardBuffer host m state prior)
    (width : m.bits = Usize.numBits) (paid : Passed m prior) {keep : Bool}
    (call : steps.step_choose h memo p d bs keep = ok s) :
    b.Pays 0 (bs.val.length + 1) (steps.try_choose (plan.typing.Slot.Blanket outcome.Place host)
      h memo p d bs keep state) s := by
  have direct := choice_direct call
  unfold steps.try_choose
  cases keep with
  | false =>
    rw [skipped direct]
    exact b.returned (b.start paid) (limit := bs.val.length + 1) (by omega)
  | true =>
    exact recorded b width (i := bs.len) (v := alloc.vec.Vec.new _) (b.start paid)
      (by simp) direct

end Lemma.Ir.Execution.ForwardBuffer
