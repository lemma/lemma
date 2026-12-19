module
public import Proofs.ExecutionSchedule
public import Proofs.Heap.Bind

/-! A checked work stack and a bounded work stack run the same machine. The
checked stack can stop at the first push for which storage is unavailable. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.eval Lemma.Ir.Execution

/-- A push that returns was of a stack below what a `usize` counts: it adds one to its height. -/
theorem stack_push_top {s r : stacks.PlaceStack} {p : stacks.Pending}
    (h : stacks.PlaceStack.push s p = ok r) : s.top.val < Usize.max := by
  unfold stacks.PlaceStack.push at h
  obtain ⟨v, _, h⟩ := (Lemma.Link.HeapSpec.bind_eq_ok ..).mp h
  obtain ⟨i1, hadd, _⟩ := (Lemma.Link.HeapSpec.bind_eq_ok ..).mp h
  have := UScalar.add_equiv s.top 1#usize
  rw [hadd] at this
  simp at this
  scalar_tac

structure WorkModel {S : Type} (ops : stacks.WorkStack S) where
  view : S → stacks.PlaceStack
  live : S → Prop
  stopped : Nat → storage.Stop → Prop
  weaken : ∀ a b reason, a ≤ b → stopped a reason → stopped b reason
  idle : ∀ s, ops.is_idle s = stacks.PlaceStack.is_empty (view s)
  remove : ∀ s p t, live s → stacks.PlaceStack.pop (view s) = ok (p,t) →
    ∃ next, ops.take s = ok (p,next) ∧ live next ∧ view next = t
  add : ∀ s p B, live s → (view s).top.val ≤ (view s).items.val.length → (view s).top.val < B →
    ops.schedule s p ⦃ r => match r.1 with
      | .Err reason => stopped B reason
      | .Ok _ => live r.2 ∧ stacks.PlaceStack.push (view s) p = ok (view r.2) ⦄

namespace WorkModel

variable {S : Type} {ops : stacks.WorkStack S} (model : WorkModel ops)

theorem is_idle (s : S) :
    ops.is_idle s ⦃ b => b = decide ((model.view s).top.val = 0) ⦄ := by
  rw [model.idle]
  exact stack_is_empty _

theorem take (s : S) (B : Nat) (active : model.live s)
    (valid : StackOk (model.view s) B) (nonempty : (model.view s).top.val ≠ 0) :
    ops.take s ⦃ r => model.live r.2 ∧ (model.view r.2).items = (model.view s).items ∧
      (model.view r.2).top.val + 1 = (model.view s).top.val ∧
      stackOf (model.view s) = stackOf (model.view r.2) ++ [r.1] ⦄ := by
  obtain ⟨⟨p,t⟩,call,post⟩ := spec_imp_exists (stack_pop _ B valid nonempty)
  obtain ⟨next,run,alive,eq⟩ := model.remove s p t active call
  rw [run,spec_ok]
  simpa only [eq] using And.intro alive post

theorem schedule (s : S) (B : Nat) (p : stacks.Pending) (active : model.live s)
    (valid : StackOk (model.view s) B) (lt : (model.view s).top.val < B) :
    ops.schedule s p ⦃ r => match r.1 with
      | .Err reason => model.stopped B reason
      | .Ok _ => model.live r.2 ∧ StackOk (model.view r.2) B ∧
          (model.view r.2).top.val = (model.view s).top.val + 1 ∧
          stackOf (model.view r.2) = stackOf (model.view s) ++ [p] ⦄ := by
  refine spec_mono (model.add s p B active valid.1 lt) ?_
  rintro ⟨result,next⟩ post
  cases result with
  | Err reason => exact post
  | Ok =>
    obtain ⟨alive,call⟩ := post
    have facts := stack_push_room _ B p valid lt (stack_push_top call)
    rw [call,spec_ok] at facts
    exact ⟨alive,facts⟩

end WorkModel

/-- The work stack of the machine: scheduling stops for the indices when the stack holds more than
an eighth of them (`storage::room`), which a stack below `B` does only when `B` is above it. -/
def boundedWork : WorkModel stacks.PlaceStack.Insts.Lemma_irEvalStacksWorkStack where
  view := id
  live := fun _ => True
  stopped := fun B reason => reason = .Index ∧ Usize.max / 8 < B
  weaken := by intro a b reason le stop; exact ⟨stop.1, lt_of_lt_of_le stop.2 le⟩
  idle := by intro s; rfl
  remove := by
    intro s p t active run
    exact ⟨t,run,trivial,rfl⟩
  add := by
    intro s p B active valid lt
    simp only [stacks.PlaceStack.Insts.Lemma_irEvalStacksWorkStack.schedule, storage.room]
    step as ⟨i, hi⟩
    have hmax : i.val = Usize.max / 8 := by scalar_tac
    by_cases hroom : s.top > i
    · have : i.val < s.top.val := by scalar_tac
      have lt' : s.top.val < B := lt
      have hB : Usize.max / 8 < B := by omega
      simp [hroom, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, hB]
    · have hle : s.top.val ≤ i.val := by scalar_tac
      have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
      obtain ⟨t,run,_⟩ := spec_imp_exists
        (stack_push_room s Usize.max p ⟨valid,s.items.property⟩ (by omega) (by omega))
      simp [hroom, core.result.Result.Insts.CoreOpsTry.branch, run]

def checkedWork {M : Type} (host : storage.Storage M) (m : Lemma.Ir.Execution.Machine)
    (initial : M) (physical : StackHost host m initial) (width : m.bits = Usize.numBits) :
    WorkModel (stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host) where
  view := fun s => s.stack
  live := fun s => ∃ events, StackHistory host m initial s.host s.stack events
  stopped := StackStop host m initial
  weaken := by
    rintro a b reason le ⟨state,s,events,buf,hist,lt,observed,failed⟩
    exact ⟨state,s,events,buf,hist,lt.trans_le le,observed,failed⟩
  idle := by intro s; rfl
  remove := by
    rintro ⟨s,state⟩ p t ⟨events,hist⟩ run
    refine ⟨⟨t,state⟩,?_,⟨events,hist.pop run⟩,rfl⟩
    simp [stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.take,run]
  add := by
    rintro ⟨s,state⟩ p B ⟨events,hist⟩ valid lt
    simp only [stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.schedule]
    refine spec_bind (hist.schedule physical width valid lt p) ?_
    rintro ⟨result,t,next⟩ post
    apply (spec_ok _).mpr
    cases result with
    | Err => exact post.2
    | Ok => exact ⟨post.2,post.1⟩

end Lemma.Machine
