module
public import Proofs.Machine.Has
public import Proofs.Machine.IdStacks

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir

/-- Each observation in the scan starts with the storage state left by
the previous one. Only the growing index and ordered row can stop it. -/
structure PlaceWriter (M : Type) (bound : Nat) where
  table : eval.table.IndexBuffer M
  slot : plan.typing.Slot M eval.outcome.Place
  live : M → Prop
  failed : eval.storage.Stop → Prop
  start : ∀ {state empty}, live state → eval.table.KeyTable.new = ok empty →
    eval.machine.PlaceSet.try_new table state ⦃ r => match r.1 with
      | .Err reason => failed reason
      | .Ok out => live r.2 ∧ out = ⟨alloc.vec.Vec.new eval.outcome.Place,empty⟩ ⦄
  add : ∀ {state} {s : eval.machine.PlaceSet} {p added out}, live state → s.places.val.length ≤ bound →
    s.index.entries.val.length = s.places.val.length →
    directAdd s p = ok (added,out) →
    eval.machine.PlaceSet.try_add table slot s p state ⦃ r => match r.1 with
      | .Err reason => failed reason
      | .Ok b => live r.2.2 ∧ b = added ∧ r.2.1 = out ⦄

variable {M : Type} {bound : Nat}

def PlaceWriter.ResultOf (w : PlaceWriter M bound)
    (r : core.result.Result eval.machine.PlaceSet eval.storage.Stop × M)
    (post : eval.machine.PlaceSet → Prop) : Prop :=
  match r.1 with
  | .Err reason => w.failed reason
  | .Ok out => w.live r.2 ∧ post out

def directWriter (bound : Nat) : PlaceWriter Unit bound where
  table := plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer
  slot := plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place
  live := fun _ => True
  failed := fun _ => False
  start := by
    rintro ⟨⟩ empty _ call
    simp [eval.machine.PlaceSet.try_new, plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index,
      call, core.result.Result.Insts.CoreOpsTry.branch]
  add := by
    rintro ⟨⟩ s p added out _ _ _ call
    unfold directAdd at call
    obtain ⟨⟨r,set,⟨⟩⟩,run,finish⟩ := (HeapSpec.bind_eq_ok ..).mp call
    rw [run]
    cases r <;> simp [uncurry] at finish ⊢
    exact finish

end Lemma.Machine
