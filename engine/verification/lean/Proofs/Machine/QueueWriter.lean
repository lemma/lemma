module
public import Proofs.Machine.PlaceChecks

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs
open Lemma.eval Lemma.Ir.Execution Lemma.Link Lemma.Link.PlanRoom

namespace Lemma.Machine

/-- Only candidates that have not yet been processed need a queue slot.
The bound counts the roots and the candidates from completed visits. -/
structure QueueWriter (M : Type) (bound : Nat) where
  slot : plan.typing.Slot M outcome.Place
  live : M → Prop
  failed : storage.Stop → Prop
  push : ∀ {state} (queue : alloc.vec.Vec outcome.Place) (p : outcome.Place),
    live state → queue.val.length < bound → queue.val.length < Usize.max →
    slot.store state queue p ⦃ r => match r.1 with
      | .Err reason => failed reason
      | .Ok _ => live r.2.1 ∧ r.2.2.val = queue.val ++ [p] ⦄

variable {M : Type} {host : storage.Storage M} {m : Lemma.Ir.Execution.Machine}
    {live : M → List Event → Prop} {word entry place : Usize}

def directQueue (bound : Nat) : QueueWriter Unit bound where
  slot := plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot outcome.Place
  live := fun _ => True
  failed := fun _ => False
  push := by
    rintro ⟨⟩ row p _ _ room
    obtain ⟨out,call,eq⟩ := spec_imp_exists (alloc.vec.Vec.push_spec row p room)
    simp [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,call,eq]

def PlaceHost.queue (b : PlaceHost host m live word entry place)
    (width : m.bits = Usize.numBits) (prior : List Event) (bound : Nat) :
    QueueWriter M bound where
  slot := plan.typing.Slot.Blanket outcome.Place host
  live := fun state => ∃ xs, PlaceWrites bound xs ∧ live state (prior ++ xs) ∧ Passed m (prior ++ xs)
  failed := fun reason => ∃ xs, PlaceWrites bound xs ∧ SC.WriteStop m (prior ++ xs) reason
  push := by
    rintro state row p ⟨xs,cost,here,paid⟩ few room
    obtain ⟨g,next,status⟩ := SlotsAt.write b.rows width here paid (v := row) p room
    have charge : PlaceWrites bound (xs ++ g.push place.val row.val.length) :=
      .add cost .empty b.size few.le
    rcases status with ⟨out,put,push,alive,pass⟩ | ⟨reason,put,failure⟩
    · simp only [put,spec_ok]
      have contents := alloc.vec.Vec.push_spec row p room
      rw [push,spec_ok] at contents
      exact ⟨⟨_,charge,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩,contents⟩
    · simp only [put,spec_ok]
      exact ⟨_,charge,by rw [← List.append_assoc]; exact index_denial failure⟩

end Lemma.Machine
