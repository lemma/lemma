module
public import Proofs.Room.Q7Count
import all Generated.LemmaCore

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

example (stack1 : alloc.vec.Vec plan.room.Part) (top : Usize) (g : plan.room.Part) (P : alloc.vec.Vec plan.room.Part → Prop) (h : P (stack1.set top g)) :
    (do
          let (_, back) ← ok ((0 : Nat), stack1.set top)
          ok (back g)) ⦃ r => P r ⦄ := by
  simp only [Std.bind_ok, spec_ok]
  trace_state
  exact h

end Lemma.Link.RoomQ
