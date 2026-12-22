module
public import Proofs.Machine.VisitInstances
public import Proofs.Machine.Eval
public import Proofs.Machine.ExplainStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Ir.Execution

variable {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine} {initial : M}
    {c : Ctx} {es : List Entry} {W : Nat} {reason : eval.storage.Stop}

/-- The pending frame contains a place and its cursor. Each retained read
vector is a header. Their sizes need not be equal on either target. -/
structure VisitRoom (host : eval.storage.Storage M) (m : Execution.Machine) (initial : M)
    (c : Ctx) (es : List Entry) (W : Nat) (tracing : Bool := true) : Prop where
  bound : machineWork c es ≤ W
  fits : 64 * W < 2 ^ m.bits
  steps : StepLayout m.bits es W
  frame : ∀ {state s events} {b : Buffer}, StackHistory host m initial tracing state s events →
    b.At host state s.items s.top m events → b.stride.val ≤ 24

theorem VisitStop.refused {tracing : Bool} (stopped : VisitStop host m initial es W reason tracing)
    (width : m.bits = Usize.numBits) (room : VisitRoom host m initial c es W tracing) :
    reason = .Refused ∧ ∃ before bytes, m.grants before bytes = false := by
  have work := room.fits
  have small : 64 * machineWork c es < 2 ^ m.bits :=
    (Nat.mul_le_mul_left 64 room.bound).trans_lt work
  obtain ⟨index,minRoom⟩ := memo_work_fits (c := c) (E := es) width small
  have layout : es.length * 24 < 2 ^ (m.bits - 1) := by omega
  have fits : es.length < 2 ^ m.bits := by
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le m.bits 1)
    omega
  rcases stopped with size | (stack | memo | step) | ⟨_,save⟩
  · rw [width] at work
    exact absurd work (stopFor_of_stopped size).2
  · obtain ⟨kind,_,_,_,_,_,_,_,_,deny⟩ := stack.refused fits (by
      intro state s events b hist seen
      exact (Nat.mul_le_mul_left _ (room.frame hist seen)).trans_lt layout)
    exact ⟨kind,_,_,deny⟩
  · obtain ⟨kind,_,_,_,_,_,_,_,_,_,_,_,_,_,deny⟩ := memo.refused (by omega) minRoom
    exact ⟨kind,_,_,deny⟩
  · obtain ⟨kind,_,_,_,_,_,_,_,_,_,_,_,_,_,deny⟩ := step.refused room.steps
    exact ⟨kind,_,_,deny⟩
  · obtain ⟨kind,_,_,_,_,_,_,_,_,_,_,_,deny⟩ := save.refused fits layout
    exact ⟨kind,_,_,deny⟩

end Lemma.Machine
