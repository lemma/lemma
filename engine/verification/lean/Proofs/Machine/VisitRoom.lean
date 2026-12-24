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

/-- The host grants the requests of the runs that start in `initial`. Each request is named by the
call that makes it, at a history that granted calls of a run reach from `initial`
(`StackHistory`): a push on a full pending stack, a write of the roots or of the memo
(`MemoAction`), the storage of a step (`StepAction`) and, for a run that keeps its trace, an
append to a full row of the trace. `StackHistory` holds for every sequence of such calls from
`initial`, so the premise covers the requests of each of them, of which the run of one request is
one. A decision on a history that no such sequence reaches, or on a size that no such call asks,
is not part of it. -/
structure RunGranted (host : eval.storage.Storage M) (m : Execution.Machine) (initial : M)
    (es : List Entry) (frames entries work : Nat) (tracing : Bool := true) : Prop where
  stack : ∀ {state s events} {b : Buffer},
    StackHistory host m initial tracing state s events →
    b.At host state s.items s.top m events → s.top.val < frames →
    b.capacity.val < s.top.val+1 →
    m.grants (events ++ [.index (s.top.val+1)]) ((s.top.val+1) * b.stride.val) = true
  memo : ∀ {state s events next n writes result},
    StackHistory host m initial tracing state s events → n ≤ entries →
    MemoAction host m state events next n writes result →
    Execution.Granted (m.after events) writes
  step : ∀ {state s events next n writes result},
    StackHistory host m initial tracing state s events → n ≤ work →
    (∃ e ∈ es, StepAction host m state events next e.place n writes result) →
    Execution.Granted (m.after events) writes
  retain : tracing = true → ∀ {T : Type} {row : alloc.vec.Vec T} {state s events} {b : Buffer},
    TraceItem T → StackHistory host m initial true state s events →
    row.len.val < frames → b.At host state row row.len m events →
    b.capacity.val < row.len.val+1 →
    m.grants (events ++ [.index (row.len.val+1)]) ((row.len.val+1) * b.stride.val) = true

/-- A host that grants every request grants the requests that follow a history. -/
theorem granted_of_all (grants : ∀ history bytes, m.grants history bytes = true)
    (prior events : List Event) : Execution.Granted (m.after prior) events :=
  fun _ _ _ _ => grants _ _

/-- A host that grants every request grants the requests of a run. -/
theorem RunGranted.of_all {frames entries work : Nat} {tracing : Bool}
    (grants : ∀ history bytes, m.grants history bytes = true) :
    RunGranted host m initial es frames entries work tracing :=
  ⟨fun _ _ _ _ => grants _ _,fun _ _ _ => granted_of_all grants _ _,
    fun _ _ _ => granted_of_all grants _ _,fun _ => fun _ _ _ _ _ => grants _ _⟩

/-- With room for its work, a visit does not stop when the host grants the requests that the
visit makes. -/
theorem VisitStop.granted {tracing : Bool} (stopped : VisitStop host m initial es W reason tracing)
    (width : m.bits = Usize.numBits) (room : VisitRoom host m initial c es W tracing)
    (grants : RunGranted host m initial es es.length es.length W tracing) : False := by
  have work := room.fits
  have small : 64 * machineWork c es < 2 ^ m.bits :=
    (Nat.mul_le_mul_left 64 room.bound).trans_lt work
  obtain ⟨index,minRoom⟩ := memo_work_fits (c := c) (E := es) width small
  have layout : es.length * 24 < 2 ^ (m.bits - 1) := by omega
  have fits : es.length < 2 ^ m.bits := by
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le m.bits 1)
    omega
  rcases stopped with size | (stack | memo | step) | ⟨traced,save⟩
  · rw [width] at work
    exact absurd work (stopFor_of_stopped size).2
  · obtain ⟨_,_,_,_,_,hist,seen,lt,grow,deny⟩ := stack.refused fits (by
      intro state s events b hist seen
      exact (Nat.mul_le_mul_left _ (room.frame hist seen)).trans_lt layout)
    exact absurd ((grants.stack hist seen lt grow).symm.trans deny) (by decide)
  · obtain ⟨_,_,_,_,_,_,_,hist,le,act,before,bytes,after,split,deny⟩ :=
      memo.refused (by omega) minRoom
    exact absurd ((grants.memo hist le act before bytes after split).symm.trans deny) (by decide)
  · obtain ⟨_,_,_,_,_,_,_,hist,le,act,before,bytes,after,split,deny⟩ := step.refused room.steps
    exact absurd ((grants.step hist le act before bytes after split).symm.trans deny) (by decide)
  · obtain ⟨_,_,_,_,_,_,_,item,hist,lt,seen,grow,deny⟩ := save.refused fits layout
    exact absurd ((grants.retain traced item hist lt seen grow).symm.trans deny) (by decide)

end Lemma.Machine
