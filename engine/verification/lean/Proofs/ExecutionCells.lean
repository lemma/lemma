module
public import Proofs.ExecutionPath
public import Proofs.Memo.Denial

/-! Common bounds for paths, frames and Boolean cells. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.Bytes

variable {m : Machine} {prior : List Event} {cell word : Usize} {capacity : Nat}
    {g : Growth} {h : heap.Heap}

/-- A miss at half occupancy replaces at most four slots per cell.
The same logical size bounds every choice of spare capacity. -/
theorem bare_layout {bits : Nat} {draft : heap.Draft}
    (room : (h.cells.val.length + 1) * 96 < 2 ^ (bits - 1))
    (cellSize : cell.val ≤ 96) (wordSize : word.val ≤ 8) :
    Addressable bits (bareEvents capacity [] g cell word h draft) := by
  unfold bareEvents cellStorage
  split
  · simp [Addressable]
  · rw [List.nil_append]
    apply Addressable.append
    · exact g.push_layout (lt_of_le_of_lt (Nat.mul_le_mul_left _ cellSize) room)
    · split
      · have hsmall := grownSlots_le h.index.slots.val.length
        have size := Nat.mul_le_mul_right word.val
          (show grownSlots h.index.slots.val.length ≤ 4 * (h.cells.val.length + 1) by omega)
        have := Nat.mul_le_mul_left (4 * (h.cells.val.length + 1)) wordSize
        have bound : grownSlots h.index.slots.val.length * word.val < 2 ^ (bits - 1) := by omega
        unfold bufferEvents
        split <;> simp [Addressable,bound]
      · simp [Addressable]

/-- A prefix can be followed by a failure only in the two buffers for
a new cell. Both are bounded by the prospective cell count. -/
def CellStop (m : Machine) (prior : List Event) (count : Nat) (reason : storage.Stop) : Prop :=
  ∃ before events, prior <+: before ∧ Passed m before ∧ GrowthStop m (before ++ events) reason ∧
    (count * 96 < 2 ^ (m.bits - 1) → Addressable m.bits events)

theorem CellStop.denied {count : Nat} {reason : storage.Stop} (failure : CellStop m prior count reason)
    (fits : count * 96 < 2 ^ (m.bits - 1)) :
    reason = .Refused ∧ ∃ before bytes, prior <+: before ∧ m.grants before bytes = false := by
  obtain ⟨p,events,pre,pass,fail,layout⟩ := failure
  obtain ⟨eq,a,n,-,-,deny⟩ := fail.denied pass (layout fits)
  exact ⟨eq,_,n,pre.trans (List.prefix_append _ _),deny⟩

/-- The request that the stop names is the first event that the machine does not meet: the
machine met every event of the history before it, and a layout holds its size. -/
theorem CellStop.first {count : Nat} {reason : storage.Stop} (failure : CellStop m prior count reason)
    (fits : count * 96 < 2 ^ (m.bits - 1)) :
    reason = .Refused ∧ ∃ before bytes, prior <+: before ∧ Passed m before ∧
      bytes < 2 ^ (m.bits - 1) ∧ m.grants before bytes = false := by
  obtain ⟨p,events,pre,pass,fail,layout⟩ := failure
  obtain ⟨eq,a,n,-,-,met,size,deny⟩ := fail.first pass (layout fits)
  exact ⟨eq,_,n,pre.trans (List.prefix_append _ _),met,size,deny⟩

theorem CellStop.earlier {count count' : Nat} {start : List Event} {reason : storage.Stop}
    (failure : CellStop m prior count reason) (pre : start <+: prior) (le : count ≤ count') :
    CellStop m start count' reason := by
  obtain ⟨p,events,sub,pass,fail,layout⟩ := failure
  exact ⟨p,events,pre.trans sub,pass,fail,fun fits => layout (by omega)⟩

end Lemma.Ir.Execution
