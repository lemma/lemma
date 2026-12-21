module
public import Specification.Ir.MemoStorage
public import Proofs.Heap.SlotsGrow
public import Proofs.ExecutionWrites

@[expose] public section

namespace Lemma.Ir.Execution

open Lemma.Bytes

theorem memoStart_layout {roots entry word bits : Nat}
    (dense : roots * entry < 2 ^ (bits - 1)) (index : 16 * word < 2 ^ (bits - 1)) :
    Addressable bits (memoStart roots entry word) := by
  apply Addressable.append
  · unfold freshEvents
    split <;> simp [Addressable,dense]
  · simp [freshEvents,Addressable,index]

/-- At replacement the old table has fewer than twice the new number of
entries. A large retained index needs no replacement after a pop. -/
theorem memoWrite_layout {capacity entry word used slots bits : Nat}
    (dense : (used + 1) * entry < 2 ^ (bits - 1))
    (index : (4 * (used + 1)) * word < 2 ^ (bits - 1)) :
    Addressable bits (memoWrite capacity entry word used slots (grownSlots slots)) := by
  apply Addressable.append
  · unfold appendEvents
    split <;> simp [Addressable,dense]
  · split
    · have h := grownSlots_le slots
      have small := lt_of_le_of_lt (Nat.mul_le_mul_right word
        (show grownSlots slots ≤ 4 * (used + 1) by omega)) index
      unfold freshEvents
      split <;> simp [Addressable,small]
    · simp [Addressable]

end Lemma.Ir.Execution
