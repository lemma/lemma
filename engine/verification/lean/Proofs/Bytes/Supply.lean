module
public import Proofs.Bytes.Grow
public import Proofs.ExecutionSupply

/-! First-entry indexing for request construction. -/

@[expose] public section

namespace Lemma.Bytes

open Lemma.Link

/-- The `first` of every state of the loop fits in bytes when `len0` and `key` are at most
`2 ^ 58`. -/
theorem supply_first_fits {n len0 key : Nat} (hn : n ≤ max len0 (key + 1))
    (hl : len0 ≤ 2 ^ 58) (hk : key < 2 ^ 58) : VecFits n slotBytes := by
  unfold VecFits slotBytes isizeMax
  have : n ≤ 2 ^ 58 := by
    rcases le_total len0 (key + 1) with h | h
    · rw [max_eq_right h] at hn; omega
    · rw [max_eq_left h] at hn; omega
  omega

end Lemma.Bytes
