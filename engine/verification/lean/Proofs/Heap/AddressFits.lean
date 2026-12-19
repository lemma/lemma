module
public import Specification.Ir.Address

@[expose] public section

namespace Lemma.Bytes.AddressWidth

theorem hnfScratch {w : AddressWidth} {n : Nat}
    (h : n ≤ 2 * w.hnfLimbs + 2) : w.fits n 4 := by
  unfold fits allocationLimit
  cases w <;> simp only [bits, hnfLimbs] at * <;> omega

theorem fits_of_room {w : AddressWidth} {n b : Nat}
    (room : n * b ≤ w.roomLimit) (item : b < 2 ^ (w.bits - 4)) : w.fits n b := by
  unfold fits allocationLimit
  rw [Nat.add_mul, Nat.mul_assoc]
  unfold roomLimit at room
  cases w <;> simp only [bits] at * <;> omega

theorem fits.index {w : AddressWidth} {n b : Nat}
    (h : w.fits n b) (positive : 0 < b) : n < 2 ^ w.bits - 1 := by
  have : 2 * n + 4 ≤ (2 * n + 4) * b := Nat.le_mul_of_pos_right _ positive
  unfold fits allocationLimit at h
  cases w <;> simp only [bits] at * <;> omega

/-- Eight bytes per slot is an upper bound on both targets. -/
theorem slots {w : AddressWidth} {n s : Nat}
    (hs : s ≤ max 16 (4 * n)) (hn : n ≤ 2 ^ (w.bits - 8)) : w.fits s 8 := by
  unfold fits allocationLimit
  cases w <;> simp only [bits] at * <;> omega

end Lemma.Bytes.AddressWidth
