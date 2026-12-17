module
public import Proofs.Math.Quadratic

/-! Eliminating one square root from a comparison. The lower coefficients
may be arbitrary reals. In particular no independence of roots is needed. -/
@[expose] public section

namespace Lemma.Ir.RadicalOrder

def Describes : Ordering → ℝ → Prop
  | .lt, x => x < 0
  | .eq, x => x = 0
  | .gt, x => 0 < x

def combine (a b squares : Ordering) : Ordering :=
  match a, b with
  | .eq, _ => b
  | _, .eq => a
  | .lt, .lt | .gt, .gt => a
  | .lt, .gt => squares.swap
  | .gt, .lt => squares

private theorem scale {x y : ℝ} {a : Ordering} (h : Describes a x) (pos : 0 < y) :
    Describes a (x * y) := by
  cases a <;> simp only [Describes] at *
  · exact mul_neg_of_neg_of_pos h pos
  · rw [h, zero_mul]
  · exact mul_pos h pos

private theorem opposite {x y : ℝ} {s : Ordering} (hx : 0 < x) (hy : y < 0)
    (hs : Describes s (x * x - y * y)) : Describes s (x + y) := by
  have pos : 0 < x - y := by linarith
  rw [show x * x - y * y = (x + y) * (x - y) by ring] at hs
  cases s <;> simp only [Describes] at *
  · exact neg_of_mul_neg_left hs pos.le
  · exact (mul_eq_zero.mp hs).resolve_right pos.ne'
  · exact pos_of_mul_pos_left hs pos.le

theorem sign_rule {x y d : ℝ} {a b s : Ordering} (hd : 0 ≤ d)
    (hx : Describes a x) (hy : Describes b y) (hs : Describes s (x * x - y * y * d)) :
    Describes (if d = 0 then a else combine a b s) (x + y * √d) := by
  by_cases zero : d = 0
  · simpa [zero] using hx
  rw [ite_eq_right zero]
  have h := scale hy (Real.sqrt_pos.mpr (lt_of_le_of_ne hd (Ne.symm zero)))
  rw [show y * y * d = (y * √d) * (y * √d) by
        rw [mul_mul_mul_comm, ← pow_two (√d), Real.sq_sqrt hd]] at hs
  cases a <;> cases b <;> simp only [combine, Describes] at hx h ⊢
  · exact add_neg hx h
  · simpa [h] using hx
  · have rev : Describes s.swap (y * √d * (y * √d) - x * x) := by
      cases s <;> simp only [Describes, Ordering.swap] at hs ⊢ <;> linarith
    rw [add_comm]
    exact opposite h hx rev
  · simpa [hx] using h
  · simp [hx, h]
  · simpa [hx] using h
  · exact opposite hx h hs
  · simpa [h] using hx
  · exact add_pos hx h

end Lemma.Ir.RadicalOrder
