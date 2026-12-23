module
public import Proofs.ExecutionStrict
public import Proofs.ExecutionUnitArithmetic

/-! Arithmetic can merge two dimensions. The largest temporary
numerator is the product of a rounded quotient and the step. -/
@[expose] public section

open Aeneas Aeneas.Std Lemma.Link

namespace Lemma.Ir.Execution

theorem arithmetic_dimensions {bits : Nat} (width : bits = Usize.numBits) :
    max 65536 (2 * measureLimit) * 16 < 2 ^ (bits - 1) := by
  have bound : measureLimit ≤ measuresRoom + 1 := Nat.min_le_right _ _
  have lim : Usize.max = 2 ^ bits - 1 := by simp [width,Usize.max,Usize.numBits]
  have sizes : bits = 32 ∨ bits = 64 := by
    rw [width,Usize.numBits,UScalarTy.Usize_numBits_eq]
    exact System.Platform.numBits_eq
  rcases sizes with eq | eq <;> rw [eq] at lim ⊢ <;> omega

variable {bits stride n : Nat} {events : List Event}

private theorem temporary_dimension (size : stride ≤ 16) (count : n ≤ 2 * measureLimit)
    (room : max 65536 (2 * measureLimit) * 16 < 2 ^ (bits - 1)) :
    Addressable bits (freshEvents n stride) := by
  have := Nat.mul_le_mul_left n size
  unfold freshEvents
  split <;> simp [Addressable]
  omega

theorem OperandReads.layout (read : OperandReads stride 0 n events)
    (size : stride ≤ 16) (count : n ≤ 2 * measureLimit)
    (room : max 65536 (2 * measureLimit) * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  cases read with
  | immediate => simp [Addressable]
  | words => simp [freshEvents,Addressable]
  | numeric cost _ =>
    exact (limb_layout cost (by change 1024 * 4 < _; omega)).append
      (temporary_dimension size count room)

theorem PrimitiveWrites.layout (cost : PrimitiveWrites stride n events)
    (size : stride ≤ 16) (count : n ≤ 2 * measureLimit)
    (room : max 65536 (2 * measureLimit) * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  have dim : ∀ {k}, k ≤ n → Addressable bits (freshEvents k stride) :=
    fun few => temporary_dimension size (few.trans count) room
  cases cost with
  | immediate => simp [Addressable]
  | copy few limbs _ => exact (dim few).append (limb_layout limbs (by change 1024 * 4 < _; omega))
  | compare xs => exact comparison_layout xs (by omega)
  | sum few xs => exact (dim few).append (limb_layout xs.1 (by change 2051 * 4 < _; omega))
  | product few xs => exact (dim few).append (limb_layout xs.1 (by change 2050 * 4 < _; omega))
  | quotient few xs =>
    cases xs with
    | zeroValue => simpa using dim few
    | compute _ call => exact (dim few).append (limb_layout call.1 (by change 2050 * 4 < _; omega))
  | remainder xs =>
    cases xs with
    | zeroValue => simp [Addressable]
    | compute _ call => exact limb_layout call.1 (by change 2050 * 4 < _; omega)
  | round few limbs _ xs =>
    cases xs with
    | invalid => exact (dim few).append (limb_layout limbs (by change 1024 * 4 < _; omega))
    | result _ call => exact (dim few).append (limb_layout call.1 (by change 3075 * 4 < _; omega))

theorem OperationWrites.layout {ordinary : Prop} (cost : OperationWrites ordinary stride n events)
    (size : stride ≤ 16) (count : n ≤ 2 * measureLimit)
    (room : max 65536 (2 * measureLimit) * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  cases cost with
  | exact xs => exact xs.layout size count room
  | approximate _ xs => exact limb_layout xs (by omega)
  | power _ few xs =>
    apply Addressable.append _ (limb_layout xs.1 (by change 2048 * 4 < _; omega))
    unfold scaleDimension
    apply temporary_dimension size _ room
    split <;> omega

theorem ApplicationWrites.layout {ordinary : Prop}
    (cost : ApplicationWrites ordinary stride 0 (2 * measureLimit) events)
    (size : stride ≤ 16) (width : bits = Usize.numBits) : Addressable bits events := by
  have room := arithmetic_dimensions width
  cases cost with
  | immediate => simp [Addressable]
  | unary few zero read call =>
    obtain rfl := Nat.eq_zero_of_le_zero zero
    exact (read.layout size few room).append (call.layout size few room)
  | binary few left right a b call =>
    obtain rfl := Nat.eq_zero_of_le_zero left
    obtain rfl := Nat.eq_zero_of_le_zero right
    exact ((a.layout size (by omega) room).append (b.layout size (by omega) room)).append
      (call.layout size few room)

end Lemma.Ir.Execution
