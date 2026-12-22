module
public import Proofs.ExecutionMeasureRanges

/-! Storage requested by each part of a unit conversion. The charge
depends on the exponents actually attached to that amount. -/
@[expose] public section

namespace Lemma.Ir.Execution

theorem UnitSizeWrites.layout {bits stride n wanted events}
    (record : UnitSizeWrites stride n wanted events)
    (bytes : stride ≤ 64) (sizes : wanted * 64 < 2 ^ (bits - 1))
    (limbs : 2048 * 4 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  cases record with
  | mismatch => simp [Addressable]
  | read _ copies =>
    refine Addressable.append ?_ (comparison_layout copies limbs)
    have := Nat.mul_le_mul_left wanted bytes
    unfold freshEvents
    split <;> simp [Addressable]
    omega

theorem UnitProductWrites.layout {bits ks events}
    (record : UnitProductWrites ks events)
    (room : 2050 * 4 < 2 ^ (bits - 1)) : Addressable bits events := by
  have pow : ∀ {n xs}, PowerWrites n xs → Addressable bits xs :=
    fun e => comparison_layout e.1 (by omega)
  have multiply : ∀ {xs}, ProductWrites xs → Addressable bits xs :=
    fun e => limb_layout e.1 room
  induction record with
  | empty => simp [Addressable]
  | power p => exact pow p
  | product p m => exact (pow p).append (multiply m)
  | next p m _ rest => exact (pow p).append ((multiply m).append rest)

theorem SuppliedProductWrites.layout {bits ks events}
    (record : SuppliedProductWrites ks events)
    (room : 2050 * 4 < 2 ^ (bits - 1)) : Addressable bits events := by
  cases record with
  | failed p => exact p.layout room
  | scale p m => exact (p.layout room).append (limb_layout m.1 room)

end Lemma.Ir.Execution
