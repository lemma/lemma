module
public import Specification.Ir.ExplanationStorage
public import Proofs.ExecutionWrites
public import Proofs.Machine.Work

@[expose] public section

namespace Lemma.Machine

open Lemma.Ir Lemma.Ir.Execution

/-- All three result buffers fit whenever the work of this answer fits.
Each holds at most one element per reached entry. -/
theorem explanationOutput_layout {c : Ctx} {es : List Entry}
    {count word entry bits : Nat} (positive : 0 < bits)
    (work : 64 * machineWork c es < 2 ^ bits)
    (reached : count ≤ es.length) (indexSize : word ≤ 8) (entrySize : entry ≤ 56) :
    Addressable bits (explanationOutput count word entry) := by
  have half : 2 ^ bits = 2 ^ (bits - 1) * 2 := by
    rw [← Nat.pow_succ, show (bits - 1).succ = bits by omega]
  have fits : ∀ stride ≤ 56, Addressable bits (freshEvents count stride) := by
    intro stride small
    have le := Nat.mul_le_mul_right 56 reached
    have size := Nat.mul_le_mul_left count small
    have total : count * stride < 2 ^ (bits - 1) := by
      unfold machineWork answerWork at work
      omega
    unfold freshEvents
    split <;> simp [Addressable, total]
  have order := fits word (by omega)
  refine Addressable.append (order.append ?_) (fits entry entrySize)
  split
  · exact order
  · simp [Addressable]

end Lemma.Machine
